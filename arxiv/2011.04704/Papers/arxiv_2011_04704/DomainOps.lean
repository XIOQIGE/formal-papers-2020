module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uli Fahrenberg, Christian Johansen, Georg
   Struth, Krzysztof Ziemiánski, "Domain Semirings United", arXiv:2011.04704,
   https://arxiv.org/abs/2011.04704. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2011_04704.Defs

import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Domain Axioms for Semirings (Section 2 of "Domain Semirings United")

This module formalizes Section 2 of Uli Fahrenberg, Christian Johansen,
Georg Struth, and Krzysztof Ziemiánski, *Domain Semirings United* (`arXiv:2011.04704`), proving
all recalled and newly proved results under standard Lean axioms.

## Main results

* `Papers.arxiv_2011_04704.testAlgebra_mul_eq_inf` and
  `Papers.arxiv_2011_04704.testAlgebra_mul_isGLB`: multiplication of tests is their meet
  (Lemma 2.2).
* `Papers.arxiv_2011_04704.testAlgebra_le_mul_iff_compl_mul_eq_zero` and
  `Papers.arxiv_2011_04704.testAlgebra_le_mul_iff_le_mul_top`: Galois auxiliary equivalences
  in test dioids (Lemma 2.3).
* `Papers.arxiv_2011_04704.testDioidWithPredomain_iff_lla` and
  `Papers.arxiv_2011_04704.testDioidWithPredomain_iff_dAdj`: equivalence of predomain axioms,
  least left absorption `\eqref{eq:lla}`, and domain adjunction `\eqref{eq:d-adj}`
  (Lemma 2.5).
* `Papers.arxiv_2011_04704.IsTestDioidWithDomain.testAlgebra_isGreatest`: the test algebra of
  a test dioid with domain is the largest boolean subalgebra of $S_1$
  (Proposition 2.6).
* `Papers.arxiv_2011_04704.IsTestDioidWithDomain.testAlgebra_eq_domSet_eq_range`:
  $B = S_d = d(S)$ in any test dioid with domain (Lemma 2.7).
* `Papers.arxiv_2011_04704.IsDomainSemiring.maxTestSet_subset_domSet` and
  `Papers.arxiv_2011_04704.IsDomainSemiring.testAlgebra_subset_domSet`: the domain algebra of
  a domain semiring contains the largest boolean subalgebra of $S_1$
  (Proposition 2.9).
* `Papers.arxiv_2011_04704.IsDomainSemiring.dAdj`: the domain adjunction `\eqref{eq:d-adj}`
  holds for all $p \in S_d$ in any bounded domain semiring (Lemma 2.11).
* `Papers.arxiv_2011_04704.IsAntidomainSemiring.toTestDioidWithDomain`: every antidomain
  semiring induces a test dioid with domain $(S, S_d, d)$ where $d = \mathrm{ad} \circ \mathrm{ad}$
  (Lemma 2.13).
* `Papers.arxiv_2011_04704.IsDomainSemiring.toAntidomainSemiring`: every domain semiring with
  boolean domain algebra is an antidomain semiring (Lemma 2.14).
* Fullness characterizations (`main.tex:392-399`, `main.tex:487-497`).
-/

public section

namespace Papers.arxiv_2011_04704

universe u

section HelperLattice

variable {S : Type u} [IdemSemiring S]

@[instance_reducible]
private def subidDistribLattice {B : Set S}
    (hsub : ∀ ⦃p⦄, p ∈ B → p ≤ (1 : S))
    (hadd : ∀ ⦃p q⦄, p ∈ B → q ∈ B → p + q ∈ B)
    (hmul : ∀ ⦃p q⦄, p ∈ B → q ∈ B → p * q ∈ B)
    (hidem : ∀ ⦃p⦄, p ∈ B → p * p = p) : DistribLattice B :=
  let instLat : Lattice B :=
    { toPartialOrder := Subtype.partialOrder (· ∈ B)
      sup := fun p q ↦ ⟨p.1 + q.1, hadd p.2 q.2⟩
      le_sup_left := fun _ _ ↦ le_self_add
      le_sup_right := fun _ _ ↦ le_add_self
      sup_le := fun _ _ _ hp hq ↦ add_le hp hq
      inf := fun p q ↦ ⟨p.1 * q.1, hmul p.2 q.2⟩
      inf_le_left := fun p q ↦ by
        change p.1 * q.1 ≤ p.1
        calc p.1 * q.1 ≤ p.1 * 1 := mul_le_mul' le_rfl (hsub q.2)
          _ = p.1 := mul_one p.1
      inf_le_right := fun p q ↦ by
        change p.1 * q.1 ≤ q.1
        calc p.1 * q.1 ≤ 1 * q.1 := mul_le_mul' (hsub p.2) le_rfl
          _ = q.1 := one_mul q.1
      le_inf := fun r p q hrp hrq ↦ by
        change r.1 ≤ p.1 * q.1
        calc r.1 = r.1 * r.1 := (hidem r.2).symm
          _ ≤ p.1 * q.1 := mul_le_mul' hrp hrq }
  @DistribLattice.ofInfSupLe B instLat fun a b c ↦ by
    change a.1 * (b.1 + c.1) ≤ a.1 * b.1 + a.1 * c.1
    exact le_of_eq (mul_add a.1 b.1 c.1)

private theorem subidBooleanAlgebra {B : Set S}
    (hsub : ∀ ⦃p⦄, p ∈ B → p ≤ (1 : S))
    (h0 : (0 : S) ∈ B)
    (h1 : (1 : S) ∈ B)
    (hadd : ∀ ⦃p q⦄, p ∈ B → q ∈ B → p + q ∈ B)
    (hmul : ∀ ⦃p q⦄, p ∈ B → q ∈ B → p * q ∈ B)
    (hidem : ∀ ⦃p⦄, p ∈ B → p * p = p)
    (hcompl : ∀ ⦃p⦄, p ∈ B → ∃ q ∈ B, p + q = 1 ∧ p * q = 0) :
    ∃ inst : BooleanAlgebra B,
      (∀ p q : B, @LE.le B inst.toLE p q ↔ p.1 ≤ q.1) ∧
      (∀ p q : B, (@Max.max B inst.toMax p q).1 = p.1 + q.1) ∧
      (∀ p q : B, (@Min.min B inst.toMin p q).1 = p.1 * q.1) ∧
      (@Bot.bot B inst.toBot).1 = 0 ∧
      (@Top.top B inst.toTop).1 = 1 := by
  let instD : DistribLattice B := subidDistribLattice hsub hadd hmul hidem
  let instB : @BoundedOrder B instD.toLE :=
    { top := ⟨1, h1⟩
      le_top := fun p ↦ hsub p.2
      bot := ⟨0, h0⟩
      bot_le := fun p ↦ zero_le' p.1 }
  let instC : @ComplementedLattice B instD.toLattice instB :=
    { exists_isCompl := fun p ↦ by
        obtain ⟨q, hqB, hsup, hinf⟩ := hcompl p.2
        refine ⟨⟨q, hqB⟩, ?_, ?_⟩
        · rw [disjoint_iff]
          apply Subtype.ext
          exact hinf
        · rw [codisjoint_iff]
          apply Subtype.ext
          exact hsup }
  refine ⟨@DistribLattice.booleanAlgebraOfComplemented B instD instB instC,
    fun _ _ ↦ Iff.rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl⟩

end HelperLattice

section TestDioids

variable {S : Type u} [IdemSemiring S] {B : Set S}

/-- Lemma 2.2 (`\label{P:test-meet}`, `main.tex:201-203`): in every test dioid `(S, B)`,
multiplication of tests equals their meet in the boolean test algebra `B`. -/
theorem testAlgebra_mul_eq_inf (hB : IsTestAlgebra B) (inst : BooleanAlgebra B)
    (hle : ∀ p q : B, @LE.le B inst.toLE p q ↔ p.1 ≤ q.1)
    (hsup : ∀ p q : B, (@Max.max B inst.toMax p q).1 = p.1 + q.1)
    (hbot : (@Bot.bot B inst.toBot).1 = 0)
    (htop : (@Top.top B inst.toTop).1 = 1)
    (p q : B) :
    (@Min.min B inst.toMin p q).1 = p.1 * q.1 := by
  let _ : BooleanAlgebra B := inst
  have hmul_le_inf : ∀ a b : B, a.1 * b.1 ≤ (a ⊓ b).1 := by
    intro a b
    have hab : a.1 * b.1 ∈ B := hB.mul_mem a.2 b.2
    have h1 : @LE.le B inst.toLE ⟨a.1 * b.1, hab⟩ a := (hle _ _).mpr <| by
      change a.1 * b.1 ≤ a.1
      calc a.1 * b.1 ≤ a.1 * 1 := mul_le_mul' le_rfl (hB.subset_subid b.2)
        _ = a.1 := mul_one a.1
    have h2 : @LE.le B inst.toLE ⟨a.1 * b.1, hab⟩ b := (hle _ _).mpr <| by
      change a.1 * b.1 ≤ b.1
      calc a.1 * b.1 ≤ 1 * b.1 := mul_le_mul' (hB.subset_subid a.2) le_rfl
        _ = b.1 := one_mul b.1
    exact (hle ⟨a.1 * b.1, hab⟩ (a ⊓ b)).mp (@le_inf B inst.toSemilatticeInf _ _ _ h1 h2)
  have hmul_compl : ∀ r : B, r.1 * rᶜ.1 = 0 := by
    intro r
    have h1 : r.1 * rᶜ.1 ≤ (r ⊓ rᶜ).1 := hmul_le_inf r rᶜ
    have h2 : (r ⊓ rᶜ).1 = 0 := by rw [inf_compl_eq_bot]; exact hbot
    rw [h2] at h1
    exact le_zero_iff'.mp h1
  have hmul_self : ∀ r : B, r.1 * r.1 = r.1 := by
    intro r
    have h1 : r.1 + rᶜ.1 = 1 := by
      have := hsup r rᶜ
      rw [sup_compl_eq_top, htop] at this
      exact this.symm
    calc r.1 * r.1 = r.1 * r.1 + r.1 * rᶜ.1 := by rw [hmul_compl r, add_zero]
      _ = r.1 * (r.1 + rᶜ.1) := (mul_add r.1 r.1 rᶜ.1).symm
      _ = r.1 * 1 := by rw [h1]
      _ = r.1 := mul_one r.1
  apply le_antisymm
  · let r : B := p ⊓ q
    have hrp : r.1 ≤ p.1 := (hle r p).mp inf_le_left
    have hrq : r.1 ≤ q.1 := (hle r q).mp inf_le_right
    calc r.1 = r.1 * r.1 := (hmul_self r).symm
      _ ≤ p.1 * q.1 := mul_le_mul' hrp hrq
  · exact hmul_le_inf p q

/-- Every element of a test algebra has a two-sided complement in `B`. -/
theorem IsTestAlgebra.exists_compl (hB : IsTestAlgebra B) {p : S} (hp : p ∈ B) :
    ∃ q ∈ B, p + q = 1 ∧ p * q = 0 ∧ q * p = 0 := by
  obtain ⟨inst, hle, hsup, hbot, htop⟩ := hB.exists_booleanAlgebra
  let _ : BooleanAlgebra B := inst
  let pb : B := ⟨p, hp⟩
  refine ⟨pbᶜ.1, pbᶜ.2, ?_, ?_, ?_⟩
  · have h := hsup pb pbᶜ
    rw [sup_compl_eq_top, htop] at h
    exact h.symm
  · have h := testAlgebra_mul_eq_inf hB inst hle hsup hbot htop pb pbᶜ
    rw [inf_compl_eq_bot, hbot] at h
    exact h.symm
  · have h := testAlgebra_mul_eq_inf hB inst hle hsup hbot htop pbᶜ pb
    rw [compl_inf_eq_bot, hbot] at h
    exact h.symm

/-- Every test in a test algebra is multiplicatively idempotent. -/
theorem IsTestAlgebra.mul_self (hB : IsTestAlgebra B) {p : S} (hp : p ∈ B) : p * p = p := by
  obtain ⟨q, _, hadd, hmul, _⟩ := hB.exists_compl hp
  calc p * p = p * p + p * q := by rw [hmul, add_zero]
    _ = p * (p + q) := (mul_add p p q).symm
    _ = p * 1 := by rw [hadd]
    _ = p := mul_one p

/-- Lemma 2.2 (`\label{P:test-meet}`, `main.tex:201-203`), ambient-order form: for any tests
`p, q ∈ B`, `p * q` is the greatest lower bound of `{p, q}` in all of `S`. -/
theorem testAlgebra_mul_isGLB (hB : IsTestAlgebra B) {p q : S} (hp : p ∈ B) (hq : q ∈ B) :
    IsGLB ({p, q} : Set S) (p * q) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases hx with hx | hx
    · rw [hx]
      calc p * q ≤ p * 1 := mul_le_mul' le_rfl (hB.subset_subid hq)
        _ = p := mul_one p
    · rw [hx]
      calc p * q ≤ 1 * q := mul_le_mul' (hB.subset_subid hp) le_rfl
        _ = q := one_mul q
  · intro x hx
    have hxp : x ≤ p := hx (Set.mem_insert p {q})
    have hxq : x ≤ q := hx (Set.mem_insert_of_mem p rfl)
    obtain ⟨p', _, hadd, _, hmul⟩ := hB.exists_compl hp
    have hp'x : p' * x = 0 := le_zero_iff'.mp <| by
      calc p' * x ≤ p' * p := mul_le_mul' le_rfl hxp
        _ = 0 := hmul
    have hxpx : x = p * x := by
      calc x = 1 * x := (one_mul x).symm
        _ = (p + p') * x := by rw [hadd]
        _ = p * x + p' * x := add_mul p p' x
        _ = p * x := by rw [hp'x, add_zero]
    calc x = p * x := hxpx
      _ ≤ p * q := mul_le_mul' le_rfl hxq

/-- Multiplication in a test algebra is commutative. -/
theorem IsTestAlgebra.mul_comm (hB : IsTestAlgebra B) {p q : S} (hp : p ∈ B) (hq : q ∈ B) :
    p * q = q * p := by
  have h1 := testAlgebra_mul_isGLB hB hp hq
  have h2 := testAlgebra_mul_isGLB hB hq hp
  rw [Set.pair_comm] at h2
  exact h1.unique h2

/-- Complements in a test algebra are unique. -/
theorem IsTestAlgebra.existsUnique_compl (hB : IsTestAlgebra B) {p : S} (hp : p ∈ B) :
    ∃! q : S, q ∈ B ∧ p + q = 1 ∧ p * q = 0 ∧ q * p = 0 := by
  obtain ⟨q, hqB, hadd, hmul1, hmul2⟩ := hB.exists_compl hp
  refine ⟨q, ⟨hqB, hadd, hmul1, hmul2⟩, ?_⟩
  rintro r ⟨hrB, hadd', hmul1', _⟩
  have hqr : q ≤ r := by
    calc q = q * 1 := (mul_one q).symm
      _ = q * (p + r) := by rw [hadd']
      _ = q * p + q * r := mul_add q p r
      _ = q * r := by rw [hmul2, zero_add]
      _ ≤ 1 * r := mul_le_mul' (hB.subset_subid hqB) le_rfl
      _ = r := one_mul r
  have hrq : r ≤ q := by
    calc r = 1 * r := (one_mul r).symm
      _ = (p + q) * r := by rw [hadd]
      _ = p * r + q * r := add_mul p q r
      _ = q * r := by rw [hmul1', zero_add]
      _ ≤ q * 1 := mul_le_mul' le_rfl (hB.subset_subid hrB)
      _ = q := mul_one q
  exact le_antisymm hrq hqr

/-- The unique boolean complement operation `p ↦ p'` on a test algebra `B` (`0` outside `B`). -/
noncomputable def testCompl (hB : IsTestAlgebra B) (p : S) : S := by
  classical
  exact if hp : p ∈ B then (hB.existsUnique_compl hp).choose else 0

/-- `testCompl hB p` belongs to `B` when `p ∈ B`. -/
theorem testCompl_mem (hB : IsTestAlgebra B) {p : S} (hp : p ∈ B) : testCompl hB p ∈ B := by
  classical
  simp only [testCompl, hp, ↓reduceDIte]
  exact (hB.existsUnique_compl hp).choose_spec.1.1

/-- `p + testCompl hB p = 1` for `p ∈ B`. -/
theorem add_testCompl (hB : IsTestAlgebra B) {p : S} (hp : p ∈ B) : p + testCompl hB p = 1 := by
  classical
  simp only [testCompl, hp, ↓reduceDIte]
  exact (hB.existsUnique_compl hp).choose_spec.1.2.1

/-- `testCompl hB p + p = 1` for `p ∈ B`. -/
theorem testCompl_add (hB : IsTestAlgebra B) {p : S} (hp : p ∈ B) : testCompl hB p + p = 1 := by
  rw [add_comm, add_testCompl hB hp]

/-- `p * testCompl hB p = 0` for `p ∈ B`. -/
theorem mul_testCompl (hB : IsTestAlgebra B) {p : S} (hp : p ∈ B) : p * testCompl hB p = 0 := by
  classical
  simp only [testCompl, hp, ↓reduceDIte]
  exact (hB.existsUnique_compl hp).choose_spec.1.2.2.1

/-- `testCompl hB p * p = 0` for `p ∈ B`. -/
theorem testCompl_mul (hB : IsTestAlgebra B) {p : S} (hp : p ∈ B) : testCompl hB p * p = 0 := by
  classical
  simp only [testCompl, hp, ↓reduceDIte]
  exact (hB.existsUnique_compl hp).choose_spec.1.2.2.2

/-- Uniqueness of `testCompl`: any two-sided complement in `B` equals `testCompl hB p`. -/
theorem testCompl_eq_of_compl (hB : IsTestAlgebra B) {p q : S} (hp : p ∈ B) (hq : q ∈ B)
    (hadd : p + q = 1) (hmul : p * q = 0) : testCompl hB p = q := by
  have hmul' : q * p = 0 := by rw [hB.mul_comm hq hp, hmul]
  exact (hB.existsUnique_compl hp).unique
    ⟨testCompl_mem hB hp, add_testCompl hB hp, mul_testCompl hB hp, testCompl_mul hB hp⟩
    ⟨hq, hadd, hmul, hmul'⟩

/-- Involution law `(p')' = p` for `p ∈ B`. -/
theorem testCompl_testCompl (hB : IsTestAlgebra B) {p : S} (hp : p ∈ B) :
    testCompl hB (testCompl hB p) = p :=
  testCompl_eq_of_compl hB (testCompl_mem hB hp) hp (testCompl_add hB hp) (testCompl_mul hB hp)

/-- Every test algebra is contained in `maxTestSet S`. -/
theorem IsTestAlgebra.subset_maxTestSet (hB : IsTestAlgebra B) : B ⊆ maxTestSet S := by
  intro p hp
  rw [mem_maxTestSet, isComplementedSubid_iff]
  obtain ⟨q, hqB, hadd, hmul1, hmul2⟩ := hB.exists_compl hp
  exact ⟨hB.subset_subid hp, q, hB.subset_subid hqB, hadd, hmul1, hmul2⟩

/-- In every dioid `S`, `maxTestSet S` (the set of two-sided complemented subidentities) is itself
a test algebra — hence the largest boolean subalgebra of `S₁` (`main.tex:255-263`). -/
theorem maxTestSet_isTestAlgebra : IsTestAlgebra (maxTestSet S) := by
  have hsub : ∀ ⦃p : S⦄, p ∈ maxTestSet S → p ≤ 1 := by
    intro p hp
    rw [mem_maxTestSet, isComplementedSubid_iff] at hp
    exact hp.1
  have h0 : (0 : S) ∈ maxTestSet S := by
    rw [mem_maxTestSet, isComplementedSubid_iff]
    exact ⟨zero_le' 1, 1, le_rfl, zero_add 1, zero_mul 1, mul_zero 1⟩
  have h1 : (1 : S) ∈ maxTestSet S := by
    rw [mem_maxTestSet, isComplementedSubid_iff]
    exact ⟨le_rfl, 0, zero_le' 1, add_zero 1, mul_zero 1, zero_mul 1⟩
  have hmul : ∀ ⦃p q : S⦄, p ∈ maxTestSet S → q ∈ maxTestSet S → p * q ∈ maxTestSet S := by
    intro p q hp hq
    rw [mem_maxTestSet, isComplementedSubid_iff] at hp hq ⊢
    obtain ⟨hp1, p', hp'1, hpadd, hpmul, hp'mul⟩ := hp
    obtain ⟨hq1, q', hq'1, hqadd, hqmul, hq'mul⟩ := hq
    have hpq1 : p * q ≤ 1 := by
      calc p * q ≤ 1 * 1 := mul_le_mul' hp1 hq1
        _ = 1 := mul_one 1
    refine ⟨hpq1, p' + q', add_le hp'1 hq'1, ?_, ?_, ?_⟩
    · apply le_antisymm
      · exact add_le hpq1 (add_le hp'1 hq'1)
      · calc (1 : S) = 1 * 1 := (mul_one 1).symm
          _ = (p + p') * (q + q') := by rw [hpadd, hqadd]
          _ = p * q + p * q' + (p' * q + p' * q') := by
            rw [add_mul, mul_add, mul_add]
          _ ≤ p * q + q' + (p' + p') := by
            refine add_le_add (add_le_add le_rfl ?_) (add_le_add ?_ ?_)
            · calc p * q' ≤ 1 * q' := mul_le_mul' hp1 le_rfl
                _ = q' := one_mul q'
            · calc p' * q ≤ p' * 1 := mul_le_mul' le_rfl hq1
                _ = p' := mul_one p'
            · calc p' * q' ≤ p' * 1 := mul_le_mul' le_rfl hq'1
                _ = p' := mul_one p'
          _ = p * q + (p' + q') := by
            rw [add_idem, add_assoc, add_comm q' p']
    · apply le_zero_iff'.mp
      rw [mul_add]
      refine add_le ?_ ?_
      · calc p * q * p' ≤ p * 1 * p' := mul_le_mul' (mul_le_mul' le_rfl hq1) le_rfl
          _ = p * p' := by rw [mul_one]
          _ = 0 := hpmul
      · rw [mul_assoc, hqmul, mul_zero]
    · apply le_zero_iff'.mp
      rw [add_mul]
      refine add_le ?_ ?_
      · rw [← mul_assoc, hp'mul, zero_mul]
      · calc q' * (p * q) = q' * p * q := (mul_assoc q' p q).symm
          _ ≤ q' * 1 * q := mul_le_mul' (mul_le_mul' le_rfl hp1) le_rfl
          _ = q' * q := by rw [mul_one]
          _ = 0 := hq'mul
  have hcompl_mem : ∀ ⦃p : S⦄, p ∈ maxTestSet S →
      ∃ q ∈ maxTestSet S, p + q = 1 ∧ p * q = 0 := by
    intro p hp
    rw [mem_maxTestSet, isComplementedSubid_iff] at hp
    obtain ⟨hp1, q, hq1, hadd, hmul1, hmul2⟩ := hp
    refine ⟨q, ?_, hadd, hmul1⟩
    rw [mem_maxTestSet, isComplementedSubid_iff]
    exact ⟨hq1, p, hp1, by rw [add_comm, hadd], hmul2, hmul1⟩
  have hadd : ∀ ⦃p q : S⦄, p ∈ maxTestSet S → q ∈ maxTestSet S → p + q ∈ maxTestSet S := by
    intro p q hp hq
    rw [mem_maxTestSet, isComplementedSubid_iff] at hp hq ⊢
    obtain ⟨hp1, p', hp'1, hpadd, hpmul, hp'mul⟩ := hp
    obtain ⟨hq1, q', hq'1, hqadd, hqmul, hq'mul⟩ := hq
    have hp'q'1 : p' * q' ≤ 1 := by
      calc p' * q' ≤ 1 * 1 := mul_le_mul' hp'1 hq'1
        _ = 1 := mul_one 1
    refine ⟨add_le hp1 hq1, p' * q', hp'q'1, ?_, ?_, ?_⟩
    · apply le_antisymm
      · exact add_le (add_le hp1 hq1) hp'q'1
      · calc (1 : S) = 1 * 1 := (mul_one 1).symm
          _ = (p + p') * (q + q') := by rw [hpadd, hqadd]
          _ = p * q + p * q' + (p' * q + p' * q') := by
            rw [add_mul, mul_add, mul_add]
          _ ≤ p + p + (q + p' * q') := by
            refine add_le_add (add_le_add ?_ ?_) (add_le_add ?_ le_rfl)
            · calc p * q ≤ p * 1 := mul_le_mul' le_rfl hq1
                _ = p := mul_one p
            · calc p * q' ≤ p * 1 := mul_le_mul' le_rfl hq'1
                _ = p := mul_one p
            · calc p' * q ≤ 1 * q := mul_le_mul' hp'1 le_rfl
                _ = q := one_mul q
          _ = p + q + p' * q' := by rw [add_idem, ← add_assoc]
    · apply le_zero_iff'.mp
      rw [add_mul]
      refine add_le ?_ ?_
      · rw [← mul_assoc, hpmul, zero_mul]
      · calc q * (p' * q') = q * p' * q' := (mul_assoc q p' q').symm
          _ ≤ q * 1 * q' := mul_le_mul' (mul_le_mul' le_rfl hp'1) le_rfl
          _ = q * q' := by rw [mul_one]
          _ = 0 := hqmul
    · apply le_zero_iff'.mp
      rw [mul_add]
      refine add_le ?_ ?_
      · calc p' * q' * p ≤ p' * 1 * p := mul_le_mul' (mul_le_mul' le_rfl hq'1) le_rfl
          _ = p' * p := by rw [mul_one]
          _ = 0 := hp'mul
      · rw [mul_assoc, hq'mul, mul_zero]
  have hidem : ∀ ⦃p : S⦄, p ∈ maxTestSet S → p * p = p := by
    intro p hp
    rw [mem_maxTestSet, isComplementedSubid_iff] at hp
    obtain ⟨_, q, _, hadd, hmul1, _⟩ := hp
    calc p * p = p * p + p * q := by rw [hmul1, add_zero]
      _ = p * (p + q) := (mul_add p p q).symm
      _ = p * 1 := by rw [hadd]
      _ = p := mul_one p
  obtain ⟨inst, hle, hsup, _, hbot, htop⟩ :=
    subidBooleanAlgebra hsub h0 h1 hadd hmul hidem hcompl_mem
  exact ⟨hsub, h0, h1, hadd, hmul, inst, hle, hsup, hbot, htop⟩

/-- Lemma 2.3(1) (`\label{P:galois-aux}`, `main.tex:205-211`): in every test dioid `(S, B)`,
`x ≤ p * x ↔ p' * x = 0` for all `x ∈ S` and `p ∈ B`. -/
theorem testAlgebra_le_mul_iff_compl_mul_eq_zero (hB : IsTestAlgebra B) (x : S) {p : S}
    (hp : p ∈ B) : x ≤ p * x ↔ testCompl hB p * x = 0 := by
  constructor
  · intro h
    apply le_zero_iff'.mp
    calc testCompl hB p * x ≤ testCompl hB p * (p * x) := mul_le_mul' le_rfl h
      _ = (testCompl hB p * p) * x := (mul_assoc _ _ _).symm
      _ = 0 * x := by rw [testCompl_mul hB hp]
      _ = 0 := zero_mul x
  · intro h
    have hEq : x = p * x := by
      calc x = 1 * x := (one_mul x).symm
        _ = (p + testCompl hB p) * x := by rw [add_testCompl hB hp]
        _ = p * x + testCompl hB p * x := add_mul p (testCompl hB p) x
        _ = p * x := by rw [h, add_zero]
    exact le_of_eq hEq

/-- Lemma 2.3(2) (`\label{P:galois-aux}`, `main.tex:205-211`): in every bounded test dioid
`(S, B)`, `x ≤ p * x ↔ x ≤ p * ⊤` for all `x ∈ S` and `p ∈ B`. -/
theorem testAlgebra_le_mul_iff_le_mul_top [OrderTop S] (hB : IsTestAlgebra B) (x : S) {p : S}
    (hp : p ∈ B) : x ≤ p * x ↔ x ≤ p * ⊤ := by
  constructor
  · intro h
    exact h.trans (mul_le_mul' le_rfl le_top)
  · intro h
    rw [testAlgebra_le_mul_iff_compl_mul_eq_zero hB x hp]
    apply le_zero_iff'.mp
    calc testCompl hB p * x ≤ testCompl hB p * (p * ⊤) := mul_le_mul' le_rfl h
      _ = (testCompl hB p * p) * ⊤ := (mul_assoc _ _ _).symm
      _ = 0 * ⊤ := by rw [testCompl_mul hB hp]
      _ = 0 := zero_mul ⊤

end TestDioids

section PredomainAndDomain

variable {S : Type u} [IdemSemiring S] {B : Set S} {d : S → S}

/-- In a test dioid with predomain, `d x * x = x`. -/
theorem IsTestDioidWithPredomain.dom_mul_self (hp : IsTestDioidWithPredomain B d) (x : S) :
    d x * x = x := by
  apply le_antisymm
  · calc d x * x ≤ 1 * x := mul_le_mul' (hp.isTestAlgebra.subset_subid (hp.dom_mem x)) le_rfl
      _ = x := one_mul x
  · exact hp.le_dom_mul x

/-- Lemma 2.5 (1 ↔ 2) (`\label{P:old-d-props}`, `main.tex:235-245`): for a map `d : S → S` into a
test algebra `B`, `(S, B, d)` is a test dioid with predomain iff `d` satisfies `\eqref{eq:lla}`. -/
theorem testDioidWithPredomain_iff_lla (hB : IsTestAlgebra B) (hd : ∀ x : S, d x ∈ B) :
    IsTestDioidWithPredomain B d ↔ SatisfiesLLA B d := by
  rw [satisfiesLLA_iff]
  constructor
  · intro hpre x p hpB
    constructor
    · intro hle
      exact (hpre.le_dom_mul x).trans (mul_le_mul' hle le_rfl)
    · intro hle
      have hEq : p * x = x := le_antisymm
        ((mul_le_mul' (hB.subset_subid hpB) le_rfl).trans (le_of_eq (one_mul x))) hle
      rw [← hEq]
      exact hpre.dom_mul_le hpB x
  · intro hlla
    refine ⟨hB, hd, ?_, ?_⟩
    · intro x
      exact (hlla x (d x) (hd x)).mp le_rfl
    · intro p hpB x
      apply (hlla (p * x) p hpB).mpr
      rw [← mul_assoc, hB.mul_self hpB]

/-- Lemma 2.5 (1 ↔ 3) (`\label{P:old-d-props}`, `main.tex:235-253`): in a bounded test dioid
`(S, B)`, `(S, B, d)` is a test dioid with predomain iff `d` satisfies `\eqref{eq:d-adj}`. -/
theorem testDioidWithPredomain_iff_dAdj [OrderTop S] (hB : IsTestAlgebra B)
    (hd : ∀ x : S, d x ∈ B) :
    IsTestDioidWithPredomain B d ↔ SatisfiesDAdj B d := by
  rw [testDioidWithPredomain_iff_lla hB hd, satisfiesLLA_iff, satisfiesDAdj_iff]
  constructor
  · intro hlla x p hpB
    rw [hlla x p hpB, testAlgebra_le_mul_iff_le_mul_top hB x hpB]
  · intro hadj x p hpB
    rw [hadj x p hpB, ← testAlgebra_le_mul_iff_le_mul_top hB x hpB]

/-- Lemma 2.5(3) (`\label{P:old-d-props}`, `main.tex:246-251`), `GaloisConnection` form:
in a bounded test dioid `(S, B)`, `(S, B, d)` is a test dioid with predomain iff
`d : S → B` is the left adjoint of `p ↦ p * ⊤`. -/
theorem testDioidWithPredomain_iff_galoisConnection [OrderTop S] (hB : IsTestAlgebra B)
    (hd : ∀ x : S, d x ∈ B) :
    IsTestDioidWithPredomain B d ↔
      GaloisConnection (fun x : S ↦ (⟨d x, hd x⟩ : B)) (fun p : B ↦ p.1 * ⊤) := by
  rw [testDioidWithPredomain_iff_dAdj hB hd, satisfiesDAdj_iff]
  constructor
  · intro h x p
    exact h x p.1 p.2
  · intro hgc x p hpB
    exact hgc x ⟨p, hpB⟩

/-- Least left absorption holds in every test dioid with predomain. -/
theorem IsTestDioidWithPredomain.lla (hp : IsTestDioidWithPredomain B d) :
    SatisfiesLLA B d :=
  (testDioidWithPredomain_iff_lla hp.isTestAlgebra hp.dom_mem).mp hp

/-- Domain adjunction holds in every bounded test dioid with predomain. -/
theorem IsTestDioidWithPredomain.dAdj [OrderTop S] (hp : IsTestDioidWithPredomain B d) :
    SatisfiesDAdj B d :=
  (testDioidWithPredomain_iff_dAdj hp.isTestAlgebra hp.dom_mem).mp hp

/-- Weak locality `d (x * y) ≤ d (x * d y)` holds in every test dioid with predomain
(`main.tex:227-229`). -/
theorem IsTestDioidWithPredomain.weak_locality (hp : IsTestDioidWithPredomain B d) (x y : S) :
    d (x * y) ≤ d (x * d y) := by
  rw [satisfiesLLA_iff.mp hp.lla (x * y) (d (x * d y)) (hp.dom_mem (x * d y))]
  exact le_of_eq <|
    calc x * y = x * (d y * y) := by rw [hp.dom_mul_self y]
      _ = (x * d y) * y := (mul_assoc x (d y) y).symm
      _ = (d (x * d y) * (x * d y)) * y := by rw [hp.dom_mul_self (x * d y)]
      _ = d (x * d y) * (x * (d y * y)) := by rw [mul_assoc, mul_assoc]
      _ = d (x * d y) * (x * y) := by rw [hp.dom_mul_self y]

/-- Full locality equality `d (x * d y) = d (x * y)` in every test dioid with domain
(`main.tex:228-229`). -/
theorem IsTestDioidWithDomain.dom_mul_dom (hd : IsTestDioidWithDomain B d) (x y : S) :
    d (x * d y) = d (x * y) :=
  le_antisymm (hd.locality x y) (hd.toIsTestDioidWithPredomain.weak_locality x y)

/-- In every test dioid with predomain, `d 0 = 0`. -/
theorem IsTestDioidWithPredomain.dom_zero (hp : IsTestDioidWithPredomain B d) : d 0 = 0 := by
  apply le_zero_iff'.mp
  rw [satisfiesLLA_iff.mp hp.lla 0 0 hp.isTestAlgebra.zero_mem]
  simp

/-- Proposition 2.6 (`\label{P:old-d-semiring-bool}`, `main.tex:260-263`): in every test dioid with
domain `(S, B, d)`, `B` equals `maxTestSet S`. -/
theorem IsTestDioidWithDomain.testAlgebra_eq_maxTestSet (hd : IsTestDioidWithDomain B d) :
    B = maxTestSet S := by
  apply Set.Subset.antisymm hd.isTestAlgebra.subset_maxTestSet
  intro q hq
  rw [mem_maxTestSet, isComplementedSubid_iff] at hq
  obtain ⟨hq1, q', _, hadd, _, hmul'⟩ := hq
  have hd0 : d (q' * d q) = 0 := by
    apply le_zero_iff'.mp
    calc d (q' * d q) ≤ d (q' * q) := hd.locality q' q
      _ = d 0 := by rw [hmul']
      _ = 0 := hd.toIsTestDioidWithPredomain.dom_zero
  have hq'dq : q' * d q = 0 := by
    apply le_zero_iff'.mp
    calc q' * d q ≤ d (q' * d q) * (q' * d q) := hd.le_dom_mul (q' * d q)
      _ = 0 * (q' * d q) := by rw [hd0]
      _ = 0 := zero_mul _
  have hdq_le : d q ≤ q := by
    calc d q = 1 * d q := (one_mul (d q)).symm
      _ = (q + q') * d q := by rw [hadd]
      _ = q * d q + q' * d q := add_mul q q' (d q)
      _ = q * d q := by rw [hq'dq, add_zero]
      _ ≤ q * 1 := mul_le_mul' le_rfl (hd.isTestAlgebra.subset_subid (hd.dom_mem q))
      _ = q := mul_one q
  have hq_le : q ≤ d q := by
    calc q ≤ d q * q := hd.le_dom_mul q
      _ ≤ d q * 1 := mul_le_mul' le_rfl hq1
      _ = d q := mul_one (d q)
  have hEq : q = d q := le_antisymm hq_le hdq_le
  rw [hEq]
  exact hd.dom_mem q

/-- Proposition 2.6 (`\label{P:old-d-semiring-bool}`, `main.tex:260-263`): the test algebra `B` of
a test dioid with domain `(S, B, d)` is the largest boolean subalgebra of `S₁`. -/
theorem IsTestDioidWithDomain.testAlgebra_isGreatest (hd : IsTestDioidWithDomain B d)
    {C : Set S} (hC : IsTestAlgebra C) : C ⊆ B := by
  rw [hd.testAlgebra_eq_maxTestSet]
  exact hC.subset_maxTestSet

/-- Lemma 2.7 (`\label{P:old-d-fix}`, `main.tex:268-270`) for predomain: `B = S_d = d(S)`. -/
theorem IsTestDioidWithPredomain.testAlgebra_eq_domSet_eq_range
    (hp : IsTestDioidWithPredomain B d) :
    B = domSet d ∧ domSet d = Set.range d := by
  have hB_sub : B ⊆ domSet d := by
    intro p hpB
    rw [mem_domSet]
    apply le_antisymm
    · rw [satisfiesLLA_iff.mp hp.lla p p hpB]
      exact le_of_eq (hp.isTestAlgebra.mul_self hpB).symm
    · calc p ≤ d p * p := hp.le_dom_mul p
        _ ≤ d p * 1 := mul_le_mul' le_rfl (hp.isTestAlgebra.subset_subid hpB)
        _ = d p := mul_one (d p)
  have hdom_sub : domSet d ⊆ Set.range d := fun x hx ↦ ⟨x, mem_domSet.mp hx⟩
  have hrange_sub : Set.range d ⊆ B := by
    rintro _ ⟨x, rfl⟩
    exact hp.dom_mem x
  exact ⟨Set.Subset.antisymm hB_sub (hdom_sub.trans hrange_sub),
    Set.Subset.antisymm hdom_sub (hrange_sub.trans hB_sub)⟩

/-- Lemma 2.7 (`\label{P:old-d-fix}`, `main.tex:268-270`): in every test dioid with domain
`(S, B, d)`, `B = S_d = d(S)`. -/
theorem IsTestDioidWithDomain.testAlgebra_eq_domSet_eq_range (hd : IsTestDioidWithDomain B d) :
    B = domSet d ∧ domSet d = Set.range d :=
  hd.toIsTestDioidWithPredomain.testAlgebra_eq_domSet_eq_range

end PredomainAndDomain

section DomainSemiringTheory

variable {S : Type u} [IdemSemiring S] {d : S → S}

/-- In a domain semiring, `x ≤ d x * x`. -/
theorem IsDomainSemiring.le_dom_mul (hd : IsDomainSemiring d) (x : S) : x ≤ d x * x :=
  add_eq_right_iff_le.mp (hd.add_dom_mul x)

/-- In a domain semiring, `d x ≤ 1`. -/
theorem IsDomainSemiring.dom_le_one (hd : IsDomainSemiring d) (x : S) : d x ≤ 1 :=
  add_eq_right_iff_le.mp (hd.dom_add_one x)

/-- In a domain semiring, `d x * x = x` (`main.tex:292`). -/
theorem IsDomainSemiring.dom_mul_self (hd : IsDomainSemiring d) (x : S) : d x * x = x := by
  apply le_antisymm
  · calc d x * x ≤ 1 * x := mul_le_mul' (hd.dom_le_one x) le_rfl
      _ = x := one_mul x
  · exact hd.le_dom_mul x

/-- In a domain semiring, `d (d x) = d x` (`main.tex:298`). -/
theorem IsDomainSemiring.dom_dom (hd : IsDomainSemiring d) (x : S) : d (d x) = d x := by
  simpa using hd.dom_mul_dom 1 x

/-- Every image `d x` belongs to `domSet d`. -/
theorem IsDomainSemiring.dom_mem_domSet (hd : IsDomainSemiring d) (x : S) : d x ∈ domSet d :=
  mem_domSet.mpr (hd.dom_dom x)

/-- In a domain semiring, `S_d = d(S)` (`main.tex:298`). -/
theorem IsDomainSemiring.domSet_eq_range (hd : IsDomainSemiring d) :
    domSet d = Set.range d := by
  ext x
  constructor
  · intro hx
    exact ⟨x, mem_domSet.mp hx⟩
  · rintro ⟨y, rfl⟩
    exact mem_domSet.mpr (hd.dom_dom y)

/-- In a domain semiring, `d` is monotone (`main.tex:314-315`). -/
theorem IsDomainSemiring.dom_mono (hd : IsDomainSemiring d) : Monotone d := by
  intro x y hxy
  rw [← add_eq_right_iff_le] at hxy ⊢
  rw [← hd.dom_add, hxy]

/-- In a bounded domain semiring, `d ⊤ = 1` (`main.tex:317`). -/
theorem IsDomainSemiring.dom_top [OrderTop S] (hd : IsDomainSemiring d) : d ⊤ = 1 := by
  apply le_antisymm (hd.dom_le_one ⊤)
  calc (1 : S) = d 1 := hd.dom_one.symm
    _ ≤ d ⊤ := hd.dom_mono le_top

/-- Elements of `S_d` are subidentities. -/
theorem IsDomainSemiring.domSet_subset_subidentities (hd : IsDomainSemiring d) :
    domSet d ⊆ subidentities S := by
  intro p hp
  rw [mem_subidentities, ← mem_domSet.mp hp]
  exact hd.dom_le_one p

/-- Elements of `S_d` are multiplicatively idempotent. -/
theorem IsDomainSemiring.mul_self_of_mem_domSet (hd : IsDomainSemiring d) {p : S}
    (hp : p ∈ domSet d) : p * p = p := by
  have h := hd.dom_mul_self p
  rwa [mem_domSet.mp hp] at h

/-- Exportation law `d (p * x) = p * d x` for all `p ∈ S_d` and `x ∈ S` (`main.tex:316`). -/
theorem IsDomainSemiring.dom_mul_of_mem_domSet (hd : IsDomainSemiring d) {p : S}
    (hp : p ∈ domSet d) (x : S) : d (p * x) = p * d x := by
  have hp1 : p ≤ 1 := mem_subidentities.mp (hd.domSet_subset_subidentities hp)
  have hle1 : d (p * x) ≤ p := by
    calc d (p * x) = d (p * d x) := (hd.dom_mul_dom p x).symm
      _ ≤ d (p * 1) := hd.dom_mono (mul_le_mul' le_rfl (hd.dom_le_one x))
      _ = d p := by rw [mul_one]
      _ = p := mem_domSet.mp hp
  have hle2 : d (p * x) ≤ d x := by
    calc d (p * x) ≤ d (1 * x) := hd.dom_mono (mul_le_mul' hp1 le_rfl)
      _ = d x := by rw [one_mul]
  apply le_antisymm
  · calc d (p * x) = d (p * x) * d (p * x) :=
        (hd.mul_self_of_mem_domSet (hd.dom_mem_domSet (p * x))).symm
      _ ≤ p * d x := mul_le_mul' hle1 hle2
  · have hpx1 : p * d x ≤ 1 :=
      mem_subidentities.mp (mul_mem_subidentities (mem_subidentities.mpr hp1)
        (mem_subidentities.mpr (hd.dom_le_one x)))
    calc p * d x ≤ d (p * d x) * (p * d x) := hd.le_dom_mul (p * d x)
      _ ≤ d (p * d x) * 1 := mul_le_mul' le_rfl hpx1
      _ = d (p * d x) := mul_one _
      _ = d (p * x) := hd.dom_mul_dom p x

/-- `0 ∈ S_d`. -/
theorem IsDomainSemiring.zero_mem_domSet (hd : IsDomainSemiring d) : (0 : S) ∈ domSet d :=
  mem_domSet.mpr hd.dom_zero

/-- `1 ∈ S_d`. -/
theorem IsDomainSemiring.one_mem_domSet (hd : IsDomainSemiring d) : (1 : S) ∈ domSet d :=
  mem_domSet.mpr hd.dom_one

/-- `S_d` is closed under addition. -/
theorem IsDomainSemiring.add_mem_domSet (hd : IsDomainSemiring d) {p q : S}
    (hp : p ∈ domSet d) (hq : q ∈ domSet d) : p + q ∈ domSet d := by
  rw [mem_domSet, hd.dom_add, mem_domSet.mp hp, mem_domSet.mp hq]

/-- `S_d` is closed under multiplication. -/
theorem IsDomainSemiring.mul_mem_domSet (hd : IsDomainSemiring d) {p q : S}
    (hp : p ∈ domSet d) (hq : q ∈ domSet d) : p * q ∈ domSet d := by
  rw [mem_domSet, hd.dom_mul_of_mem_domSet hp q, mem_domSet.mp hq]

/-- `S_d` forms a subsemiring of `S` (`main.tex:299`). -/
def IsDomainSemiring.domSetSubsemiring (hd : IsDomainSemiring d) : Subsemiring S where
  carrier := domSet d
  mul_mem' := hd.mul_mem_domSet
  one_mem' := hd.one_mem_domSet
  add_mem' := hd.add_mem_domSet
  zero_mem' := hd.zero_mem_domSet

/-- `S_d` forms a distributive lattice with `+` as sup and `*` as inf (`main.tex:299-301`). -/
@[instance_reducible]
def IsDomainSemiring.domSetDistribLattice (hd : IsDomainSemiring d) : DistribLattice (domSet d) :=
  subidDistribLattice (fun _ hp ↦ mem_subidentities.mp (hd.domSet_subset_subidentities hp))
    (fun _ _ hp hq ↦ hd.add_mem_domSet hp hq) (fun _ _ hp hq ↦ hd.mul_mem_domSet hp hq)
    (fun _ hp ↦ hd.mul_self_of_mem_domSet hp)

/-- `S_d` is bounded by `0` and `1` (`main.tex:300-301`). -/
@[instance_reducible]
def IsDomainSemiring.domSetBoundedOrder (hd : IsDomainSemiring d) :
    @BoundedOrder (domSet d) hd.domSetDistribLattice.toLE where
  top := ⟨1, hd.one_mem_domSet⟩
  le_top := fun p ↦ mem_subidentities.mp (hd.domSet_subset_subidentities p.2)
  bot := ⟨0, hd.zero_mem_domSet⟩
  bot_le := fun p ↦ zero_le' p.1

/-- Multiplication on `S_d` is commutative (as it is the lattice meet). -/
theorem IsDomainSemiring.mul_comm_domSet (hd : IsDomainSemiring d) {p q : S}
    (hp : p ∈ domSet d) (hq : q ∈ domSet d) : p * q = q * p := by
  let _ : DistribLattice (domSet d) := hd.domSetDistribLattice
  exact congrArg Subtype.val (inf_comm (⟨p, hp⟩ : domSet d) ⟨q, hq⟩)

/-- Least left absorption `\eqref{eq:lla}` holds for all `p ∈ S_d` in any domain semiring
(`main.tex:317-319`). -/
theorem IsDomainSemiring.lla (hd : IsDomainSemiring d) : SatisfiesLLA (domSet d) d := by
  rw [satisfiesLLA_iff]
  intro x p hp
  constructor
  · intro hle
    calc x = d x * x := (hd.dom_mul_self x).symm
      _ ≤ p * x := mul_le_mul' hle le_rfl
  · intro hle
    calc d x ≤ d (p * x) := hd.dom_mono hle
      _ = p * d x := hd.dom_mul_of_mem_domSet hp x
      _ ≤ p * 1 := mul_le_mul' le_rfl (hd.dom_le_one x)
      _ = p := mul_one p

/-- Proposition 2.9 (`\label{P:max-ds}`, `main.tex:309-312`): the domain algebra `S_d` of a domain
semiring `S` contains `maxTestSet S`, the largest boolean subalgebra of `S₁`. -/
theorem IsDomainSemiring.maxTestSet_subset_domSet (hd : IsDomainSemiring d) :
    maxTestSet S ⊆ domSet d := by
  intro q hq
  rw [mem_maxTestSet, isComplementedSubid_iff] at hq
  obtain ⟨hq1, q', _, hadd, _, hmul'⟩ := hq
  have hd0 : d (q' * d q) = 0 := by
    rw [hd.dom_mul_dom q' q, hmul', hd.dom_zero]
  have hq'dq : q' * d q = 0 := by
    apply le_zero_iff'.mp
    calc q' * d q ≤ d (q' * d q) * (q' * d q) := hd.le_dom_mul (q' * d q)
      _ = 0 * (q' * d q) := by rw [hd0]
      _ = 0 := zero_mul _
  rw [mem_domSet]
  apply le_antisymm
  · calc d q = 1 * d q := (one_mul (d q)).symm
      _ = (q + q') * d q := by rw [hadd]
      _ = q * d q + q' * d q := add_mul q q' (d q)
      _ = q * d q := by rw [hq'dq, add_zero]
      _ ≤ q * 1 := mul_le_mul' le_rfl (hd.dom_le_one q)
      _ = q := mul_one q
  · calc q ≤ d q * q := hd.le_dom_mul q
      _ ≤ d q * 1 := mul_le_mul' le_rfl hq1
      _ = d q := mul_one (d q)

/-- Proposition 2.9 (`\label{P:max-ds}`, `main.tex:309-312`), subalgebra form: `S_d` contains
every boolean subalgebra of `S₁`. -/
theorem IsDomainSemiring.testAlgebra_subset_domSet (hd : IsDomainSemiring d)
    {B : Set S} (hB : IsTestAlgebra B) : B ⊆ domSet d :=
  hB.subset_maxTestSet.trans hd.maxTestSet_subset_domSet

/-- Lemma 2.11 (`\label{P:d-adj}`, `main.tex:322-332`): in any bounded domain semiring `S`,
`\eqref{eq:d-adj}` holds for all `p ∈ S_d`. -/
theorem IsDomainSemiring.dAdj [OrderTop S] (hd : IsDomainSemiring d) :
    SatisfiesDAdj (domSet d) d := by
  rw [satisfiesDAdj_iff]
  intro x p hp
  constructor
  · intro hle
    calc x = d x * x := (hd.dom_mul_self x).symm
      _ ≤ p * x := mul_le_mul' hle le_rfl
      _ ≤ p * ⊤ := mul_le_mul' le_rfl le_top
  · intro hle
    calc d x ≤ d (p * ⊤) := hd.dom_mono hle
      _ = p * d ⊤ := hd.dom_mul_of_mem_domSet hp ⊤
      _ = p * 1 := by rw [hd.dom_top]
      _ = p := mul_one p

/-- Lemma 2.11 (`\label{P:d-adj}`, `main.tex:322-332`), `GaloisConnection` form: `d : S → S_d`
is left adjoint to `p ↦ p * ⊤`. -/
theorem IsDomainSemiring.galoisConnection [OrderTop S] (hd : IsDomainSemiring d) :
    GaloisConnection (fun x : S ↦ (⟨d x, hd.dom_mem_domSet x⟩ : domSet d))
      (fun p : domSet d ↦ p.1 * ⊤) :=
  fun x p ↦ satisfiesDAdj_iff.mp hd.dAdj x p.1 p.2

/-- The domain algebra `S_d` of a domain semiring is a boolean test algebra iff every element of
`S_d` has a complement in `S_d`. -/
theorem IsDomainSemiring.isTestAlgebra_domSet_iff (hd : IsDomainSemiring d) :
    IsTestAlgebra (domSet d) ↔ ∀ p ∈ domSet d, ∃ q ∈ domSet d, p + q = 1 ∧ p * q = 0 := by
  constructor
  · intro hB p hp
    obtain ⟨q, hqB, hadd, hmul, _⟩ := hB.exists_compl hp
    exact ⟨q, hqB, hadd, hmul⟩
  · intro hcompl
    have hsub : ∀ ⦃p : S⦄, p ∈ domSet d → p ≤ 1 :=
      fun _ hp ↦ mem_subidentities.mp (hd.domSet_subset_subidentities hp)
    obtain ⟨inst, hle, hsup, _, hbot, htop⟩ :=
      subidBooleanAlgebra hsub hd.zero_mem_domSet hd.one_mem_domSet
        (fun _ _ hp hq ↦ hd.add_mem_domSet hp hq) (fun _ _ hp hq ↦ hd.mul_mem_domSet hp hq)
        (fun _ hp ↦ hd.mul_self_of_mem_domSet hp) hcompl
    exact ⟨hsub, hd.zero_mem_domSet, hd.one_mem_domSet,
      fun _ _ hp hq ↦ hd.add_mem_domSet hp hq, fun _ _ hp hq ↦ hd.mul_mem_domSet hp hq,
      inst, hle, hsup, hbot, htop⟩

/-- Lemma 2.14 (`\label{P:dom-ad}`, `main.tex:366-374`): every domain semiring with boolean domain
algebra is an antidomain semiring with `ad = (·)' ∘ d`. -/
theorem IsDomainSemiring.toAntidomainSemiring (hd : IsDomainSemiring d)
    (hB : IsTestAlgebra (domSet d)) :
    IsAntidomainSemiring (testCompl hB ∘ d) := by
  rw [isAntidomainSemiring_iff]
  have hcomp_comp : ∀ x : S, (testCompl hB ∘ d) ((testCompl hB ∘ d) x) = d x := by
    intro x
    have hmem : testCompl hB (d x) ∈ domSet d := testCompl_mem hB (hd.dom_mem_domSet x)
    change testCompl hB (d (testCompl hB (d x))) = d x
    rw [mem_domSet.mp hmem, testCompl_testCompl hB (hd.dom_mem_domSet x)]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact (testAlgebra_le_mul_iff_compl_mul_eq_zero hB x (hd.dom_mem_domSet x)).mp
      (hd.le_dom_mul x)
  · intro x
    change testCompl hB (d x) + (testCompl hB ∘ d) ((testCompl hB ∘ d) x) = 1
    rw [hcomp_comp x]
    exact testCompl_add hB (hd.dom_mem_domSet x)
  · intro x y
    rw [hcomp_comp y]
    change testCompl hB (d (x * y)) ≤ testCompl hB (d (x * d y))
    rw [hd.dom_mul_dom x y]

end DomainSemiringTheory

section AntidomainTheory

variable {S : Type u} [IdemSemiring S] {ad : S → S}

/-- In an antidomain semiring, `ad x ≤ 1`. -/
theorem IsAntidomainSemiring.ad_le_one (had : IsAntidomainSemiring ad) (x : S) : ad x ≤ 1 := by
  calc ad x ≤ ad x + ad (ad x) := le_self_add
    _ = 1 := had.ad_add_ad_ad x

/-- In an antidomain semiring, `ad (ad x) ≤ 1`. -/
theorem IsAntidomainSemiring.ad_ad_le_one (had : IsAntidomainSemiring ad) (x : S) :
    ad (ad x) ≤ 1 :=
  had.ad_le_one (ad x)

/-- In an antidomain semiring, `ad (ad x) * x = x`. -/
theorem IsAntidomainSemiring.ad_ad_mul_self (had : IsAntidomainSemiring ad) (x : S) :
    ad (ad x) * x = x := by
  calc ad (ad x) * x = ad x * x + ad (ad x) * x := by rw [had.ad_mul_self x, zero_add]
    _ = (ad x + ad (ad x)) * x := (add_mul _ _ _).symm
    _ = 1 * x := by rw [had.ad_add_ad_ad x]
    _ = x := one_mul x

/-- In an antidomain semiring, `ad x * ad (ad x) = 0`. -/
theorem IsAntidomainSemiring.ad_mul_ad_ad (had : IsAntidomainSemiring ad) (x : S) :
    ad x * ad (ad x) = 0 := by
  have h1 : (1 : S) ≤ ad (ad x * ad (ad x)) := by
    calc (1 : S) = ad 0 := had.ad_zero.symm
      _ = ad (ad x * x) := by rw [had.ad_mul_self x]
      _ ≤ ad (ad x * ad (ad x)) := add_eq_right_iff_le.mp (had.ad_mul_le (ad x) x)
  have hEq : ad (ad x * ad (ad x)) = 1 := le_antisymm (had.ad_le_one _) h1
  calc ad x * ad (ad x) = 1 * (ad x * ad (ad x)) := (one_mul _).symm
    _ = ad (ad x * ad (ad x)) * (ad x * ad (ad x)) := by rw [hEq]
    _ = 0 := had.ad_mul_self _

/-- In an antidomain semiring, `ad (ad (ad x)) = ad x`. -/
theorem IsAntidomainSemiring.ad_ad_ad (had : IsAntidomainSemiring ad) (x : S) :
    ad (ad (ad x)) = ad x := by
  apply le_antisymm
  · calc ad (ad (ad x)) = ad (ad (ad x)) * 1 := (mul_one _).symm
      _ = ad (ad (ad x)) * (ad x + ad (ad x)) := by rw [had.ad_add_ad_ad x]
      _ = ad (ad (ad x)) * ad x + ad (ad (ad x)) * ad (ad x) := mul_add _ _ _
      _ = ad (ad (ad x)) * ad x := by rw [had.ad_mul_self (ad (ad x)), add_zero]
      _ ≤ 1 * ad x := mul_le_mul' (had.ad_le_one _) le_rfl
      _ = ad x := one_mul _
  · have h1 : (1 : S) ≤ ad (ad x * ad (ad (ad (ad x)))) := by
      calc (1 : S) = ad 0 := had.ad_zero.symm
        _ = ad (ad x * ad (ad x)) := by rw [had.ad_mul_ad_ad x]
        _ ≤ ad (ad x * ad (ad (ad (ad x)))) :=
          add_eq_right_iff_le.mp (had.ad_mul_le (ad x) (ad (ad x)))
    have hEq : ad (ad x * ad (ad (ad (ad x)))) = 1 := le_antisymm (had.ad_le_one _) h1
    have hzero : ad x * ad (ad (ad (ad x))) = 0 := by
      calc ad x * ad (ad (ad (ad x))) = 1 * (ad x * ad (ad (ad (ad x)))) := (one_mul _).symm
        _ = ad (ad x * ad (ad (ad (ad x)))) * (ad x * ad (ad (ad (ad x)))) := by rw [hEq]
        _ = 0 := had.ad_mul_self _
    calc ad x = ad x * 1 := (mul_one _).symm
      _ = ad x * (ad (ad (ad x)) + ad (ad (ad (ad x)))) := by rw [had.ad_add_ad_ad (ad (ad x))]
      _ = ad x * ad (ad (ad x)) + ad x * ad (ad (ad (ad x))) := mul_add _ _ _
      _ = ad x * ad (ad (ad x)) := by rw [hzero, add_zero]
      _ ≤ 1 * ad (ad (ad x)) := mul_le_mul' (had.ad_le_one x) le_rfl
      _ = ad (ad (ad x)) := one_mul _

/-- In an antidomain semiring, the domain algebra `S_d` for `d = ad ∘ ad` equals `maxTestSet S`
(`main.tex:353-355`). -/
theorem IsAntidomainSemiring.domSet_eq_maxTestSet (had : IsAntidomainSemiring ad) :
    domSet (ad ∘ ad) = maxTestSet S := by
  ext p
  rw [mem_domSet, mem_maxTestSet, isComplementedSubid_iff]
  constructor
  · intro hp
    change ad (ad p) = p at hp
    refine ⟨hp ▸ had.ad_ad_le_one p, ad p, had.ad_le_one p, ?_, ?_, ?_⟩
    · calc p + ad p = ad p + p := add_comm p (ad p)
        _ = ad p + ad (ad p) := by rw [hp]
        _ = 1 := had.ad_add_ad_ad p
    · calc p * ad p = ad (ad p) * ad p := by rw [hp]
        _ = 0 := had.ad_mul_self (ad p)
    · exact had.ad_mul_self p
  · rintro ⟨hp1, q, _, hadd, _, hmul'⟩
    have h1 : (1 : S) ≤ ad (q * ad (ad p)) := by
      calc (1 : S) = ad 0 := had.ad_zero.symm
        _ = ad (q * p) := by rw [hmul']
        _ ≤ ad (q * ad (ad p)) := add_eq_right_iff_le.mp (had.ad_mul_le q p)
    have hEq : ad (q * ad (ad p)) = 1 := le_antisymm (had.ad_le_one _) h1
    have hqdp : q * ad (ad p) = 0 := by
      calc q * ad (ad p) = 1 * (q * ad (ad p)) := (one_mul _).symm
        _ = ad (q * ad (ad p)) * (q * ad (ad p)) := by rw [hEq]
        _ = 0 := had.ad_mul_self _
    change ad (ad p) = p
    apply le_antisymm
    · calc ad (ad p) = 1 * ad (ad p) := (one_mul _).symm
        _ = (p + q) * ad (ad p) := by rw [hadd]
        _ = p * ad (ad p) + q * ad (ad p) := add_mul _ _ _
        _ = p * ad (ad p) := by rw [hqdp, add_zero]
        _ ≤ p * 1 := mul_le_mul' le_rfl (had.ad_ad_le_one p)
        _ = p := mul_one p
    · calc p = ad (ad p) * p := (had.ad_ad_mul_self p).symm
        _ ≤ ad (ad p) * 1 := mul_le_mul' le_rfl hp1
        _ = ad (ad p) := mul_one _

/-- Lemma 2.13 (`\label{P:ad-testd}`, `main.tex:357-360`): if `(S, ad)` is an antidomain semiring,
then `(S, S_d, d)` with `d = ad ∘ ad` is a test dioid with domain. -/
theorem IsAntidomainSemiring.toTestDioidWithDomain (had : IsAntidomainSemiring ad) :
    IsTestDioidWithDomain (domSet (ad ∘ ad)) (ad ∘ ad) := by
  have hB : IsTestAlgebra (domSet (ad ∘ ad)) := by
    rw [had.domSet_eq_maxTestSet]
    exact maxTestSet_isTestAlgebra
  refine ⟨⟨hB, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    rw [mem_domSet]
    change ad (ad (ad (ad x))) = ad (ad x)
    rw [had.ad_ad_ad x]
  · intro x
    exact le_of_eq (had.ad_ad_mul_self x).symm
  · intro p hp x
    have h1 : (1 : S) ≤ ad (ad p * ad (ad (p * x))) := by
      calc (1 : S) = ad 0 := had.ad_zero.symm
        _ = ad ((ad p * p) * x) := by rw [had.ad_mul_self p, zero_mul]
        _ = ad (ad p * (p * x)) := by rw [mul_assoc]
        _ ≤ ad (ad p * ad (ad (p * x))) :=
          add_eq_right_iff_le.mp (had.ad_mul_le (ad p) (p * x))
    have hEq : ad (ad p * ad (ad (p * x))) = 1 := le_antisymm (had.ad_le_one _) h1
    have hzero : ad p * ad (ad (p * x)) = 0 := by
      calc ad p * ad (ad (p * x)) = 1 * (ad p * ad (ad (p * x))) := (one_mul _).symm
        _ = ad (ad p * ad (ad (p * x))) * (ad p * ad (ad (p * x))) := by rw [hEq]
        _ = 0 := had.ad_mul_self _
    have hpadd : p + ad p = 1 := by
      have hp' : ad (ad p) = p := mem_domSet.mp hp
      calc p + ad p = ad p + p := add_comm p (ad p)
        _ = ad p + ad (ad p) := by rw [hp']
        _ = 1 := had.ad_add_ad_ad p
    change ad (ad (p * x)) ≤ p
    calc ad (ad (p * x)) = 1 * ad (ad (p * x)) := (one_mul _).symm
      _ = (p + ad p) * ad (ad (p * x)) := by rw [hpadd]
      _ = p * ad (ad (p * x)) + ad p * ad (ad (p * x)) := add_mul _ _ _
      _ = p * ad (ad (p * x)) := by rw [hzero, add_zero]
      _ ≤ p * 1 := mul_le_mul' le_rfl (had.ad_ad_le_one (p * x))
      _ = p := mul_one p
  · intro x y
    change ad (ad (x * ad (ad y))) ≤ ad (ad (x * y))
    have hadle : ad (x * y) ≤ ad (x * ad (ad y)) :=
      add_eq_right_iff_le.mp (had.ad_mul_le x y)
    have hzero : ad (x * y) * ad (ad (x * ad (ad y))) = 0 := by
      apply le_zero_iff'.mp
      calc ad (x * y) * ad (ad (x * ad (ad y)))
          ≤ ad (x * ad (ad y)) * ad (ad (x * ad (ad y))) := mul_le_mul' hadle le_rfl
        _ = 0 := had.ad_mul_ad_ad _
    calc ad (ad (x * ad (ad y)))
        = 1 * ad (ad (x * ad (ad y))) := (one_mul _).symm
      _ = (ad (x * y) + ad (ad (x * y))) * ad (ad (x * ad (ad y))) := by
        rw [had.ad_add_ad_ad (x * y)]
      _ = ad (x * y) * ad (ad (x * ad (ad y))) +
          ad (ad (x * y)) * ad (ad (x * ad (ad y))) := add_mul _ _ _
      _ = ad (ad (x * y)) * ad (ad (x * ad (ad y))) := by rw [hzero, zero_add]
      _ ≤ ad (ad (x * y)) * 1 := mul_le_mul' le_rfl (had.ad_ad_le_one _)
      _ = ad (ad (x * y)) := mul_one _

/-- Lemma 2.13 (`\label{P:ad-testd}`, `main.tex:357-360`), raw-semiring form: any semiring with
an antidomain operation becomes a test dioid with domain under its induced dioid structure. -/
theorem IsAntidomainSemiring.toTestDioidWithDomain_semiring {R : Type u} [Semiring R]
    {ad : R → R} (had : IsAntidomainSemiring ad) :
    @IsTestDioidWithDomain R had.toIdemSemiring (domSet (ad ∘ ad)) (ad ∘ ad) :=
  @IsAntidomainSemiring.toTestDioidWithDomain R had.toIdemSemiring ad had

end AntidomainTheory

section Fullness

variable {S : Type u} [IdemSemiring S]

/-- A dioid is full iff `S₁` is a test algebra of `S` (`main.tex:188-197`, Lemma 2.2). -/
theorem isFullDioid_iff_isTestAlgebra_subidentities :
    IsFullDioid S ↔ IsTestAlgebra (subidentities S) := by
  constructor
  · rintro ⟨inst, hle, hsup, _, hbot, htop⟩
    exact ⟨fun _ hp ↦ mem_subidentities.mp hp, zero_mem_subidentities, one_mem_subidentities,
      fun _ _ hp hq ↦ add_mem_subidentities hp hq,
      fun _ _ hp hq ↦ mul_mem_subidentities hp hq,
      inst, hle, hsup, hbot, htop⟩
  · intro hB
    obtain ⟨inst, hle, hsup, hbot, htop⟩ := hB.exists_booleanAlgebra
    exact ⟨inst, hle, hsup,
      fun p q ↦ testAlgebra_mul_eq_inf hB inst hle hsup hbot htop p q, hbot, htop⟩

/-- A dioid is full iff `maxTestSet S = subidentities S`. -/
theorem isFullDioid_iff_maxTestSet_eq_subidentities :
    IsFullDioid S ↔ maxTestSet S = subidentities S := by
  rw [isFullDioid_iff_isTestAlgebra_subidentities]
  constructor
  · intro hB
    exact Set.Subset.antisymm
      (fun _ hp ↦ mem_subidentities.mpr (isComplementedSubid_iff.mp (mem_maxTestSet.mp hp)).1)
      hB.subset_maxTestSet
  · intro hEq
    rw [← hEq]
    exact maxTestSet_isTestAlgebra

/-- Fullness via left complements (`main.tex:487-491`): a dioid `S` is full iff every `p ∈ S₁`
has `q ∈ S₁` with `p + q = 1` and `q * p = 0`. -/
theorem isFullDioid_iff_complemented :
    IsFullDioid S ↔ ∀ p : S, p ≤ 1 → ∃ q : S, q ≤ 1 ∧ p + q = 1 ∧ q * p = 0 := by
  constructor
  · intro hfull p hp
    have hB := isFullDioid_iff_isTestAlgebra_subidentities.mp hfull
    obtain ⟨q, hq, hadd, _, hmul'⟩ := hB.exists_compl (mem_subidentities.mpr hp)
    exact ⟨q, mem_subidentities.mp hq, hadd, hmul'⟩
  · intro hcomp
    have hidem : ∀ ⦃p : S⦄, p ∈ subidentities S → p * p = p := by
      intro p hp
      obtain ⟨q, _, hadd, hqp⟩ := hcomp p (mem_subidentities.mp hp)
      calc p * p = p * p + q * p := by rw [hqp, add_zero]
        _ = (p + q) * p := (add_mul p q p).symm
        _ = 1 * p := by rw [hadd]
        _ = p := one_mul p
    have hcompl2 : ∀ ⦃p : S⦄, p ∈ subidentities S →
        ∃ q ∈ subidentities S, p + q = 1 ∧ p * q = 0 := by
      intro p hp
      obtain ⟨q, hq, hadd, hqp⟩ := hcomp p (mem_subidentities.mp hp)
      have hpq : p * q = 0 := by
        have hmem : p * q ∈ subidentities S :=
          mul_mem_subidentities hp (mem_subidentities.mpr hq)
        calc p * q = (p * q) * (p * q) := (hidem hmem).symm
          _ = p * (q * p) * q := by rw [mul_assoc, mul_assoc, ← mul_assoc q p q]
          _ = p * 0 * q := by rw [hqp]
          _ = 0 := by rw [mul_zero, zero_mul]
      exact ⟨q, mem_subidentities.mpr hq, hadd, hpq⟩
    obtain ⟨inst, hle, hsup, hinf, hbot, htop⟩ :=
      subidBooleanAlgebra (fun _ hp ↦ mem_subidentities.mp hp)
        zero_mem_subidentities one_mem_subidentities
        (fun _ _ hp hq ↦ add_mem_subidentities hp hq)
        (fun _ _ hp hq ↦ mul_mem_subidentities hp hq) hidem hcompl2
    exact ⟨inst, hle, hsup, hinf, hbot, htop⟩

/-- Aside on fullness (`main.tex:393-396`): a test dioid with domain is full whenever `S_d = S₁`.
-/
theorem IsTestDioidWithDomain.isFullDioid_of_domSet_eq_subidentities {B : Set S} {d : S → S}
    (hd : IsTestDioidWithDomain B d) (heq : domSet d = subidentities S) : IsFullDioid S := by
  rw [isFullDioid_iff_isTestAlgebra_subidentities, ← heq, ← hd.testAlgebra_eq_domSet_eq_range.1]
  exact hd.isTestAlgebra

/-- Aside on fullness (`main.tex:393-396`): an antidomain semiring is full whenever `S_d = S₁`. -/
theorem IsAntidomainSemiring.isFullDioid_of_domSet_eq_subidentities {ad : S → S}
    (had : IsAntidomainSemiring ad) (heq : domSet (ad ∘ ad) = subidentities S) :
    IsFullDioid S :=
  had.toTestDioidWithDomain.isFullDioid_of_domSet_eq_subidentities heq

/-- Aside on fullness (`main.tex:398-399`): a domain semiring `S` is full iff its domain algebra
`S_d` is boolean and equals `S₁`. -/
theorem IsDomainSemiring.isFullDioid_iff {d : S → S} (hd : IsDomainSemiring d) :
    IsFullDioid S ↔ IsTestAlgebra (domSet d) ∧ domSet d = subidentities S := by
  constructor
  · intro hfull
    have hS1 : IsTestAlgebra (subidentities S) :=
      isFullDioid_iff_isTestAlgebra_subidentities.mp hfull
    have heq : domSet d = subidentities S :=
      Set.Subset.antisymm hd.domSet_subset_subidentities (hd.testAlgebra_subset_domSet hS1)
    exact ⟨heq ▸ hS1, heq⟩
  · rintro ⟨hB, heq⟩
    rw [isFullDioid_iff_isTestAlgebra_subidentities, ← heq]
    exact hB

/-- Remark (`main.tex:493-495`): in any test dioid with domain (or antidomain semiring),
`S_d = S₁` holds iff `x ≤ 1 → d x = x` for all `x ∈ S`. -/
theorem IsTestDioidWithDomain.domSet_eq_subidentities_iff {B : Set S} {d : S → S}
    (hd : IsTestDioidWithDomain B d) :
    domSet d = subidentities S ↔ ∀ x : S, x ≤ 1 → d x = x := by
  constructor
  · intro heq x hx
    have hmem : x ∈ domSet d := heq ▸ mem_subidentities.mpr hx
    exact mem_domSet.mp hmem
  · intro h
    apply Set.Subset.antisymm
    · intro x hx
      rw [mem_subidentities, ← mem_domSet.mp hx]
      exact hd.isTestAlgebra.subset_subid (hd.dom_mem x)
    · exact fun x hx ↦ mem_domSet.mpr (h x (mem_subidentities.mp hx))

end Fullness

end Papers.arxiv_2011_04704
