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

public import Mathlib.Data.Fintype.Order
public import Papers.arxiv_2011_04704.DomainOps

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Coincidence Result and Boolean Examples (Sections 3–4 of "Domain Semirings United")

This module formalizes Section 3 and Section 4 (*Examples*) of
Uli Fahrenberg, Christian Johansen, Georg Struth, and Krzysztof Ziemiánski,
*Domain Semirings United* (`arXiv:2011.04704`).

## Main results

* `Papers.arxiv_2011_04704.IsTestDioidWithDomain.toDomainSemiring` and
  `Papers.arxiv_2011_04704.IsTestDioidWithDomain.toAntidomainSemiring`: every test dioid with
  domain `(S, B, d)` is a domain semiring with `S_d = B` and an antidomain semiring with
  `ad = (·)' ∘ d` (Proposition 3.1).
* `Papers.arxiv_2011_04704.fullDioid_lla_iff_predomain`: equivalence of `\eqref{eq:lla}` and
  the predomain axioms for arbitrary `d : S → S` on a full dioid
  (Corollary 3.2).
* `Papers.arxiv_2011_04704.fullDioid_of_lla_isTestDioidWithPredomain`: a full dioid with a map
  satisfying `\eqref{eq:lla}` is a test dioid with predomain with `S_d = S₁`
  (Lemma 3.3).
* `Papers.arxiv_2011_04704.IsDomainSemiring.toTestDioidWithDomain_of_full`: every full domain
  semiring `(S, d)` gives a test dioid with domain `(S, S_d, d)`
  (Proposition 3.4).
* `Papers.arxiv_2011_04704.fullTestDioid_domain_iff_domainSemiring`: a full test dioid is a
  test dioid with domain iff it is a domain semiring (Theorem 3.5).
* `Papers.arxiv_2011_04704.BooleanMonoid.isFullDioid` and
  `Papers.arxiv_2011_04704.booleanMonoid_domain_iff_domainSemiring`: every boolean monoid is a
  full bounded dioid, hence is a test dioid with domain iff it is a domain semiring
  (Corollary 4.1).
* `Papers.arxiv_2011_04704.BooleanMonoid.toBooleanQuantaleOfFintype`,
  `Papers.arxiv_2011_04704.BooleanQuantale.subidentitiesCompleteBooleanAlgebra`, and
  `Papers.arxiv_2011_04704.booleanQuantale_domain_iff_domainSemiring`: finite boolean monoids
  are boolean quantales, `Q₁` is a complete boolean algebra in a boolean quantale, and the
  coincidence theorem specializes to boolean quantales (`main.tex:550-559`).
* `Papers.arxiv_2011_04704.domSet_eq_subidentities_of_dom_inf_one`: in a domain semiring with
  meet, `d (x ⊓ 1) = x ⊓ 1` forces `S_d = S₁`, and hence fullness for antidomain semirings with
  meet (`main.tex:563-568`).
-/

public section

namespace Papers.arxiv_2011_04704

universe u

section Coincidence

variable {S : Type u} [IdemSemiring S]

/-- Proposition 3.1 (domain semiring part, `main.tex:410-422`):
if `(S, B, d)` is a test dioid with domain, then `(S, d)` is a domain semiring with `S_d = B`. -/
theorem IsTestDioidWithDomain.toDomainSemiring {B : Set S} {d : S → S}
    (hd : IsTestDioidWithDomain B d) :
    IsDomainSemiring d ∧ domSet d = B := by
  have hB : IsTestAlgebra B := hd.isTestAlgebra
  have hadd : ∀ x y : S, d (x + y) = d x + d y := by
    intro x y
    have hxyB : d x + d y ∈ B := hB.add_mem (hd.dom_mem x) (hd.dom_mem y)
    have hlla := satisfiesLLA_iff.mp hd.toIsTestDioidWithPredomain.lla
    have hiff : ∀ p ∈ B, d (x + y) ≤ p ↔ d x + d y ≤ p := by
      intro p hpB
      rw [hlla (x + y) p hpB, testAlgebra_le_mul_iff_compl_mul_eq_zero hB (x + y) hpB,
        mul_add, ← le_zero_iff', add_le_iff, le_zero_iff', le_zero_iff',
        ← testAlgebra_le_mul_iff_compl_mul_eq_zero hB x hpB,
        ← testAlgebra_le_mul_iff_compl_mul_eq_zero hB y hpB,
        ← hlla x p hpB, ← hlla y p hpB, add_le_iff]
    apply le_antisymm
    · exact (hiff (d x + d y) hxyB).mpr le_rfl
    · exact (hiff (d (x + y)) (hd.dom_mem (x + y))).mp le_rfl
  refine ⟨isDomainSemiring_iff.mpr ⟨hd.le_dom_mul, hd.dom_mul_dom,
    fun x ↦ hB.subset_subid (hd.dom_mem x), hd.toIsTestDioidWithPredomain.dom_zero, hadd⟩,
    hd.testAlgebra_eq_domSet_eq_range.1.symm⟩

/-- Proposition 3.1 (antidomain part, `main.tex:410-422`):
if `(S, B, d)` is a test dioid with domain, then `(S, (·)' ∘ d)` is an antidomain semiring. -/
theorem IsTestDioidWithDomain.toAntidomainSemiring {B : Set S} {d : S → S}
    (hd : IsTestDioidWithDomain B d) :
    IsAntidomainSemiring (testCompl hd.isTestAlgebra ∘ d) := by
  obtain ⟨hdom, hEq⟩ := hd.toDomainSemiring
  have hBdom : IsTestAlgebra (domSet d) := hEq.symm ▸ hd.isTestAlgebra
  have hfun : testCompl hd.isTestAlgebra ∘ d = testCompl hBdom ∘ d := by
    funext x
    have hmem : d x ∈ domSet d := hdom.dom_mem_domSet x
    have hmemB : d x ∈ B := hd.dom_mem x
    have hcmem : testCompl hBdom (d x) ∈ B := hEq ▸ testCompl_mem hBdom hmem
    exact testCompl_eq_of_compl hd.isTestAlgebra hmemB hcmem
      (add_testCompl hBdom hmem) (mul_testCompl hBdom hmem)
  rw [hfun]
  exact hdom.toAntidomainSemiring hBdom

/-- Interdefinability round-trip (`main.tex:424-427`): starting from a test dioid with domain
`(S, B, d)`, taking `ad = (·)' ∘ d` and then `ad ∘ ad` recovers `d`. -/
theorem IsTestDioidWithDomain.antidomain_comp_self {B : Set S} {d : S → S}
    (hd : IsTestDioidWithDomain B d) (x : S) :
    (testCompl hd.isTestAlgebra ∘ d) ((testCompl hd.isTestAlgebra ∘ d) x) = d x := by
  have hEq : B = domSet d := hd.testAlgebra_eq_domSet_eq_range.1
  have hmem : testCompl hd.isTestAlgebra (d x) ∈ domSet d :=
    hEq ▸ testCompl_mem hd.isTestAlgebra (hd.dom_mem x)
  change testCompl hd.isTestAlgebra (d (testCompl hd.isTestAlgebra (d x))) = d x
  rw [mem_domSet.mp hmem, testCompl_testCompl hd.isTestAlgebra (hd.dom_mem x)]

/-- Interdefinability round-trip (`main.tex:424-427`): starting from an antidomain semiring
`(S, ad)`, taking `d = ad ∘ ad` and then `(·)' ∘ d` recovers `ad`. -/
theorem IsAntidomainSemiring.testCompl_comp_dom {ad : S → S} (had : IsAntidomainSemiring ad)
    (x : S) :
    testCompl had.toTestDioidWithDomain.isTestAlgebra ((ad ∘ ad) x) = ad x := by
  have hB := had.toTestDioidWithDomain.isTestAlgebra
  have hdx : ad (ad x) ∈ domSet (ad ∘ ad) := had.toTestDioidWithDomain.dom_mem x
  have hadx : ad x ∈ domSet (ad ∘ ad) := by
    rw [mem_domSet]
    exact had.ad_ad_ad x
  exact testCompl_eq_of_compl hB hdx hadx
    (by rw [add_comm]; exact had.ad_add_ad_ad x) (had.ad_mul_self (ad x))

/-- Corollary 3.2 (`\label{P:fds-tdd-cor}`, `main.tex:432-445`): in a full dioid `S` with an
arbitrary map `d : S → S`, `\eqref{eq:lla}` holds for all `x ∈ S` and `p ∈ S₁` iff the predomain
axioms `x ≤ d x * x` and `d (p * x) ≤ p` hold for all `x ∈ S` and `p ∈ S₁`. -/
theorem fullDioid_lla_iff_predomain (hfull : IsFullDioid S) (d : S → S) :
    SatisfiesLLA (subidentities S) d ↔
      (∀ x : S, x ≤ d x * x) ∧ (∀ x : S, ∀ p ∈ subidentities S, d (p * x) ≤ p) := by
  have hS1 : IsTestAlgebra (subidentities S) :=
    isFullDioid_iff_isTestAlgebra_subidentities.mp hfull
  constructor
  · intro hlla
    have hd_mem : ∀ x : S, d x ∈ subidentities S := by
      intro x
      rw [mem_subidentities]
      exact (satisfiesLLA_iff.mp hlla x 1 one_mem_subidentities).mpr (by rw [one_mul])
    have hpre : IsTestDioidWithPredomain (subidentities S) d :=
      (testDioidWithPredomain_iff_lla hS1 hd_mem).mpr hlla
    exact ⟨hpre.le_dom_mul, fun x p hp ↦ hpre.dom_mul_le hp x⟩
  · rintro ⟨h1, h2⟩
    have hd_mem : ∀ x : S, d x ∈ subidentities S := by
      intro x
      rw [mem_subidentities]
      simpa [one_mul] using h2 x 1 one_mem_subidentities
    have hpre : IsTestDioidWithPredomain (subidentities S) d :=
      ⟨hS1, hd_mem, h1, fun _ hp x ↦ h2 x _ hp⟩
    exact (testDioidWithPredomain_iff_lla hS1 hd_mem).mp hpre

/-- Lemma 3.3 (`\label{P:fds-tdd-lem}`, `main.tex:446-458`): let `S` be a full dioid with a map
`d : S → S` satisfying `\eqref{eq:lla}` for all `x ∈ S` and `p ∈ S₁`. Then `(S, S₁, d)` is a test
dioid with predomain and `S_d = S₁`. -/
theorem fullDioid_of_lla_isTestDioidWithPredomain (hfull : IsFullDioid S) {d : S → S}
    (hlla : SatisfiesLLA (subidentities S) d) :
    IsTestDioidWithPredomain (subidentities S) d ∧ domSet d = subidentities S := by
  have hS1 : IsTestAlgebra (subidentities S) :=
    isFullDioid_iff_isTestAlgebra_subidentities.mp hfull
  obtain ⟨h1, h2⟩ := (fullDioid_lla_iff_predomain hfull d).mp hlla
  have hd_mem : ∀ x : S, d x ∈ subidentities S := by
    intro x
    rw [mem_subidentities]
    simpa [one_mul] using h2 x 1 one_mem_subidentities
  have hpre : IsTestDioidWithPredomain (subidentities S) d :=
    ⟨hS1, hd_mem, h1, fun _ hp x ↦ h2 x _ hp⟩
  exact ⟨hpre, hpre.testAlgebra_eq_domSet_eq_range.1.symm⟩

/-- Proposition 3.4 (`\label{P:fds-tdd}`, `main.tex:460-470`): if `(S, d)` is a full domain
semiring, then `(S, S_d, d)` is a test dioid with domain (and `S_d = S₁`). -/
theorem IsDomainSemiring.toTestDioidWithDomain_of_full (hfull : IsFullDioid S) {d : S → S}
    (hd : IsDomainSemiring d) :
    IsTestDioidWithDomain (domSet d) d ∧ domSet d = subidentities S := by
  have hEq : domSet d = subidentities S := (hd.isFullDioid_iff.mp hfull).2
  have hlla : SatisfiesLLA (subidentities S) d := hEq ▸ hd.lla
  obtain ⟨hpre, _⟩ := fullDioid_of_lla_isTestDioidWithPredomain hfull hlla
  have hdom : IsTestDioidWithDomain (subidentities S) d :=
    ⟨hpre, fun x y ↦ le_of_eq (hd.dom_mul_dom x y)⟩
  exact ⟨hEq.symm ▸ hdom, hEq⟩

/-- Theorem 3.5 (`\label{P:main-thm}`, `main.tex:476-479`): a full test dioid `(S, S₁)` is a test
dioid with domain if and only if `(S, d)` is a domain semiring. -/
theorem fullTestDioid_domain_iff_domainSemiring (hfull : IsFullDioid S) (d : S → S) :
    IsTestDioidWithDomain (subidentities S) d ↔ IsDomainSemiring d := by
  constructor
  · intro htd
    exact htd.toDomainSemiring.1
  · intro hd
    obtain ⟨htd, hEq⟩ := hd.toTestDioidWithDomain_of_full hfull
    exact hEq ▸ htd

/-- Theorem 3.5, existential-test-algebra form: on a full dioid `S`,
`d` makes `S` a test dioid with domain for some test algebra `B` iff `(S, d)` is a domain
semiring (and any such `B` must equal `S₁`). -/
theorem fullDioid_exists_testDioidWithDomain_iff_domainSemiring (hfull : IsFullDioid S)
    (d : S → S) :
    (∃ B : Set S, IsTestDioidWithDomain B d) ↔ IsDomainSemiring d := by
  constructor
  · rintro ⟨B, htd⟩
    exact htd.toDomainSemiring.1
  · intro hd
    exact ⟨subidentities S, (fullTestDioid_domain_iff_domainSemiring hfull d).mpr hd⟩

/-- Alternative equational characterization on full dioids (`main.tex:481-483`): on a full dioid,
`d` is a domain semiring operation iff it satisfies `\eqref{eq:lla}` on `S₁` and locality. -/
theorem fullDioid_domainSemiring_iff_lla_and_locality (hfull : IsFullDioid S) (d : S → S) :
    IsDomainSemiring d ↔
      SatisfiesLLA (subidentities S) d ∧ ∀ x y : S, d (x * d y) ≤ d (x * y) := by
  rw [← fullTestDioid_domain_iff_domainSemiring hfull d]
  constructor
  · intro htd
    exact ⟨htd.toIsTestDioidWithPredomain.lla, htd.locality⟩
  · rintro ⟨hlla, hloc⟩
    exact ⟨(fullDioid_of_lla_isTestDioidWithPredomain hfull hlla).1, hloc⟩

end Coincidence

section BooleanMonoidsAndQuantalesExamples

/-- Every boolean monoid is a full (bounded) dioid, with complementation on `S₁` given by
`p' = 1 ⊓ pᶜ` (`main.tex:524-528`). -/
theorem BooleanMonoid.isFullDioid (S : Type u) [BooleanMonoid S] : IsFullDioid S := by
  rw [isFullDioid_iff_complemented]
  intro p hp
  refine ⟨1 ⊓ pᶜ, inf_le_left, ?_, ?_⟩
  · rw [add_eq_sup, sup_inf_left, sup_eq_right.mpr hp, sup_compl_eq_top, inf_top_eq]
  · have hle : (1 ⊓ pᶜ) * p ≤ 1 ⊓ pᶜ := by
      calc (1 ⊓ pᶜ) * p ≤ (1 ⊓ pᶜ) * 1 := mul_le_mul' le_rfl hp
        _ = 1 ⊓ pᶜ := mul_one _
    have hle2 : (1 ⊓ pᶜ) * p ≤ p := by
      calc (1 ⊓ pᶜ) * p ≤ 1 * p := mul_le_mul' inf_le_left le_rfl
        _ = p := one_mul p
    apply le_zero_iff'.mp
    rw [zero_eq_bot]
    calc (1 ⊓ pᶜ) * p ≤ (1 ⊓ pᶜ) ⊓ p := le_inf hle hle2
      _ ≤ pᶜ ⊓ p := inf_le_inf_right p inf_le_right
      _ = ⊥ := compl_inf_eq_bot

/-- In a boolean monoid, `testCompl` on `S₁` equals `p ↦ 1 ⊓ pᶜ` (`main.tex:527`). -/
theorem BooleanMonoid.testCompl_eq_one_inf_compl {S : Type u} [BooleanMonoid S] {p : S}
    (hp : p ∈ subidentities S) :
    testCompl (isFullDioid_iff_isTestAlgebra_subidentities.mp (BooleanMonoid.isFullDioid S)) p =
      1 ⊓ pᶜ := by
  have hS1 := isFullDioid_iff_isTestAlgebra_subidentities.mp (BooleanMonoid.isFullDioid S)
  have hp1 : p ≤ 1 := mem_subidentities.mp hp
  have hadd : p + (1 ⊓ pᶜ) = 1 := by
    rw [add_eq_sup, sup_inf_left, sup_eq_right.mpr hp1, sup_compl_eq_top, inf_top_eq]
  have hmul : p * (1 ⊓ pᶜ) = 0 := by
    apply le_zero_iff'.mp
    rw [zero_eq_bot]
    have h1 : p * (1 ⊓ pᶜ) ≤ p := by
      calc p * (1 ⊓ pᶜ) ≤ p * 1 := mul_le_mul' le_rfl inf_le_left
        _ = p := mul_one p
    have h2 : p * (1 ⊓ pᶜ) ≤ pᶜ := by
      calc p * (1 ⊓ pᶜ) ≤ 1 * (1 ⊓ pᶜ) := mul_le_mul' hp1 le_rfl
        _ = 1 ⊓ pᶜ := one_mul _
        _ ≤ pᶜ := inf_le_right
    calc p * (1 ⊓ pᶜ) ≤ p ⊓ pᶜ := le_inf h1 h2
      _ = ⊥ := inf_compl_eq_bot
  exact testCompl_eq_of_compl hS1 hp (mem_subidentities.mpr inf_le_left) hadd hmul

/-- Corollary 4.1 (`\label{P:main-thm-cor1}`, `main.tex:536-539`): a boolean monoid is a test
dioid with domain if and only if it is a domain semiring. -/
theorem booleanMonoid_domain_iff_domainSemiring {S : Type u} [BooleanMonoid S] (d : S → S) :
    IsTestDioidWithDomain (subidentities S) d ↔ IsDomainSemiring d :=
  fullTestDioid_domain_iff_domainSemiring (BooleanMonoid.isFullDioid S) d

/-- On a boolean monoid, domain can equivalently be axiomatized by the adjunction
`\eqref{eq:d-adj}` on `S₁` together with locality (`main.tex:529-532`). -/
theorem booleanMonoid_domainSemiring_iff_dAdj_and_locality {S : Type u} [BooleanMonoid S]
    (d : S → S) :
    IsDomainSemiring d ↔
      SatisfiesDAdj (subidentities S) d ∧ ∀ x y : S, d (x * d y) ≤ d (x * y) := by
  have hS1 := isFullDioid_iff_isTestAlgebra_subidentities.mp (BooleanMonoid.isFullDioid S)
  rw [fullDioid_domainSemiring_iff_lla_and_locality (BooleanMonoid.isFullDioid S) d]
  have hiff : SatisfiesLLA (subidentities S) d ↔ SatisfiesDAdj (subidentities S) d := by
    rw [satisfiesLLA_iff, satisfiesDAdj_iff]
    constructor
    · intro h x p hp
      rw [h x p hp, testAlgebra_le_mul_iff_le_mul_top hS1 x hp]
    · intro h x p hp
      rw [h x p hp, ← testAlgebra_le_mul_iff_le_mul_top hS1 x hp]
  rw [hiff]

/-- Every finite boolean monoid is a boolean quantale (`main.tex:551-552`). -/
@[expose, instance_reducible]
noncomputable def BooleanMonoid.toBooleanQuantaleOfFintype (Q : Type u) [BooleanMonoid Q]
    [Fintype Q] : BooleanQuantale Q :=
  let instCBA : CompleteBooleanAlgebra Q := Fintype.toCompleteBooleanAlgebra Q
  let instCL : CompleteLattice Q := instCBA.toCompleteLattice
  let instQ : @IsQuantale Q (inferInstance : Semigroup Q) instCL :=
    { mul_sSup_distrib := fun x s ↦ by
        let _ : CompleteLattice Q := instCL
        refine Set.Finite.induction_on s (Set.toFinite s) ?_ ?_
        · simp only [sSup_empty, Set.mem_empty_iff_false, not_false_eq_true, iSup_neg, iSup_bot]
          rw [← zero_eq_bot, mul_zero]
        · intro a t _ _ ih
          rw [sSup_insert, iSup_insert, ← add_eq_sup, mul_add, add_eq_sup, ih]
      sSup_mul_distrib := fun s y ↦ by
        let _ : CompleteLattice Q := instCL
        refine Set.Finite.induction_on s (Set.toFinite s) ?_ ?_
        · simp only [sSup_empty, Set.mem_empty_iff_false, not_false_eq_true, iSup_neg, iSup_bot]
          rw [← zero_eq_bot, zero_mul]
        · intro a t _ _ ih
          rw [sSup_insert, iSup_insert, ← add_eq_sup, add_mul, add_eq_sup, ih] }
  { __ := (inferInstance : BooleanMonoid Q)
    __ := instCBA
    __ := instQ }

/-- In every boolean quantale `Q`, the subidentities `Q₁` form a complete boolean algebra
(`main.tex:552-553`). -/
@[instance_reducible]
def BooleanQuantale.subidentitiesCompleteBooleanAlgebra (Q : Type u) [BooleanQuantale Q] :
    CompleteBooleanAlgebra (subidentities Q) where
  le p q := p.1 ≤ q.1
  lt p q := p.1 < q.1
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := Subtype.ext (le_antisymm h1 h2)
  sup p q := ⟨p.1 ⊔ q.1, mem_subidentities.mpr (sup_le (mem_subidentities.mp p.2)
    (mem_subidentities.mp q.2))⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf p q := ⟨p.1 ⊓ q.1, mem_subidentities.mpr (inf_le_left.trans (mem_subidentities.mp p.2))⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf _ _ _ := le_sup_inf
  top := ⟨1, one_mem_subidentities⟩
  le_top p := mem_subidentities.mp p.2
  bot := ⟨⊥, mem_subidentities.mpr bot_le⟩
  bot_le _ := bot_le
  sSup S := ⟨sSup (Subtype.val '' S), mem_subidentities.mpr
    (sSup_le fun _ ⟨p, _, hp⟩ ↦ hp ▸ mem_subidentities.mp p.2)⟩
  isLUB_sSup S := ⟨fun p hp ↦ le_sSup ⟨p, hp, rfl⟩,
    fun _ hq ↦ sSup_le fun _ ⟨p, hp, hEq⟩ ↦ hEq ▸ hq hp⟩
  sInf S := ⟨1 ⊓ sInf (Subtype.val '' S), mem_subidentities.mpr inf_le_left⟩
  isGLB_sInf S := ⟨fun p hp ↦ inf_le_right.trans (sInf_le ⟨p, hp, rfl⟩),
    fun q hq ↦ le_inf (mem_subidentities.mp q.2)
      (le_sInf fun _ ⟨p, hp, hEq⟩ ↦ hEq ▸ hq hp)⟩
  compl p := ⟨1 ⊓ p.1ᶜ, mem_subidentities.mpr inf_le_left⟩
  sdiff p q := ⟨p.1 \ q.1, mem_subidentities.mpr (sdiff_le.trans (mem_subidentities.mp p.2))⟩
  himp p q := ⟨1 ⊓ (p.1 ⇨ q.1), mem_subidentities.mpr inf_le_left⟩
  inf_compl_le_bot p := by
    change p.1 ⊓ (1 ⊓ p.1ᶜ) ≤ ⊥
    calc p.1 ⊓ (1 ⊓ p.1ᶜ) ≤ p.1 ⊓ p.1ᶜ := inf_le_inf_left p.1 inf_le_right
      _ = ⊥ := inf_compl_eq_bot
  top_le_sup_compl p := by
    change 1 ≤ p.1 ⊔ (1 ⊓ p.1ᶜ)
    rw [sup_inf_left]
    exact le_inf le_sup_right (le_top.trans_eq sup_compl_eq_top.symm)
  sdiff_eq p q := by
    apply Subtype.ext
    change p.1 \ q.1 = p.1 ⊓ (1 ⊓ q.1ᶜ)
    rw [sdiff_eq, ← inf_assoc, inf_eq_left.mpr (mem_subidentities.mp p.2)]
  himp_eq p q := by
    apply Subtype.ext
    change 1 ⊓ (p.1 ⇨ q.1) = q.1 ⊔ (1 ⊓ p.1ᶜ)
    rw [himp_eq, sup_inf_left, sup_eq_right.mpr (mem_subidentities.mp q.2)]

/-- Boolean quantale specialization of Theorem 3.5 (`main.tex:554-559`): a boolean quantale is a
test dioid with domain if and only if it is a domain semiring. -/
theorem booleanQuantale_domain_iff_domainSemiring {Q : Type u} [BooleanQuantale Q] (d : Q → Q) :
    IsTestDioidWithDomain (subidentities Q) d ↔ IsDomainSemiring d :=
  booleanMonoid_domain_iff_domainSemiring d

/-- Reviewer observation (`main.tex:563-568`): in any domain semiring with a meet operation
compatible with its order, the identity `d (x ⊓ 1) = x ⊓ 1` forces `S_d = S₁`. -/
theorem domSet_eq_subidentities_of_dom_inf_one {S : Type u} [IdemSemiring S] [Min S]
    (hinf : ∀ a b : S, a ⊓ b ≤ a ∧ a ⊓ b ≤ b ∧ ∀ c : S, c ≤ a → c ≤ b → c ≤ a ⊓ b)
    {d : S → S} (hd : IsDomainSemiring d) (h : ∀ x : S, d (x ⊓ 1) = x ⊓ 1) :
    domSet d = subidentities S := by
  apply Set.Subset.antisymm hd.domSet_subset_subidentities
  intro x hx
  have hx1 : x ≤ 1 := mem_subidentities.mp hx
  have hxinf : x ⊓ 1 = x := by
    have ⟨h1, _, h3⟩ := hinf x 1
    exact le_antisymm h1 (h3 x le_rfl hx1)
  rw [mem_domSet, ← hxinf]
  exact h x

/-- Reviewer observation (`main.tex:563-568`): in a domain quantale, `d (x ⊓ 1) = x ⊓ 1` forces
`Q_d = Q₁`. -/
theorem UnitalQuantale.domSet_eq_subidentities_of_inf_one {Q : Type u} [UnitalQuantale Q]
    {d : Q → Q} (hd : IsDomainQuantale d) (h : ∀ x : Q, d (x ⊓ 1) = x ⊓ 1) :
    domSet d = subidentities Q :=
  domSet_eq_subidentities_of_dom_inf_one
    (fun _ _ ↦ ⟨inf_le_left, inf_le_right, fun _ ↦ le_inf⟩) hd h

/-- Reviewer observation (`main.tex:567-568`): in an antidomain quantale, `d (x ⊓ 1) = x ⊓ 1`
(where `d = ad ∘ ad`) forces fullness. -/
theorem UnitalQuantale.isFullDioid_of_antidomain_dom_inf_one {Q : Type u} [UnitalQuantale Q]
    {ad : Q → Q} (had : IsAntidomainSemiring ad)
    (h : ∀ x : Q, ad (ad (x ⊓ 1)) = x ⊓ 1) : IsFullDioid Q := by
  have htd := had.toTestDioidWithDomain
  have hdom := htd.toDomainSemiring.1
  exact had.isFullDioid_of_domSet_eq_subidentities
    (UnitalQuantale.domSet_eq_subidentities_of_inf_one hdom h)

end BooleanMonoidsAndQuantalesExamples

end Papers.arxiv_2011_04704
