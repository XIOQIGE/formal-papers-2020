module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noureddine Snanou, "On p-groups of maximal
   class", arXiv:2006.15737 (v2, updated 2022-10-04), https://arxiv.org/abs/2006.15737. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.MaximalClassFundamental
public import Papers.arxiv_2006_15737.Preliminaries

import PaperLib.GroupTheory.PGroup.Extraspecial
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.MaximalClassBlackburn
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.PGroup.UniqueNormalIndex
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases

/-!
# Normal Subgroups and Centralizer Criteria for $p$-Groups of Maximal Class

This module formalizes the first half of Section 3 (*$p$-groups of maximal class*, lines 209–309)
of Noureddine Snanou, *On p-groups of maximal class* (`arXiv:2006.15737v2`), covering central-series
coincidence, normal-subgroup rigidity, normal-count and normal-index criteria, self-centralizing
subgroups of order $p^2$, single-element centralizer characterizations, and nonabelian subgroups
of order $p^3$ with small centralizer.

## Main declarations

* `isMaximalClassPGroup_iff_not_isMulCommutative_of_prime_cube`,
  `maximalClass_quotient_commutator_elementary_abelian`,
  `maximalClass_quotient_lowerCentralSeries`, `maximalClass_centralSeries_and_sections`:
  order-$p^3$ criterion, strict upper/lower central series coincidence, elementary abelian
  abelianization of order $p^2$, and maximal-class lower central quotients.
* `maximalClass_index_and_center`, `maximalClass_unique_normal_of_natCard`,
  `maximalClass_eq_lowerCentralSeries_of_normal_index`, `maximalClass_natCard_isCoatom`,
  `maximalClass_properties`: commutator index $p^2$, center order $p$, lower central factor
  indices, normal-subgroup uniqueness, and $p + 1$ maximal subgroups.
* `isMaximalClassPGroup_of_normal_natCard_unique`,
  `isMaximalClassPGroup_of_unique_normal_natCard`,
  `natCard_proper_nontrivial_normal_eq_iff_isMaximalClassPGroup`,
  `proper_nontrivial_normal_zmod_two_prod_counterexample`: converse normal-uniqueness criterion,
  characterization by $n + p - 1$ proper nontrivial normal subgroups ($n \ge 3$), and the $n = 2$
  Klein four-group boundary witness.
* `isMaximalClassPGroup_of_unique_normal_index_pow_prime_succ`,
  `isMaximalClassPGroup_of_unique_normal_index_ge_pow_prime_succ`,
  `quotient_isMaximalClassPGroup_of_normal_index_ge_cube`,
  `quotient_commutator_not_isMaximalClassPGroup_dihedralGroup_four`: normal-index $p^{p+1}$
  lifting and maximal-class quotients by normal subgroups of index $\ge p^3$ (with $D_8 / D_8'$
  boundary witness at index $p^2$).
* `isMaximalClassPGroup_of_normal_index_Icc_unique`,
  `isMaximalClassPGroup_of_unique_normal_index_Icc`: normal-subgroup uniqueness criterion across
  indices $p^2, \dots, p^{p+1}$ for nonabelian $p$-groups of order $p^m > p^p$.
* `isMaximalClassPGroup_of_centralizer_eq_self`,
  `isMaximalClassPGroup_iff_exists_natCard_centralizer_eq_prime_sq`,
  `isMaximalClassPGroup_iff_exists_natCard_centralizer_eq_prime_sq_of_not_isMulCommutative`,
  `centralizer_prime_sq_zmod_four_counterexample`: Suzuki's self-centralizing order-$p^2$ theorem,
  iff characterization by an element with centralizer of order $p^2$, and the
  $\mathbb{Z} / 4\mathbb{Z}$ order-$p^2$ boundary witness.
* `isMaximalClassPGroup_of_nonabelian_cube_centralizer_le`,
  `isMaximalClassPGroup_of_nonabelian_cube_centralizer_lt`: maximal-class criterion from a
  nonabelian subgroup $B$ of order $p^3$ with $C_G(B) < B$ (equivalently $C_G(B) \le B$).

## Source correspondence

* `main.tex` (`arXiv:2006.15737v2`, Section 3, lines 209–309):
  * Introductory properties (lines 211–221):
    `isMaximalClassPGroup_iff_not_isMulCommutative_of_prime_cube`,
    `maximalClass_quotient_commutator_elementary_abelian`,
    `maximalClass_quotient_lowerCentralSeries`, `maximalClass_centralSeries_and_sections`.
  * Proposition 3.1 (lines 223–252):
    `maximalClass_index_and_center`, `maximalClass_unique_normal_of_natCard`,
    `maximalClass_eq_lowerCentralSeries_of_normal_index`, `maximalClass_natCard_isCoatom`,
    `maximalClass_properties`.
  * Remark 3.1(1)–(2) (lines 254–261): `isMaximalClassPGroup_of_normal_natCard_unique`,
    `isMaximalClassPGroup_of_unique_normal_natCard`,
    `natCard_proper_nontrivial_normal_eq_iff_isMaximalClassPGroup`,
    `proper_nontrivial_normal_zmod_two_prod_counterexample`.
  * Index-$\ge p^{p+1}$ and quotient paragraph (Berkovich, Vol. 1, Theorem 12.9, lines 263–269):
    `isMaximalClassPGroup_of_unique_normal_index_pow_prime_succ`,
    `isMaximalClassPGroup_of_unique_normal_index_ge_pow_prime_succ`,
    `quotient_isMaximalClassPGroup_of_normal_index_ge_cube`,
    `quotient_commutator_not_isMaximalClassPGroup_dihedralGroup_four`.
  * Proposition 3.2 (lines 271–280): `isMaximalClassPGroup_of_normal_index_Icc_unique`,
    `isMaximalClassPGroup_of_unique_normal_index_Icc`.
  * Proposition 3.3 (M. Suzuki, lines 282–292) and Corollary 3.1 (lines 294–296):
    `isMaximalClassPGroup_of_centralizer_eq_self`,
    `isMaximalClassPGroup_iff_exists_natCard_centralizer_eq_prime_sq`,
    `isMaximalClassPGroup_iff_exists_natCard_centralizer_eq_prime_sq_of_not_isMulCommutative`,
    `centralizer_prime_sq_zmod_four_counterexample`.
  * Proposition 3.4 (lines 298–308):
    `isMaximalClassPGroup_of_nonabelian_cube_centralizer_lt`,
    `isMaximalClassPGroup_of_nonabelian_cube_centralizer_le`.

## Implementation notes

* `main.tex` line 212 (`arXiv:2006.15737v2`): "any group of order $p^2$ ... have maximal class"
  follows the definition $\mathrm{cl}(G) = m - 1 > 1$ ($m \ge 3$); canonical
  `IsMaximalClassPGroup` enforces $3 \le m$.
* `main.tex` line 259 (`arXiv:2006.15737v2`): "$n + p - 1$ nontrivial normal subgroups" means
  proper nontrivial normal subgroups ($N \ne \bot$, $N \ne \top$) for $n \ge 3$
  (`proper_nontrivial_normal_zmod_two_prod_counterexample` witnesses failure at $n = 2$).
* `main.tex` lines 263–269 (`arXiv:2006.15737v2`): "index $\ge p^{p+1}$" corresponds to $= p^{p+1}$
  in Berkovich Theorem 12.9 (literal $\ge p^{p+1}$ forces $T = \bot$; both forms are formalized),
  and $G / N$ has maximal class when $[G : N] \ge p^3$ rather than $\ge p^2$
  (`quotient_commutator_not_isMaximalClassPGroup_dihedralGroup_four`).
* `main.tex` lines 294–296 (`arXiv:2006.15737v2`): the centralizer order-$p^2$ characterization
  requires $|G| \ge p^3$ (or $G$ nonabelian), witnessed at $|G| = p^2$ by
  `centralizer_prime_sq_zmod_four_counterexample`. See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2006_15737

open Subgroup
open scoped commutatorElement

section IntroductoryAndBasicProperties

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- A group $G$ of order $p^3$ has maximal nilpotency class if and only if $G$ is nonabelian. -/
theorem isMaximalClassPGroup_iff_not_isMulCommutative_of_prime_cube
    (hcard : Nat.card G = p ^ 3) :
    IsMaximalClassPGroup p G ↔ ¬ IsMulCommutative G :=
  isMaximalClassPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube hcard

/-- In a maximal-class $p$-group $G$, the abelianization $G / [G, G]$ is noncyclic, commutative,
of exponent dividing $p$, and of order $p^2$. -/
theorem maximalClass_quotient_commutator_elementary_abelian (hG : IsMaximalClassPGroup p G) :
    ¬ IsCyclic (G ⧸ commutator G) ∧ IsMulCommutative (G ⧸ commutator G) ∧
      (∀ q : G ⧸ commutator G, q ^ p = 1) ∧ Nat.card (G ⧸ commutator G) = p ^ 2 := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  obtain ⟨hcomm, hpow⟩ :=
    (hG.isPGroup.frattini_le_iff (N := commutator G)).mp hG.frattini_eq_commutator.le
  have hqcard : Nat.card (G ⧸ commutator G) = p ^ 2 := hG.natCard_quotient_commutator
  refine ⟨fun hcyc ↦ ?_, hcomm, hpow, hqcard⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G ⧸ commutator G)
  have hcard_le : Nat.card (G ⧸ commutator G) ≤ p := by
    rw [← Subgroup.card_top (G := G ⧸ commutator G), ← (Subgroup.eq_top_iff' _).mpr hg,
      Nat.card_zpowers]
    exact Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one (hpow g))
  rw [hqcard] at hcard_le
  have hlt : p < p ^ 2 := by
    calc p = p ^ 1 := (pow_one p).symm
      _ < p ^ 2 := Nat.pow_lt_pow_right hp.one_lt (by decide)
  omega

/-- In a maximal-class $p$-group $G$ of order $p^m$, for every $i$ with $4 \le i \le m$, the
quotient $G / \gamma_{i-1}(G)$ ($G / K_i(G)$ in $1$-indexed notation) is of maximal class. -/
theorem maximalClass_quotient_lowerCentralSeries (hG : IsMaximalClassPGroup p G) {m i : ℕ}
    (hcard : Nat.card G = p ^ m) (hi4 : 4 ≤ i) (him : i ≤ m) :
    IsMaximalClassPGroup p (G ⧸ (⊤ : Subgroup G).lowerCentralSeries (i - 1)) :=
  hG.quotient_lowerCentralSeries hcard (by omega) (by omega)

/-- Central series chains, coincidence, abelianization structure, and lower central quotients of a
maximal-class $p$-group $G$ of order $p^m$. -/
theorem maximalClass_centralSeries_and_sections (hG : IsMaximalClassPGroup p G) {m : ℕ}
    (hcard : Nat.card G = p ^ m) :
    (∀ k < m - 1, (⊤ : Subgroup G).lowerCentralSeries (k + 1) <
      (⊤ : Subgroup G).lowerCentralSeries k) ∧
    (⊤ : Subgroup G).lowerCentralSeries (m - 1) = ⊥ ∧
    (∀ k < m - 1, upperCentralSeries G k < upperCentralSeries G (k + 1)) ∧
    upperCentralSeries G (m - 1) = ⊤ ∧
    (∀ j ≤ m - 2, upperCentralSeries G j =
      (⊤ : Subgroup G).lowerCentralSeries (m - 1 - j)) ∧
    (¬ IsCyclic (G ⧸ commutator G) ∧ IsMulCommutative (G ⧸ commutator G) ∧
      (∀ q : G ⧸ commutator G, q ^ p = 1) ∧ Nat.card (G ⧸ commutator G) = p ^ 2) ∧
    (∀ i, 4 ≤ i → i ≤ m →
      IsMaximalClassPGroup p (G ⧸ (⊤ : Subgroup G).lowerCentralSeries (i - 1))) := by
  have : Group.IsNilpotent G := hG.isNilpotent
  have hcl : Group.nilpotencyClass G = m - 1 := hG.nilpotencyClass_eq_of_natCard_eq_pow hcard
  obtain ⟨hlcs_lt, hlcs_bot⟩ := (nilpotencyClass_eq_iff_lowerCentralSeries (m - 1)).mp hcl
  obtain ⟨hucs_lt, hucs_top⟩ := (nilpotencyClass_eq_iff_upperCentralSeries (m - 1)).mp hcl
  exact ⟨hlcs_lt, hlcs_bot, hucs_lt, hucs_top,
    fun _ hj ↦ hG.upperCentralSeries_eq_lowerCentralSeries hcard hj,
    maximalClass_quotient_commutator_elementary_abelian hG,
    fun _ hi4 him ↦ maximalClass_quotient_lowerCentralSeries hG hcard hi4 him⟩

/-- In a maximal-class $p$-group $G$ of order $p^m$, $[G : G'] = p^2$, $|Z(G)| = p$, and every
lower central factor $\gamma_{i-1}(G) / \gamma_i(G)$ ($2 \le i \le m - 1$) has order $p$. -/
theorem maximalClass_index_and_center (hG : IsMaximalClassPGroup p G) {m : ℕ}
    (hcard : Nat.card G = p ^ m) :
    (commutator G).index = p ^ 2 ∧ Nat.card ↥(Subgroup.center G) = p ∧
      (∀ i, 2 ≤ i → i ≤ m - 1 →
        ((⊤ : Subgroup G).lowerCentralSeries i).relIndex
          ((⊤ : Subgroup G).lowerCentralSeries (i - 1)) = p) ∧
      (∀ i, 2 ≤ i → i ≤ m - 1 →
        Nat.card (↥((⊤ : Subgroup G).lowerCentralSeries (i - 1)) ⧸
          ((⊤ : Subgroup G).lowerCentralSeries i).subgroupOf
            ((⊤ : Subgroup G).lowerCentralSeries (i - 1))) = p) := by
  refine ⟨hG.index_commutator, hG.natCard_center, fun i hi2 him ↦ ?_, fun i hi2 him ↦ ?_⟩
  · have hq := hG.natCard_lowerCentralSeries_factor hcard (k := i - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hq
    exact (((⊤ : Subgroup G).lowerCentralSeries i).subgroupOf _).index_eq_card.trans hq
  · have hq := hG.natCard_lowerCentralSeries_factor hcard (k := i - 1) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at hq

/-- In a maximal-class $p$-group $G$ of order $p^m$, for every $i$ with $1 \le i < m - 1$ there
exists a unique normal subgroup of $G$ of order $p^i$, namely $\gamma_{m - 1 - i}(G)$. -/
theorem maximalClass_unique_normal_of_natCard (hG : IsMaximalClassPGroup p G) {m i : ℕ}
    (hcard : Nat.card G = p ^ m) (hi1 : 1 ≤ i) (him : i < m - 1) :
    ∃! N : Subgroup G, N.Normal ∧ Nat.card ↥N = p ^ i := by
  refine ⟨(⊤ : Subgroup G).lowerCentralSeries (m - 1 - i), ⟨inferInstance, ?_⟩, ?_⟩
  · rw [hG.natCard_lowerCentralSeries hcard (by omega) (by omega)]; congr 1; omega
  · rintro N ⟨hN_norm, hN_card⟩
    exact hG.eq_lowerCentralSeries_of_normal_natCard_eq_pow hcard him hN_card

/-- In a maximal-class $p$-group $G$, every normal subgroup $N \trianglelefteq G$ of index
$p^i \ge p^2$ coincides with $\gamma_{i-1}(G)$ ($K_i(G)$ in $1$-indexed notation). -/
theorem maximalClass_eq_lowerCentralSeries_of_normal_index (hG : IsMaximalClassPGroup p G)
    {N : Subgroup G} (hN : N.Normal) {i : ℕ} (hi : 2 ≤ i) (hidx : N.index = p ^ i) :
    N = (⊤ : Subgroup G).lowerCentralSeries (i - 1) := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  obtain ⟨m, -, hcard, -⟩ := isMaximalClassPGroup_iff.mp hG
  have him : i ≤ m := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    (by rw [← hidx, ← hcard]; exact Subgroup.index_dvd_card N)
  exact hG.eq_lowerCentralSeries_of_normal_index_eq_pow hcard hi him hidx

/-- Every maximal-class $p$-group $G$ has exactly $p + 1$ maximal subgroups. -/
theorem maximalClass_natCard_isCoatom (hG : IsMaximalClassPGroup p G) :
    Nat.card {M : Subgroup G | IsCoatom M} = p + 1 := by
  have : Finite G := hG.finite
  rw [hG.isPGroup.natCard_isCoatom_eq_geom_sum, hG.rank_eq_two]
  simp [Finset.sum_range_succ, add_comm]

/-- Combined package of normal-subgroup, central-factor, and maximal-subgroup properties for a
maximal-class $p$-group $G$ of order $p^m$. -/
theorem maximalClass_properties (hG : IsMaximalClassPGroup p G) {m : ℕ}
    (hcard : Nat.card G = p ^ m) :
    (commutator G).index = p ^ 2 ∧ Nat.card ↥(Subgroup.center G) = p ∧
      (∀ i, 2 ≤ i → i ≤ m - 1 →
        ((⊤ : Subgroup G).lowerCentralSeries i).relIndex
          ((⊤ : Subgroup G).lowerCentralSeries (i - 1)) = p) ∧
      (∀ i, 1 ≤ i → i < m - 1 → ∃! N : Subgroup G, N.Normal ∧ Nat.card ↥N = p ^ i) ∧
      (∀ (N : Subgroup G) (i : ℕ), N.Normal → 2 ≤ i → N.index = p ^ i →
        N = (⊤ : Subgroup G).lowerCentralSeries (i - 1)) ∧
      Nat.card {M : Subgroup G | IsCoatom M} = p + 1 :=
  ⟨hG.index_commutator, hG.natCard_center, (maximalClass_index_and_center hG hcard).2.2.1,
    fun _ hi1 him ↦ maximalClass_unique_normal_of_natCard hG hcard hi1 him,
    fun _ _ hN hi hidx ↦ maximalClass_eq_lowerCentralSeries_of_normal_index hG hN hi hidx,
    maximalClass_natCard_isCoatom hG⟩

end IntroductoryAndBasicProperties

section NormalUniquenessAndCount

private lemma cyclic_subgroup_eq_of_natCard_eq {A : Type*} [Group A] [Finite A] [IsCyclic A]
    {N₁ N₂ : Subgroup A} (hpos : 0 < Nat.card ↥N₁) (hc : Nat.card ↥N₁ = Nat.card ↥N₂) :
    N₁ = N₂ := by
  let _ := IsCyclic.commGroup (α := A)
  let k := Nat.card ↥N₁
  let M : Subgroup A :=
    { carrier := {x : A | x ^ k = 1}
      one_mem' := one_pow k
      mul_mem' := fun {a b} ha hb ↦ by change (a * b) ^ k = 1; rw [mul_pow, ha, hb, mul_one]
      inv_mem' := fun {a} ha ↦ by change a⁻¹ ^ k = 1; rw [inv_pow, ha, inv_one] }
  have hle : ∀ N : Subgroup A, Nat.card ↥N = k → N ≤ M := fun N hN x hx ↦ by
    change x ^ k = 1; rw [← hN]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : ↥N)))
  have hM_cyc : IsCyclic ↥M := Subgroup.isCyclic M
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := ↥M)
  have hu_pow : u ^ k = 1 := Subtype.ext u.2
  have hM_le : Nat.card ↥M ≤ k := by
    rw [← Subgroup.card_top (G := ↥M), ← (Subgroup.eq_top_iff' _).mpr hu, Nat.card_zpowers]
    exact Nat.le_of_dvd hpos (orderOf_dvd_of_pow_eq_one hu_pow)
  exact (Subgroup.eq_of_le_of_card_ge (hle N₁ rfl) hM_le).trans
    (Subgroup.eq_of_le_of_card_ge (hle N₂ hc.symm) (hc ▸ hM_le)).symm

private lemma exists_two_subgroups_card_prime_of_not_isCyclic {p : ℕ} [Fact p.Prime]
    {A : Type*} [Group A] [Finite A] (hP : IsPGroup p A) [IsMulCommutative A]
    (hnc : ¬ IsCyclic A) :
    ∃ H₁ H₂ : Subgroup A, H₁ ≠ H₂ ∧ Nat.card ↥H₁ = p ∧ Nat.card ↥H₂ = p := by
  have hp : p.Prime := Fact.out
  have : Finite (Subgroup A) := Finite.of_injective _ SetLike.coe_injective
  obtain ⟨C, -, hmax⟩ := Finite.exists_le_maximal
    (p := fun C : Subgroup A ↦ ∃ x : A, C = Subgroup.zpowers x)
    ⟨1, Subgroup.zpowers_one_eq_bot.symm⟩
  obtain ⟨a, rfl⟩ := hmax.prop
  have hC_ne_top : Subgroup.zpowers a ≠ ⊤ := fun htop ↦
    hnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a, htop⟩)
  have hntA : Nontrivial A := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub; exact hnc inferInstance
  have hC_ne_bot : Subgroup.zpowers a ≠ ⊥ := fun hbot ↦ by
    obtain ⟨z, hz1⟩ := exists_ne (1 : A)
    have hle := hmax.2 ⟨z, rfl⟩ (by rw [hbot]; exact bot_le)
    exact hz1 (Subgroup.mem_bot.mp (hbot ▸ hle (Subgroup.mem_zpowers z)))
  have hC_norm : (Subgroup.zpowers a).Normal :=
    ⟨fun x hx g ↦ by rw [mul_comm' g x, mul_inv_cancel_right]; exact hx⟩
  have hQ_nt : Nontrivial (A ⧸ Subgroup.zpowers a) := Finite.one_lt_card_iff_nontrivial.mp <| by
    rw [← Subgroup.index_eq_card]
    exact lt_of_le_of_ne (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (Ne.symm (mt Subgroup.index_eq_one.mp hC_ne_top))
  obtain ⟨q, hq_ord⟩ := exists_prime_orderOf_dvd_card' (G := A ⧸ Subgroup.zpowers a) p
    ((hP.to_quotient _).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
  have hb_not_C : b ∉ Subgroup.zpowers a := fun hbC ↦ hp.ne_one
    (by rw [(QuotientGroup.eq_one_iff b).mpr hbC, orderOf_one] at hq_ord; exact hq_ord.symm)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    ((QuotientGroup.eq_one_iff (N := Subgroup.zpowers a) (b ^ p)).mp
      (by rw [QuotientGroup.mk_pow, ← hq_ord, pow_orderOf_eq_one]))
  have hdvd_k : (p : ℤ) ∣ k := by
    by_contra hndvd
    obtain ⟨t, ht⟩ := hP a
    obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one ht)
    have hcop : k.natAbs.Coprime (orderOf a : ℤ).natAbs := by
      rw [Int.natAbs_natCast, hr]
      exact ((hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr hndvd)).pow_left r).symm
    obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_nat_coprime.mpr hcop
    have ha_eq : a = b ^ ((p : ℤ) * u) := by
      calc a = a ^ (u * k + v * (orderOf a : ℤ)) := by rw [huv, zpow_one]
        _ = (a ^ k) ^ u * (a ^ (orderOf a : ℤ)) ^ v := by
            rw [zpow_add, mul_comm u k, zpow_mul, mul_comm v, zpow_mul]
        _ = b ^ ((p : ℤ) * u) := by
            rw [hk, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one, ← zpow_natCast,
              ← zpow_mul]
    exact hb_not_C (hmax.2 ⟨b, rfl⟩
      (Subgroup.zpowers_le.mpr ⟨p * u, ha_eq.symm⟩) (Subgroup.mem_zpowers b))
  obtain ⟨s, rfl⟩ := hdvd_k
  let c : A := b * (a ^ s)⁻¹
  have hc_not_C : c ∉ Subgroup.zpowers a := fun hcC ↦ hb_not_C <| by
    simpa [c] using mul_mem hcC (Subgroup.zpow_mem_zpowers a s)
  have hc_pow : c ^ p = 1 := by
    have hcb : Commute b (a ^ s)⁻¹ := mul_comm' b _
    rw [hcb.mul_pow, inv_pow, ← zpow_natCast (a ^ s) p, ← zpow_mul, mul_comm s (p : ℤ), hk,
      mul_inv_cancel]
  have hc_ord : orderOf c = p := orderOf_eq_prime hc_pow (fun h1 ↦ hc_not_C (h1 ▸ one_mem _))
  have : Nontrivial ↥(Subgroup.zpowers a) := (Subgroup.nontrivial_iff_ne_bot _).mpr hC_ne_bot
  obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card' (G := ↥(Subgroup.zpowers a)) p
    ((hP.to_subgroup _).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  exact ⟨Subgroup.zpowers (u : A), Subgroup.zpowers c, fun heq ↦ hc_not_C
      ((Subgroup.zpowers_le.mpr u.2) (heq ▸ Subgroup.mem_zpowers c)),
    by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hu_ord], by rw [Nat.card_zpowers, hc_ord]⟩

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- If $G$ is a noncyclic group of order $p^m$ ($m \ge 3$) having at most one normal subgroup of
order $p^i$ for each $1 \le i < m - 1$, then $G$ is of maximal class. -/
theorem isMaximalClassPGroup_of_normal_natCard_unique {m : ℕ} (hm : 3 ≤ m)
    (hcard : Nat.card G = p ^ m) (hnc : ¬ IsCyclic G)
    (huniq : ∀ i, 1 ≤ i → i < m - 1 → ∀ N₁ N₂ : Subgroup G,
      N₁.Normal → N₂.Normal → Nat.card ↥N₁ = p ^ i → Nat.card ↥N₂ = p ^ i → N₁ = N₂) :
    IsMaximalClassPGroup p G := by
  have hp : p.Prime := Fact.out
  induction m using Nat.strong_induction_on generalizing G with
  | ind m ih =>
    have hP : IsPGroup p G := IsPGroup.of_card hcard
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero m hp.ne_zero)
    have : Group.IsNilpotent G := hP.isNilpotent
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
      (by rw [hcard]; exact Nat.one_lt_pow (by omega) hp.one_lt)
    have hnonab : ¬ IsMulCommutative G := fun _ ↦ by
      obtain ⟨H₁, H₂, hne, h1, h2⟩ := exists_two_subgroups_card_prime_of_not_isCyclic hP hnc
      exact hne (huniq 1 le_rfl (by omega) H₁ H₂
        ⟨fun x hx g ↦ by rw [mul_comm' g x, mul_inv_cancel_right]; exact hx⟩
        ⟨fun x hx g ↦ by rw [mul_comm' g x, mul_inv_cancel_right]; exact hx⟩
        (by simpa using h1) (by simpa using h2))
    rcases eq_or_lt_of_le hm with rfl | hm4
    · exact
        (isMaximalClassPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube hcard).mpr hnonab
    · obtain ⟨Z₀, hZ₀_inf, hZ₀_norm, hZ₀_card⟩ :=
        hP.exists_le_inf_center_card_eq_prime (N := ⊤) top_ne_bot
      have hZ₀_cent : Z₀ ≤ Subgroup.center G := hZ₀_inf.trans inf_le_right
      have hZ₀_le : ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → Z₀ ≤ M := fun M _ hM_ne ↦ by
        obtain ⟨Z₁, hZ₁_inf, hZ₁_norm, hZ₁_card⟩ := hP.exists_le_inf_center_card_eq_prime hM_ne
        exact (huniq 1 le_rfl (by omega) Z₀ Z₁ hZ₀_norm hZ₁_norm
          (by simpa using hZ₀_card) (by simpa using hZ₁_card)) ▸ hZ₁_inf.trans inf_le_left
      let q := QuotientGroup.mk' Z₀
      have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective Z₀
      have hQ_card : Nat.card (G ⧸ Z₀) = p ^ (m - 1) := Nat.eq_of_mul_eq_mul_right hp.pos <| by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z₀
        rwa [hcard, hZ₀_card,
          show p ^ m = p ^ (m - 1) * p by rw [← pow_succ, Nat.sub_add_cancel (by omega)], eq_comm]
          at hmul
      have hQ_nc : ¬ IsCyclic (G ⧸ Z₀) := fun _ ↦
        hnonab (q.isMulCommutative_of_isCyclic_of_ker_le_center
          ((QuotientGroup.ker_mk' Z₀).trans_le hZ₀_cent))
      have hQ_uniq : ∀ j, 1 ≤ j → j < m - 1 - 1 → ∀ M₁ M₂ : Subgroup (G ⧸ Z₀),
          M₁.Normal → M₂.Normal → Nat.card ↥M₁ = p ^ j → Nat.card ↥M₂ = p ^ j → M₁ = M₂ := by
        intro j hj1 hjm M₁ M₂ hM1 hM2 hc1 hc2
        have hcc : ∀ M : Subgroup (G ⧸ Z₀), Nat.card ↥M = p ^ j →
            Nat.card ↥(M.comap q) = p ^ (j + 1) := fun M hcM ↦ by
          have hrel := Subgroup.relIndex_ker q (K := M.comap q)
          rw [QuotientGroup.ker_mk',
            Subgroup.map_comap_eq_self_of_surjective hq_surj, hcM] at hrel
          have hmul := Subgroup.relIndex_mul_card (H := Z₀) (K := M.comap q)
          rw [inf_of_le_left (QuotientGroup.le_comap_mk' Z₀ M), hrel, hZ₀_card,
            ← pow_succ] at hmul
          exact hmul.symm
        have heq_c := huniq (j + 1) (by omega) (by omega) (M₁.comap q) (M₂.comap q)
          inferInstance inferInstance (hcc M₁ hc1) (hcc M₂ hc2)
        rw [← Subgroup.map_comap_eq_self_of_surjective hq_surj M₁,
          ← Subgroup.map_comap_eq_self_of_surjective hq_surj M₂, heq_c]
      have hQ_max := ih (m - 1) (by omega) (by omega) hQ_card hQ_nc hQ_uniq
      rcases eq_or_lt_of_le (show 4 ≤ m by omega) with rfl | hm5
      · have hcomm_ne : commutator G ≠ ⊥ := fun hbot ↦ hnonab ⟨⟨fun a b ↦
          commutatorElement_eq_one_iff_mul_comm.mp <| Subgroup.mem_bot.mp
            (hbot ▸ _root_.commutator_def G ▸
              Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))⟩⟩
        have hmap_comm : (commutator G).map q = commutator (G ⧸ Z₀) := by
          rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
            Subgroup.map_top_of_surjective q hq_surj]
        have hcomap_comm : (commutator (G ⧸ Z₀)).comap q = commutator G := by
          rw [← hmap_comm, QuotientGroup.comap_map_mk',
            sup_eq_right.mpr (hZ₀_le _ inferInstance hcomm_ne)]
        refine IsPGroup.isMaximalClassPGroup_of_card_pow_four_index_commutator hcard ?_
        rw [← hcomap_comm, Subgroup.index_comap_of_surjective _ hq_surj]
        exact hQ_max.index_commutator
      · exact hP.isMaximalClassPGroup_of_quotient_prime_max_five hm5 hcard hZ₀_card hZ₀_le
          hQ_card hQ_max fun N₁ N₂ h1 h2 hc1 hc2 ↦
            huniq 1 le_rfl (by omega) N₁ N₂ h1 h2 (by simpa using hc1) (by simpa using hc2)

/-- If $G$ is a noncyclic group of order $p^m$ ($m \ge 3$) containing a unique normal subgroup of
order $p^i$ for each $1 \le i < m - 1$, then $G$ is of maximal class. -/
theorem isMaximalClassPGroup_of_unique_normal_natCard {m : ℕ} (hm : 3 ≤ m)
    (hcard : Nat.card G = p ^ m) (hnc : ¬ IsCyclic G)
    (huniq : ∀ i, 1 ≤ i → i < m - 1 → ∃! N : Subgroup G, N.Normal ∧ Nat.card ↥N = p ^ i) :
    IsMaximalClassPGroup p G :=
  isMaximalClassPGroup_of_normal_natCard_unique hm hcard hnc
    fun i hi1 him N₁ N₂ h1 h2 hc1 hc2 ↦ by
      obtain ⟨N, _, hN_uniq⟩ := huniq i hi1 him
      exact (hN_uniq N₁ ⟨h1, hc1⟩).trans (hN_uniq N₂ ⟨h2, hc2⟩).symm

/-- For $n \ge 3$, a group $G$ of order $p^n$ has exactly $n + p - 1$ proper nontrivial normal
subgroups ($N \trianglelefteq G$ with $N \ne \bot$ and $N \ne \top$) if and only if $G$ is of
maximal class. -/
theorem natCard_proper_nontrivial_normal_eq_iff_isMaximalClassPGroup {n : ℕ} (hn : 3 ≤ n)
    (hcard : Nat.card G = p ^ n) :
    Nat.card {N : Subgroup G | N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤} = n + p - 1 ↔
      IsMaximalClassPGroup p G := by
  classical
  have hp : p.Prime := Fact.out
  have hP : IsPGroup p G := IsPGroup.of_card hcard
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero n hp.ne_zero)
  have : Group.IsNilpotent G := hP.isNilpotent
  let _ := Fintype.ofFinite (Subgroup G)
  let S : Finset (Subgroup G) := Finset.univ.filter fun N : Subgroup G ↦ N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤
  let fib (i : ℕ) : Finset (Subgroup G) :=
    Finset.univ.filter fun N : Subgroup G ↦ N.Normal ∧ Nat.card ↥N = p ^ i
  have hS_card : Nat.card {N : Subgroup G | N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype S]; intro N; simp [S]
  have hdisj : (Finset.Icc 1 (n - 1) : Set ℕ).PairwiseDisjoint fib := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun N hNi hNj ↦ hij <|
      Nat.pow_right_injective hp.two_le ((Finset.mem_filter.mp hNi).2.2.symm.trans
        (Finset.mem_filter.mp hNj).2.2)
  have hS_eq : S = (Finset.Icc 1 (n - 1)).biUnion fib := by
    ext N
    simp only [S, fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc]
    refine ⟨fun ⟨hN, hb, ht⟩ ↦ ?_,
      fun ⟨i, ⟨hi1, hin1⟩, hN, hi⟩ ↦ ⟨hN, fun hbot ↦ ?_, fun htop ↦ ?_⟩⟩
    · obtain ⟨i, hi⟩ := (hP.to_subgroup N).exists_card_eq
      have hle : i ≤ n := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
        (by rw [← hi, ← hcard]; exact Subgroup.card_subgroup_dvd_card N)
      have h0 : i ≠ 0 := fun h0 ↦ hb (Subgroup.eq_bot_of_card_eq N (by rw [hi, h0, pow_zero]))
      have hn' : i ≠ n := fun hnn ↦ ht (Subgroup.eq_top_of_card_eq N (by rw [hi, hnn, hcard]))
      exact ⟨i, ⟨by omega, by omega⟩, hN, hi⟩
    · rw [hbot, Subgroup.card_bot] at hi; exact (Nat.one_lt_pow (by omega) hp.one_lt).ne hi
    · rw [htop, Subgroup.card_top, hcard] at hi
      have := Nat.pow_right_injective hp.two_le hi; omega
  have hfib_pos : ∀ i, 1 ≤ i → i ≤ n - 1 → 1 ≤ (fib i).card := fun i _ hin1 ↦ by
    obtain ⟨K, hKN, -, -, hKc⟩ := hP.exists_normal_between_card_eq_pow (M := ⊥) (N := ⊤) bot_le
      (a := 0) (b := n) (by simp) (by rw [Subgroup.card_top, hcard]) (Nat.zero_le i) (by omega)
    exact Finset.card_pos.mpr ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ K, hKN, hKc⟩⟩
  have hfib_top : fib (n - 1) = Finset.univ.filter fun M : Subgroup G ↦ IsCoatom M := by
    ext M; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hMc⟩ ↦ Subgroup.isCoatom_of_index_prime ?_, fun hM ↦ ?_⟩
    · have hmul := M.card_mul_index
      rw [hMc, hcard, show p ^ n = p ^ (n - 1) * p by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at hmul
      rwa [Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hmul]
    · obtain ⟨hMN, hMidx⟩ := hP.normal_and_index_eq_prime_of_isCoatom hM
      have hmul := M.card_mul_index
      rw [hMidx, hcard, show p ^ n = p ^ (n - 1) * p by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at hmul
      exact ⟨hMN, Nat.eq_of_mul_eq_mul_right hp.pos hmul⟩
  have hfib_top_card : (fib (n - 1)).card = ∑ j ∈ Finset.range (Group.rank G), p ^ j := by
    have hc := hP.natCard_isCoatom_eq_geom_sum
    let T_co := Finset.univ.filter fun M : Subgroup G ↦ IsCoatom M
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype T_co (by simp [T_co])] at hc
    rw [hfib_top, hc]
  have hIcc_split : Finset.Icc 1 (n - 1) = insert (n - 1) (Finset.Icc 1 (n - 2)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hIcc_card : (Finset.Icc 1 (n - 2)).card = n - 2 := by rw [Nat.card_Icc]; omega
  rw [hS_card, hS_eq, Finset.card_biUnion hdisj, hIcc_split,
    Finset.sum_insert (by simp; omega), add_comm]
  constructor
  · intro hsum_eq
    have hlow_ge : n - 2 ≤ ∑ i ∈ Finset.Icc 1 (n - 2), (fib i).card := by
      calc n - 2 = ∑ _i ∈ Finset.Icc 1 (n - 2), 1 := by simp [hIcc_card]
        _ ≤ ∑ i ∈ Finset.Icc 1 (n - 2), (fib i).card := Finset.sum_le_sum fun i hi ↦ by
            have ⟨h1, h2⟩ := Finset.mem_Icc.mp hi; exact hfib_pos i h1 (by omega)
    have hnc : ¬ IsCyclic G := fun hcyc ↦ by
      have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
        (by rw [hcard]; exact Nat.one_lt_pow (by omega) hp.one_lt)
      have htop1 : (fib (n - 1)).card = 1 := by
        rw [hfib_top_card, Group.isCyclic_iff_rank_eq_one.mp hcyc]; simp
      have hlow_le : ∑ i ∈ Finset.Icc 1 (n - 2), (fib i).card ≤ n - 2 := by
        calc ∑ i ∈ Finset.Icc 1 (n - 2), (fib i).card
            ≤ ∑ _i ∈ Finset.Icc 1 (n - 2), 1 := Finset.sum_le_sum fun i _ ↦
                Finset.card_le_one_iff.mpr fun {N₁ N₂} hN1 hN2 ↦
                  cyclic_subgroup_eq_of_natCard_eq Nat.card_pos
                    ((Finset.mem_filter.mp hN1).2.2.trans (Finset.mem_filter.mp hN2).2.2.symm)
          _ = n - 2 := by simp [hIcc_card]
      have := hp.two_le; omega
    have hr_ge2 : 2 ≤ Group.rank G := by
      have := mt Group.isCyclic_iff_rank_le_one.mpr hnc; omega
    have htop_ge : p + 1 ≤ (fib (n - 1)).card := by
      rw [hfib_top_card]
      calc p + 1 = ∑ j ∈ Finset.range 2, p ^ j := by simp [Finset.sum_range_succ, add_comm]
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono hr_ge2)
    have hlow_eq : ∑ i ∈ Finset.Icc 1 (n - 2), (fib i).card = n - 2 := by omega
    have hall_le1 : ∀ i ∈ Finset.Icc 1 (n - 2), (fib i).card ≤ 1 := fun i₀ hi₀ ↦ by
      by_contra hgt
      have hcard_er : ((Finset.Icc 1 (n - 2)).erase i₀).card + 1 = n - 2 :=
        (Finset.card_erase_add_one hi₀).trans hIcc_card
      have hle_er : ((Finset.Icc 1 (n - 2)).erase i₀).card ≤
          ∑ i ∈ (Finset.Icc 1 (n - 2)).erase i₀, (fib i).card := by
        calc ((Finset.Icc 1 (n - 2)).erase i₀).card
            = ∑ _i ∈ (Finset.Icc 1 (n - 2)).erase i₀, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun i hi ↦ by
              have ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)
              exact hfib_pos i h1 (by omega)
      have htot := Finset.sum_erase_add (Finset.Icc 1 (n - 2)) (fun i ↦ (fib i).card) hi₀
      omega
    refine isMaximalClassPGroup_of_normal_natCard_unique hn hcard hnc
      fun i hi1 hin1 N₁ N₂ h1 h2 hc1 hc2 ↦ ?_
    exact Finset.card_le_one_iff.mp (hall_le1 i (Finset.mem_Icc.mpr ⟨hi1, by omega⟩))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hc1⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hc2⟩)
  · intro hG
    have hall_one : ∀ i ∈ Finset.Icc 1 (n - 2), (fib i).card = 1 := fun i hi ↦ by
      have ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      obtain ⟨N, ⟨hNN, hNc⟩, hNuniq⟩ :=
        maximalClass_unique_normal_of_natCard hG hcard hi1 (by omega)
      have hfib_eq : fib i = {N} := Finset.ext fun M ↦ by
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hM ↦ hNuniq M hM, fun hMN ↦ hMN ▸ ⟨hNN, hNc⟩⟩
      rw [hfib_eq, Finset.card_singleton]
    rw [Finset.sum_congr rfl hall_one, Finset.sum_const, smul_eq_mul, mul_one, hIcc_card,
      hfib_top_card, hG.rank_eq_two]
    simp [Finset.sum_range_succ]; omega

/-- Boundary counterexample at $n = 2$: the Klein four-group `Multiplicative (ZMod 2 × ZMod 2)`
has order $2^2$, has $3 = 2 + 2 - 1$ proper nontrivial normal subgroups, and is not of maximal
class. -/
theorem proper_nontrivial_normal_zmod_two_prod_counterexample :
    Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 2 ^ 2 ∧
      Nat.card {N : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) |
        N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤} = 2 + 2 - 1 ∧
      ¬ IsMaximalClassPGroup 2 (Multiplicative (ZMod 2 × ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let G₂ := Multiplicative (ZMod 2 × ZMod 2)
  have hcard : Nat.card G₂ = 2 ^ 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]; rfl
  refine ⟨hcard, ?_, fun hmax ↦ by have := hmax.three_le_of_natCard_eq_pow hcard; omega⟩
  have heq : {N : Subgroup G₂ | N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤} = {M : Subgroup G₂ | IsCoatom M} := by
    ext N; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hb, ht⟩ ↦ ?_, fun hco ↦ ?_⟩
    · have hdvd : Nat.card ↥N ∣ 2 ^ 2 := hcard ▸ Subgroup.card_subgroup_dvd_card N
      obtain ⟨k, hk, hpow⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
      have hk1 : k = 1 := by
        interval_cases k
        · exact absurd (Subgroup.eq_bot_of_card_eq N (by simpa using hpow)) hb
        · rfl
        · exact absurd (Subgroup.eq_top_of_card_eq N (hpow.trans hcard.symm)) ht
      have hidx : N.index = 2 := by
        have hmul := N.card_mul_index; rw [hpow, hk1, hcard] at hmul; omega
      exact Subgroup.isCoatom_of_index_prime (by rw [hidx]; exact Nat.prime_two)
    · obtain ⟨hN, hidx⟩ :=
        isPGroup_two_multiplicative_zmod_two_prod.normal_and_index_eq_prime_of_isCoatom hco
      exact ⟨hN, fun hbot ↦ by rw [hbot, Subgroup.index_bot, hcard] at hidx; omega, hco.ne_top⟩
  rw [heq]
  exact natCard_isCoatom_multiplicative_zmod_two_prod

end NormalUniquenessAndCount

section NormalIndexAndQuotients

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- If a finite $p$-group $G$ has a unique normal subgroup $T$ of index $p^{p+1}$ and $G / T$ is
of maximal class, then $G$ is of maximal class. -/
theorem isMaximalClassPGroup_of_unique_normal_index_pow_prime_succ [Finite G] (hG : IsPGroup p G)
    {T : Subgroup G} [T.Normal] (hT : T.index = p ^ (p + 1))
    (huniq : ∀ N : Subgroup G, N.Normal → N.index = p ^ (p + 1) → N = T)
    (hquot : IsMaximalClassPGroup p (G ⧸ T)) :
    IsMaximalClassPGroup p G :=
  hG.isMaximalClassPGroup_of_unique_normal_index_pow_prime_succ hT huniq hquot

omit [Fact p.Prime] in
/-- If a finite group $G$ has a unique normal subgroup $T$ of index $\ge p^{p+1}$ and $G / T$ is
of maximal class, then $T = \bot$ and $G$ is of maximal class. -/
theorem isMaximalClassPGroup_of_unique_normal_index_ge_pow_prime_succ [Finite G]
    {T : Subgroup G} [T.Normal] (hT : p ^ (p + 1) ≤ T.index)
    (huniq : ∀ N : Subgroup G, N.Normal → p ^ (p + 1) ≤ N.index → N = T)
    (hquot : IsMaximalClassPGroup p (G ⧸ T)) :
    IsMaximalClassPGroup p G := by
  have hbot : (⊥ : Subgroup G) = T := huniq ⊥ inferInstance <|
    hT.trans ((Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card T)).trans_eq
      (Subgroup.index_bot (G := G)).symm)
  exact hquot.of_mulEquiv
    ((QuotientGroup.quotientMulEquivOfEq hbot.symm).trans (QuotientGroup.quotientBot (G := G)))

/-- In a maximal-class $p$-group $G$, for every normal subgroup $N \trianglelefteq G$ of index
$[G : N] \ge p^3$, the quotient $G / N$ is also of maximal class. -/
theorem quotient_isMaximalClassPGroup_of_normal_index_ge_cube (hG : IsMaximalClassPGroup p G)
    {N : Subgroup G} [N.Normal] (hidx : p ^ 3 ≤ N.index) :
    IsMaximalClassPGroup p (G ⧸ N) := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  obtain ⟨m, -, hcard, -⟩ := isMaximalClassPGroup_iff.mp hG
  obtain ⟨i, him, hNi⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ Subgroup.index_dvd_card N)
  have hi3 : 3 ≤ i := (Nat.pow_le_pow_iff_right hp.one_lt).mp (hNi ▸ hidx)
  have hN_eq : N = (⊤ : Subgroup G).lowerCentralSeries (i - 1) :=
    hG.eq_lowerCentralSeries_of_normal_index_eq_pow hcard (by omega) him hNi
  exact (hG.quotient_lowerCentralSeries hcard (by omega) (by omega)).of_mulEquiv
    (QuotientGroup.quotientMulEquivOfEq hN_eq.symm)

/-- Boundary counterexample at index $p^2$: `DihedralGroup 4` is a maximal-class $2$-group with
`[DihedralGroup 4 : commutator (DihedralGroup 4)] = 2 ^ 2`, yet the abelianization quotient is not
of maximal class. -/
theorem quotient_commutator_not_isMaximalClassPGroup_dihedralGroup_four :
    IsMaximalClassPGroup 2 (DihedralGroup 4) ∧
      (commutator (DihedralGroup 4)).index = 2 ^ 2 ∧
      ¬ IsMaximalClassPGroup 2 (DihedralGroup 4 ⧸ commutator (DihedralGroup 4)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hD : IsMaximalClassPGroup 2 (DihedralGroup 4) :=
    isMaximalClassPGroup_two_dihedralGroup_two_pow (m := 2) le_rfl
  refine ⟨hD, hD.index_commutator, fun hQ ↦ ?_⟩
  have := hQ.three_le_of_natCard_eq_pow hD.natCard_quotient_commutator
  omega

end NormalIndexAndQuotients

section NormalIndexIntervalCriterion

private lemma exists_two_subgroups_index_prime_sq_of_not_isCyclic {p : ℕ} [Fact p.Prime] :
    ∀ {r : ℕ}, 3 ≤ r → ∀ {A : Type*} [Group A] [IsMulCommutative A],
      Nat.card A = p ^ r → ¬ IsCyclic A →
      ∃ M₁ M₂ : Subgroup A, M₁ ≠ M₂ ∧ M₁.index = p ^ 2 ∧ M₂.index = p ^ 2 := by
  have hp : p.Prime := Fact.out
  intro r hr
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro A _ _ hcard hnc
    have hPA : IsPGroup p A := IsPGroup.of_card hcard
    have : Finite A := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero r hp.ne_zero)
    rcases eq_or_lt_of_le hr with rfl | hr4
    · obtain ⟨H₁, H₂, hne, hc1, hc2⟩ := exists_two_subgroups_card_prime_of_not_isCyclic hPA hnc
      have hidx : ∀ H : Subgroup A, Nat.card ↥H = p → H.index = p ^ 2 := fun H hc ↦
        Nat.eq_of_mul_eq_mul_left hp.pos <| by
          have hmul := H.card_mul_index
          rwa [hc, hcard, show p ^ 3 = p * p ^ 2 by ring] at hmul
      exact ⟨H₁, H₂, hne, hidx H₁ hc1, hidx H₂ hc2⟩
    · have hexZ : ∃ Z₀ : Subgroup A, Z₀.Normal ∧ Nat.card ↥Z₀ = p ∧ ¬ IsCyclic (A ⧸ Z₀) := by
        by_cases hfrat : frattini A = ⊥
        · have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp
            (by rw [hcard]; exact Nat.one_lt_pow (by omega) hp.one_lt)
          obtain ⟨Z₀, -, hZ₀_norm, hZ₀_card⟩ :=
            hPA.exists_le_inf_center_card_eq_prime (N := ⊤) top_ne_bot
          refine ⟨Z₀, hZ₀_norm, hZ₀_card, fun hcycQ ↦ ?_⟩
          have hpowA := (hPA.frattini_eq_bot_iff.mp hfrat).2
          obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := A ⧸ Z₀)
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
          have hQ_card : Nat.card (A ⧸ Z₀) = p ^ (r - 1) :=
            Nat.eq_of_mul_eq_mul_right hp.pos <| by
              have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z₀
              rwa [hcard, hZ₀_card, show p ^ r = p ^ (r - 1) * p by
                rw [← pow_succ, Nat.sub_add_cancel (by omega)], eq_comm] at hmul
          have hle_p : Nat.card (A ⧸ Z₀) ≤ p := by
            rw [← Subgroup.card_top (G := A ⧸ Z₀),
              ← (Subgroup.eq_top_iff' _).mpr hg, Nat.card_zpowers]
            exact Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one
              (by rw [← QuotientGroup.mk_pow, hpowA x, QuotientGroup.mk_one]))
          have hlt_p : p < p ^ (r - 1) := by
            calc p = p ^ 1 := (pow_one p).symm
              _ < p ^ (r - 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
          omega
        · obtain ⟨Z₀, hZ₀_inf, hZ₀_norm, hZ₀_card⟩ := hPA.exists_le_inf_center_card_eq_prime hfrat
          let π := QuotientGroup.mk' Z₀
          have hsurj := QuotientGroup.mk'_surjective Z₀
          have hcomap : (frattini (A ⧸ Z₀)).comap π = frattini A := by
            rw [hPA.comap_frattini_eq_of_surjective hsurj, QuotientGroup.ker_mk',
              sup_eq_left.mpr (hZ₀_inf.trans inf_le_left)]
          refine ⟨Z₀, hZ₀_norm, hZ₀_card, fun hcycQ ↦ hnc ?_⟩
          rw [hPA.isCyclic_iff_index_frattini_le, ← hcomap,
            Subgroup.index_comap_of_surjective _ hsurj]
          exact ((hPA.to_quotient Z₀).isCyclic_iff_index_frattini_le).mp hcycQ
      obtain ⟨Z₀, hZ₀_norm, hZ₀_card, hQ_nc⟩ := hexZ
      let π := QuotientGroup.mk' Z₀
      have hsurj := QuotientGroup.mk'_surjective Z₀
      have : IsMulCommutative (A ⧸ Z₀) := ⟨⟨fun x y ↦ by
        obtain ⟨a, rfl⟩ := hsurj x; obtain ⟨b, rfl⟩ := hsurj y
        rw [← map_mul, ← map_mul, mul_comm']⟩⟩
      have hQ_card : Nat.card (A ⧸ Z₀) = p ^ (r - 1) := Nat.eq_of_mul_eq_mul_right hp.pos <| by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z₀
        rwa [hcard, hZ₀_card, show p ^ r = p ^ (r - 1) * p by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)], eq_comm] at hmul
      obtain ⟨K₁, K₂, hne, hi1, hi2⟩ := ih (r - 1) (by omega) (by omega) hQ_card hQ_nc
      refine ⟨K₁.comap π, K₂.comap π, fun heq ↦ hne ?_,
        (K₁.index_comap_of_surjective hsurj).trans hi1,
        (K₂.index_comap_of_surjective hsurj).trans hi2⟩
      rw [← Subgroup.map_comap_eq_self_of_surjective hsurj K₁,
        ← Subgroup.map_comap_eq_self_of_surjective hsurj K₂, heq]

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- If $G$ is a nonabelian group of order $p^m > p^p$ containing at most one normal subgroup of
index $p^k$ for each $2 \le k \le p + 1$, then $G$ is of maximal class. -/
theorem isMaximalClassPGroup_of_normal_index_Icc_unique {m : ℕ} (hnonab : ¬ IsMulCommutative G)
    (hcard : Nat.card G = p ^ m) (hm : p < m)
    (huniq : ∀ k, 2 ≤ k → k ≤ p + 1 → ∀ N₁ N₂ : Subgroup G,
      N₁.Normal → N₂.Normal → N₁.index = p ^ k → N₂.index = p ^ k → N₁ = N₂) :
    IsMaximalClassPGroup p G := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hP : IsPGroup p G := IsPGroup.of_card hcard
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero m hp.ne_zero)
  have hnc : ¬ IsCyclic G := fun hcyc ↦ hnonab ⟨⟨(IsCyclic.commGroup (α := G)).mul_comm⟩⟩
  have hcomm_idx : (commutator G).index = p ^ 2 := by
    let π := QuotientGroup.mk' (commutator G)
    have hsurj := QuotientGroup.mk'_surjective (commutator G)
    obtain ⟨r, hr⟩ := (hP.to_quotient (commutator G)).exists_card_eq
    have hA_nc : ¬ IsCyclic (G ⧸ commutator G) := fun hcycA ↦ hnc <| by
      rw [hP.isCyclic_iff_index_frattini_le]
      have hcomap : (frattini (G ⧸ commutator G)).comap π = frattini G := by
        rw [hP.comap_frattini_eq_of_surjective hsurj, QuotientGroup.ker_mk',
          sup_eq_left.mpr hP.commutator_le_frattini]
      have hleA := ((hP.to_quotient (commutator G)).isCyclic_iff_index_frattini_le).mp hcycA
      have hle_frat : ((frattini (G ⧸ commutator G)).comap π).index ≤ p :=
        (Subgroup.index_comap_of_surjective _ hsurj).trans_le hleA
      rwa [hcomap] at hle_frat
    have hr_ge2 : 2 ≤ r := by
      by_contra hr1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : r ≤ 1) with rfl | rfl
      · have : Subsingleton (G ⧸ commutator G) :=
          Finite.card_le_one_iff_subsingleton.mp (by simp [hr])
        exact hA_nc inferInstance
      · exact hA_nc (isCyclic_of_prime_card (by simpa using hr))
    have hr_le2 : r ≤ 2 := by
      by_contra hr3
      obtain ⟨M₁, M₂, hne, hi1, hi2⟩ :=
        exists_two_subgroups_index_prime_sq_of_not_isCyclic (by omega : 3 ≤ r) hr hA_nc
      have hM1N : M₁.Normal :=
        ⟨fun x hx g ↦ by rw [mul_comm' g x, mul_inv_cancel_right]; exact hx⟩
      have hM2N : M₂.Normal :=
        ⟨fun x hx g ↦ by rw [mul_comm' g x, mul_inv_cancel_right]; exact hx⟩
      have heq := huniq 2 le_rfl (by omega) (M₁.comap π) (M₂.comap π) inferInstance inferInstance
        ((M₁.index_comap_of_surjective hsurj).trans hi1)
        ((M₂.index_comap_of_surjective hsurj).trans hi2)
      exact hne (by
        rw [← Subgroup.map_comap_eq_self_of_surjective hsurj M₁,
          ← Subgroup.map_comap_eq_self_of_surjective hsurj M₂, heq])
    rw [(commutator G).index_eq_card, hr, show r = 2 by omega]
  have hidx_of_card : ∀ {H : Subgroup G} {i : ℕ}, i ≤ m → Nat.card ↥H = p ^ i →
      H.index = p ^ (m - i) := fun {H i} him hc ↦
    Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) <| by
      have hmul := H.card_mul_index
      rwa [hc, hcard, show p ^ m = p ^ i * p ^ (m - i) by
        rw [← pow_add, Nat.add_sub_of_le him]] at hmul
  rcases eq_or_lt_of_le (show p + 1 ≤ m by omega) with rfl | hlt
  · exact isMaximalClassPGroup_of_normal_natCard_unique (by omega) hcard hnc
      fun i hi1 him N₁ N₂ h1 h2 hc1 hc2 ↦
        huniq (p + 1 - i) (by omega) (by omega) N₁ N₂ h1 h2
          (hidx_of_card (by omega) hc1) (hidx_of_card (by omega) hc2)
  · obtain ⟨T, hTN, -, -, hTc⟩ := hP.exists_normal_between_card_eq_pow (M := ⊥) (N := ⊤) bot_le
      (a := 0) (b := m) (by simp) (by rw [Subgroup.card_top, hcard])
      (Nat.zero_le (m - (p + 1))) (by omega)
    have hTi : T.index = p ^ (p + 1) := by
      have hi := hidx_of_card (by omega) hTc
      rwa [show m - (m - (p + 1)) = p + 1 by omega] at hi
    let πT := QuotientGroup.mk' T
    have hsurjT := QuotientGroup.mk'_surjective T
    have hQT_card : Nat.card (G ⧸ T) = p ^ (p + 1) := T.index_eq_card.symm.trans hTi
    have hQT_nc : ¬ IsCyclic (G ⧸ T) := fun hcycQ ↦ by
      have hQT_ab : IsMulCommutative (G ⧸ T) := ⟨⟨(IsCyclic.commGroup (α := G ⧸ T)).mul_comm⟩⟩
      have hle : commutator G ≤ T :=
        Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hQT_ab
      have hle_c : Nat.card ↥(commutator G) ≤ Nat.card ↥T := Subgroup.card_le_of_le hle
      have hm1 := (commutator G).card_mul_index
      have hm2 := T.card_mul_index
      rw [hcomm_idx] at hm1
      rw [hTi] at hm2
      have hp_lt : p ^ 2 < p ^ (p + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
      have hpos : 0 < Nat.card ↥(commutator G) := Nat.card_pos
      nlinarith
    have hQT_max : IsMaximalClassPGroup p (G ⧸ T) :=
      isMaximalClassPGroup_of_normal_natCard_unique (by omega) hQT_card hQT_nc
        fun i hi1 hip M₁ M₂ h1 h2 hc1 hc2 ↦ by
          have hMi : ∀ M : Subgroup (G ⧸ T), Nat.card ↥M = p ^ i →
              (M.comap πT).index = p ^ (p + 1 - i) := fun M hc ↦ by
            rw [M.index_comap_of_surjective hsurjT]
            exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) <| by
              have hmul := M.card_mul_index
              rwa [hc, hQT_card, show p ^ (p + 1) = p ^ i * p ^ (p + 1 - i) by
                rw [← pow_add, Nat.add_sub_of_le (by omega)]] at hmul
          have heq := huniq (p + 1 - i) (by omega) (by omega) (M₁.comap πT) (M₂.comap πT)
            inferInstance inferInstance (hMi M₁ hc1) (hMi M₂ hc2)
          rw [← Subgroup.map_comap_eq_self_of_surjective hsurjT M₁,
            ← Subgroup.map_comap_eq_self_of_surjective hsurjT M₂, heq]
    exact hP.isMaximalClassPGroup_of_unique_normal_index_pow_prime_succ hTi
      (fun N hN hNi ↦ huniq (p + 1) (by omega) le_rfl N T hN hTN hNi hTi) hQT_max

/-- If $G$ is a nonabelian group of order $p^m > p^p$ containing a unique normal subgroup of index
$p^k$ for each $2 \le k \le p + 1$, then $G$ is of maximal class. -/
theorem isMaximalClassPGroup_of_unique_normal_index_Icc {m : ℕ} (hnonab : ¬ IsMulCommutative G)
    (hcard : Nat.card G = p ^ m) (hm : p < m)
    (huniq : ∀ k, 2 ≤ k → k ≤ p + 1 → ∃! N : Subgroup G, N.Normal ∧ N.index = p ^ k) :
    IsMaximalClassPGroup p G :=
  isMaximalClassPGroup_of_normal_index_Icc_unique hnonab hcard hm
    fun k hk2 hkp N₁ N₂ h1 h2 hi1 hi2 ↦ by
      obtain ⟨N, _, hN_uniq⟩ := huniq k hk2 hkp
      exact (hN_uniq N₁ ⟨h1, hi1⟩).trans (hN_uniq N₂ ⟨h2, hi2⟩).symm

end NormalIndexIntervalCriterion

section SuzukiAndCentralizerPrimeSq

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- **Suzuki's self-centralizing subgroup criterion**: if a finite nonabelian $p$-group $G$ has a
proper subgroup $A < G$ of order $p^2$ satisfying $C_G(A) = A$, then $G$ is of maximal class. -/
theorem isMaximalClassPGroup_of_centralizer_eq_self [Finite G] (hG : IsPGroup p G)
    (hnonab : ¬ IsMulCommutative G) {A : Subgroup G} (hA_lt : A < ⊤)
    (hA_card : Nat.card ↥A = p ^ 2) (hCA : Subgroup.centralizer (A : Set G) = A) :
    IsMaximalClassPGroup p G :=
  hG.isMaximalClassPGroup_of_centralizer_eq_self hnonab hA_lt hA_card hCA

/-- A finite $p$-group $G$ of order $\ge p^3$ is of maximal class if and only if $G$ contains an
element $x$ whose centralizer $C_G(x)$ has order $p^2$. -/
theorem isMaximalClassPGroup_iff_exists_natCard_centralizer_eq_prime_sq [Finite G]
    (hG : IsPGroup p G) (hcard_ge : p ^ 3 ≤ Nat.card G) :
    IsMaximalClassPGroup p G ↔
      ∃ x : G, Nat.card ↥(Subgroup.centralizer ({x} : Set G)) = p ^ 2 := by
  have hp : p.Prime := Fact.out
  refine ⟨fun hmax ↦ ?_, fun ⟨x, hx⟩ ↦
    hG.isMaximalClassPGroup_of_natCard_centralizer_eq_prime_sq hcard_ge hx⟩
  obtain ⟨n, hn3, hcard, -⟩ := isMaximalClassPGroup_iff.mp hmax
  rcases eq_or_lt_of_le hn3 with rfl | hn4
  · have hZ_lt : Subgroup.center G < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
      have hc : p ^ 3 = p ^ 1 := by
        rw [pow_one, ← hcard, ← Subgroup.card_top, ← htop, hmax.natCard_center]
      have := Nat.pow_right_injective hp.two_le hc; omega
    obtain ⟨x, -, hxZ⟩ := IsConcreteLE.exists_of_lt hZ_lt
    let C := Subgroup.centralizer ({x} : Set G)
    have hZ_lt_C : Subgroup.center G < C := lt_of_le_of_ne
      (fun z hz ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]; exact Subgroup.mem_center_iff.mp hz x)
      (fun heq ↦ hxZ (heq.symm ▸ Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]))
    have hC_lt_top : C < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hxZ <|
      Subgroup.mem_center_iff.mpr fun g ↦
        (Subgroup.mem_centralizer_iff.mp (htop.symm ▸ Subgroup.mem_top g) x rfl).symm
    obtain ⟨k, hk⟩ := (hG.to_subgroup C).exists_card_eq
    have hk_gt1 : 1 < k := by
      by_contra hk1
      have hle : Nat.card ↥C ≤ Nat.card ↥(Subgroup.center G) := by
        rw [hk, hmax.natCard_center]
        simpa using Nat.pow_le_pow_right hp.pos (by omega : k ≤ 1)
      exact hZ_lt_C.ne (Subgroup.eq_of_le_of_card_ge hZ_lt_C.le hle)
    have hk_lt3 : k < 3 := by
      by_contra hk3
      have hle : Nat.card ↥(⊤ : Subgroup G) ≤ Nat.card ↥C := by
        rw [Subgroup.card_top, hcard, hk]
        exact Nat.pow_le_pow_right hp.pos (by omega : 3 ≤ k)
      exact hC_lt_top.ne (Subgroup.eq_of_le_of_card_ge hC_lt_top.le hle)
    exact ⟨x, by rw [hk, show k = 2 by omega]⟩
  · rcases hp.eq_two_or_odd' with rfl | hp_odd
    · obtain ⟨x, -, hx⟩ := IsConcreteLE.exists_of_lt
        (lt_top_iff_ne_top.mpr (hmax.firstTwoStepCentralizer_ne_top hcard hn4))
      exact ⟨x, hmax.natCard_centralizer_eq_prime_sq_of_notMem_firstTwoStepCentralizer_of_two
        hcard hn4 hx⟩
    · obtain ⟨s, -, -, -, -, hs1, hs2, -, -⟩ :=
        hmax.exists_blackburn_generators hp_odd hcard hn4
      refine ⟨s, hmax.natCard_centralizer_eq_prime_sq_of_notMem_twoStepCentralizer hcard hn4
        fun k hk1 hkn ↦ ?_⟩
      rcases eq_or_lt_of_le hkn with rfl | hlt
      · exact hs2
      · rwa [hmax.twoStepCentralizer_eq_firstTwoStepCentralizer hp_odd hcard hn4 hk1 (by omega)]

/-- Nonabelian formulation of the single-element centralizer criterion: a finite nonabelian
$p$-group $G$ is of maximal class if and only if $G$ has an element with centralizer of order
$p^2$. -/
theorem isMaximalClassPGroup_iff_exists_natCard_centralizer_eq_prime_sq_of_not_isMulCommutative
    [Finite G] (hG : IsPGroup p G) (hnonab : ¬ IsMulCommutative G) :
    IsMaximalClassPGroup p G ↔
      ∃ x : G, Nat.card ↥(Subgroup.centralizer ({x} : Set G)) = p ^ 2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, hcard⟩ := hG.exists_card_eq
  have hn3 : 3 ≤ n := by
    by_contra hn2
    interval_cases n
    · have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by simp [hcard])
      exact hnonab inferInstance
    · have : IsCyclic G := isCyclic_of_prime_card (by simpa using hcard)
      exact hnonab ⟨⟨(IsCyclic.commGroup (α := G)).mul_comm⟩⟩
    · exact hnonab (IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard)
  exact isMaximalClassPGroup_iff_exists_natCard_centralizer_eq_prime_sq hG
    (hcard ▸ Nat.pow_le_pow_right hp.pos hn3)

/-- Boundary counterexample at order $p^2$: `Multiplicative (ZMod 4)` is a $2$-group with an
element whose centralizer has order $2^2$, yet it is abelian and not of maximal class. -/
theorem centralizer_prime_sq_zmod_four_counterexample :
    IsPGroup 2 (Multiplicative (ZMod 4)) ∧
      (∃ x : Multiplicative (ZMod 4),
        Nat.card ↥(Subgroup.centralizer ({x} : Set (Multiplicative (ZMod 4)))) = 2 ^ 2) ∧
      ¬ IsMaximalClassPGroup 2 (Multiplicative (ZMod 4)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨isPGroup_two_multiplicative_zmod_four, ⟨1, ?_⟩,
    fun hmax ↦ hmax.not_isMulCommutative inferInstance⟩
  have htop : Subgroup.centralizer ({(1 : Multiplicative (ZMod 4))} : Set _) = ⊤ :=
    eq_top_iff.mpr fun g _ ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy, one_mul, mul_one]
  rw [htop, Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; rfl

end SuzukiAndCentralizerPrimeSq

section NonabelianCubeCentralizerCriterion

universe u

private lemma not_isMulCommutative_quotient_center_of_card_pow_four {p : ℕ} [Fact p.Prime]
    {K : Type u} [Group K] [Finite K] (hK : IsPGroup p K) (hcard : Nat.card K = p ^ 4)
    (hZ_card : Nat.card ↥(Subgroup.center K) = p) (hnonab : ¬ IsMulCommutative K) :
    ¬ IsMulCommutative (K ⧸ Subgroup.center K) := fun hQ_ab ↦ by
  have hp : p.Prime := Fact.out
  have hcomm_le : commutator K ≤ Subgroup.center K :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hQ_ab
  have hcomm_ne : commutator K ≠ ⊥ := fun hbot ↦ hnonab ⟨⟨fun a b ↦
    commutatorElement_eq_one_iff_mul_comm.mp <| Subgroup.mem_bot.mp
      (hbot ▸ _root_.commutator_def K ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))⟩⟩
  have hcomm_gt1 : 1 < Nat.card ↥(commutator K) :=
    Finite.one_lt_card_iff_nontrivial.mpr ((Subgroup.nontrivial_iff_ne_bot _).mpr hcomm_ne)
  have hcomm_card : Nat.card ↥(commutator K) = p :=
    (hp.eq_one_or_self_of_dvd _ (hZ_card ▸ Subgroup.card_dvd_of_le hcomm_le)).resolve_left
      hcomm_gt1.ne'
  have hcomm_eq : commutator K = Subgroup.center K :=
    Subgroup.eq_of_le_of_card_ge hcomm_le (by rw [hcomm_card, hZ_card])
  have hpow_Z : ∀ u : K, u ^ p ∈ Subgroup.center K := fun u ↦
    Subgroup.mem_center_iff.mpr fun v ↦ (commutatorElement_eq_one_iff_mul_comm.mp <| by
      rw [commutatorElement_pow_left_of_commutator_le_center hcomm_le]
      have huv : ⁅u, v⁆ ∈ Subgroup.center K := hcomm_le (_root_.commutator_def K ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v))
      have hp1 : (⟨⁅u, v⁆, huv⟩ : ↥(Subgroup.center K)) ^ p = 1 := hZ_card ▸ pow_card_eq_one'
      exact congrArg Subtype.val hp1).symm
  have hfrat_eq : frattini K = commutator K := le_antisymm
    ((hK.frattini_le_iff (N := commutator K)).mpr ⟨inferInstance, fun w ↦ by
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective w
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hcomm_eq]
      exact hpow_Z u⟩)
    hK.commutator_le_frattini
  have hextra : IsExtraspecialPGroup p K :=
    isExtraspecialPGroup_iff.mpr ⟨hK, hfrat_eq, hcomm_eq, hZ_card⟩
  obtain ⟨m, -, -, -, hm_card⟩ := hextra.exists_rank_and_natCard
  have := Nat.pow_right_injective hp.two_le (hcard.symm.trans hm_card)
  omega

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]

/-- If a finite $p$-group $G$ contains a nonabelian subgroup $B$ of order $p^3$ with
$C_G(B) \le B$, then $G$ is of maximal class. -/
theorem isMaximalClassPGroup_of_nonabelian_cube_centralizer_le [Finite G] (hG : IsPGroup p G)
    {B : Subgroup G} (hB_nonab : ¬ IsMulCommutative ↥B) (hB_card : Nat.card ↥B = p ^ 3)
    (hCB : Subgroup.centralizer (B : Set G) ≤ B) :
    IsMaximalClassPGroup p G := by
  have hp : p.Prime := Fact.out
  suffices key : ∀ (M : ℕ) {H : Type u} [Group H] [Finite H],
      Nat.card H = M → IsPGroup p H → ∀ {B : Subgroup H}, ¬ IsMulCommutative ↥B →
        Nat.card ↥B = p ^ 3 → Subgroup.centralizer (B : Set H) ≤ B → IsMaximalClassPGroup p H from
    key (Nat.card G) rfl hG hB_nonab hB_card hCB
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro H _ _ rfl hH B hBn hBc hCB'
    have : Group.IsNilpotent H := hH.isNilpotent
    have hB_max : IsMaximalClassPGroup p ↥B :=
      (isMaximalClassPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube hBc).mpr hBn
    by_cases hB_top : B = ⊤
    · exact hB_max.of_mulEquiv ((MulEquiv.subgroupCongr hB_top).trans Subgroup.topEquiv)
    · have hB_lt : B < ⊤ := lt_top_iff_ne_top.mpr hB_top
      let C := Subgroup.centralizer (B : Set H)
      have hC_eq : C = (Subgroup.center ↥B).map B.subtype := le_antisymm
        (fun x hx ↦ ⟨⟨x, hCB' hx⟩, Subgroup.mem_center_iff.mpr fun y ↦
          Subtype.ext (Subgroup.mem_centralizer_iff.mp hx y y.2), rfl⟩)
        (by
          rintro _ ⟨z, hz, rfl⟩
          exact Subgroup.mem_centralizer_iff.mpr fun y hy ↦
            congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨y, hy⟩))
      have hC_card : Nat.card ↥C = p := by
        rw [hC_eq, ← Nat.card_congr
          (Subgroup.equivMapOfInjective _ _ B.subtype_injective).toEquiv]
        exact hB_max.natCard_center
      have hZ_le_C : Subgroup.center H ≤ C := fun z hz ↦
        Subgroup.mem_centralizer_iff.mpr fun y _ ↦ Subgroup.mem_center_iff.mp hz y
      have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp <| lt_of_lt_of_le
        (by rw [hBc]; exact Nat.one_lt_pow (by decide) hp.one_lt)
        ((Subgroup.card_le_of_le hB_lt.le).trans_eq Subgroup.card_top)
      have hZ_gt1 : 1 < Nat.card ↥(Subgroup.center H) :=
        Finite.one_lt_card_iff_nontrivial.mpr hH.center_nontrivial
      have hZ_card : Nat.card ↥(Subgroup.center H) = p :=
        (hp.eq_one_or_self_of_dvd _ (hC_card ▸ Subgroup.card_dvd_of_le hZ_le_C)).resolve_left
          hZ_gt1.ne'
      have hZC : Subgroup.center H = C :=
        Subgroup.eq_of_le_of_card_ge hZ_le_C (by rw [hZ_card, hC_card])
      have hZ_le_B : Subgroup.center H ≤ B := hZC.trans_le hCB'
      let N := Subgroup.normalizer (B : Set H)
      have hB_lt_N : B < N := Group.normalizerCondition_of_isNilpotent B hB_lt
      have hC_le_N : C ≤ N := hCB'.trans hB_lt_N.le
      obtain ⟨r, hr⟩ := ((hH.to_subgroup N).to_quotient (C.subgroupOf N)).exists_card_eq
      have hr_lt4 : r < 4 := by
        by_contra hr4
        exact not_prime_pow_four_dvd_natCard_mulAut_of_card_eq_prime_cube hBc hBn
          (dvd_trans (Nat.pow_dvd_pow p (by omega : 4 ≤ r))
            (hr ▸ natCard_normalizer_quotient_centralizer_dvd B))
      have hN_mul : Nat.card ↥N = p ^ r * p := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (C.subgroupOf N)
        rwa [hr, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hC_le_N).toEquiv, hC_card] at hmul
      have hr_ge3 : 3 ≤ r := by
        by_contra hr2
        have hle : Nat.card ↥N ≤ Nat.card ↥B := by
          rw [hN_mul, ← pow_succ, hBc]
          exact Nat.pow_le_pow_right hp.pos (by omega : r + 1 ≤ 3)
        exact hB_lt_N.ne (Subgroup.eq_of_le_of_card_ge hB_lt_N.le hle)
      have hr3 : r = 3 := by omega
      have hN_card : Nat.card ↥N = p ^ 4 := by rw [hN_mul, hr3]; ring
      let q := QuotientGroup.mk' (Subgroup.center H)
      let B' : Subgroup (H ⧸ Subgroup.center H) := N.map q
      have hZ_le_N : Subgroup.center H ≤ N := hZC.trans_le hC_le_N
      have hker_N : (q.comp N.subtype).ker = (Subgroup.center H).subgroupOf N := by
        ext ⟨x, _⟩
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
          Subgroup.mem_subgroupOf]
        exact QuotientGroup.eq_one_iff _
      have hrange_N : (q.comp N.subtype).range = B' := by ext y; simp [B', q]
      let eB' : (↥N ⧸ (Subgroup.center H).subgroupOf N) ≃* ↥B' :=
        (QuotientGroup.quotientMulEquivOfEq hker_N.symm).trans
          ((QuotientGroup.quotientKerEquivRange (q.comp N.subtype)).trans
            (MulEquiv.subgroupCongr hrange_N))
      have hB'_card : Nat.card ↥B' = p ^ 3 := by
        rw [← Nat.card_congr eB'.toEquiv, hZC, hr, hr3]
      have hZN_eq : Subgroup.center ↥N = (Subgroup.center H).subgroupOf N := le_antisymm
        (fun u hu ↦ by
          rw [Subgroup.mem_subgroupOf, hZC]
          exact Subgroup.mem_centralizer_iff.mpr fun y hy ↦ congrArg Subtype.val
            (Subgroup.mem_center_iff.mp hu ⟨y, hB_lt_N.le hy⟩))
        (fun u hu ↦ Subgroup.mem_center_iff.mpr fun v ↦ Subtype.ext <|
          Subgroup.mem_center_iff.mp (Subgroup.mem_subgroupOf.mp hu) v)
      have hZN_card : Nat.card ↥(Subgroup.center ↥N) = p := by
        rw [hZN_eq, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ_le_N).toEquiv, hZ_card]
      have hN_nonab : ¬ IsMulCommutative ↥N := fun _ ↦ hBn ⟨⟨fun a b ↦ Subtype.ext <| by
        simpa only [Subgroup.coe_mul] using
          congrArg Subtype.val (mul_comm' (⟨a, hB_lt_N.le a.2⟩ : ↥N) ⟨b, hB_lt_N.le b.2⟩)⟩⟩
      have hB'_nonab : ¬ IsMulCommutative ↥B' := fun _ ↦ by
        have : IsMulCommutative (↥N ⧸ (Subgroup.center H).subgroupOf N) :=
          ⟨⟨fun a b ↦ eB'.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩
        exact not_isMulCommutative_quotient_center_of_card_pow_four (hH.to_subgroup N) hN_card
          hZN_card hN_nonab ⟨⟨fun a b ↦ (QuotientGroup.quotientMulEquivOfEq hZN_eq).injective
            (by rw [map_mul, map_mul, mul_comm'])⟩⟩
      have hconj_mem : ∀ g : H, q g ∈ Subgroup.centralizer (B' : Set _) →
          ∀ b ∈ B, g * b * g⁻¹ ∈ B := fun g hg b hb ↦ by
        have hqb : q b ∈ B' := Subgroup.mem_map_of_mem q (hB_lt_N.le hb)
        have hker : ⁅g, b⁆ ∈ Subgroup.center H := by
          rw [← QuotientGroup.eq_one_iff]
          change q ⁅g, b⁆ = 1
          rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
          exact (Subgroup.mem_centralizer_iff.mp hg (q b) hqb).symm
        have hid : g * b * g⁻¹ = ⁅g, b⁆ * b := by simp [commutatorElement_def, mul_assoc]
        exact hid ▸ mul_mem (hZ_le_B hker) hb
      have hCB'' : Subgroup.centralizer (B' : Set (H ⧸ Subgroup.center H)) ≤ B' := fun y hy ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center H) y
        refine Subgroup.mem_map_of_mem q (Subgroup.mem_normalizer_iff.mpr fun b ↦
          ⟨hconj_mem x hy b, fun hxb ↦ ?_⟩)
        have hinv := hconj_mem x⁻¹ (by rw [map_inv]; exact inv_mem hy) (x * b * x⁻¹) hxb
        simpa [mul_assoc] using hinv
      have hQ_lt : Nat.card (H ⧸ Subgroup.center H) < Nat.card H := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center H)
        rw [hZ_card] at hmul
        have hpos : 0 < Nat.card (H ⧸ Subgroup.center H) := Nat.card_pos
        nlinarith [hp.one_lt]
      have hQ_max : IsMaximalClassPGroup p (H ⧸ Subgroup.center H) :=
        ih (Nat.card (H ⧸ Subgroup.center H)) hQ_lt rfl (hH.to_quotient _) hB'_nonab hB'_card
          hCB''
      obtain ⟨k, hk3, hQk_card, hQk_cl⟩ := isMaximalClassPGroup_iff.mp hQ_max
      have hH_card : Nat.card H = p ^ (k + 1) := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center H)
        rwa [hQk_card, hZ_card, ← pow_succ] at hmul
      refine isMaximalClassPGroup_iff.mpr ⟨k + 1, by omega, hH_card, ?_⟩
      rw [Group.nilpotencyClass_eq_quotient_center_add_one, hQk_cl]; omega

/-- If a finite $p$-group $G$ contains a nonabelian subgroup $B$ of order $p^3$ with
$C_G(B) < B$, then $G$ is of maximal class. -/
theorem isMaximalClassPGroup_of_nonabelian_cube_centralizer_lt [Finite G] (hG : IsPGroup p G)
    {B : Subgroup G} (hB_nonab : ¬ IsMulCommutative ↥B) (hB_card : Nat.card ↥B = p ^ 3)
    (hCB : Subgroup.centralizer (B : Set G) < B) :
    IsMaximalClassPGroup p G :=
  isMaximalClassPGroup_of_nonabelian_cube_centralizer_le hG hB_nonab hB_card hCB.le

end NonabelianCubeCentralizerCriterion

end Papers.arxiv_2006_15737

end
