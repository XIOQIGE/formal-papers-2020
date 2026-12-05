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

public import PaperLib.GroupTheory.PGroup.MaximalClassBlackburn
public import Mathlib.GroupTheory.Complement
public import Papers.arxiv_2006_15737.Preliminaries

import PaperLib.GroupTheory.PGroup.MaximalClassFundamental
import PaperLib.GroupTheory.PGroup.TwoStepCentralizer
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.FinCases

/-!
# Maximal-Class Subgroup Criteria, Quotient Exponents, and Order-$p^4$ Characterizations

This module formalizes the second half of Section 3 (*$p$-groups of maximal class*, lines 310–409)
of Noureddine Snanou, *On p-groups of maximal class* (`arXiv:2006.15737v2`), establishing
normalizer, overgroup, and maximal-subgroup criteria for maximal nilpotency class, the exponent-$p$
theorem on prime-cube quotients for odd primes, and characterizations of maximal-class $p$-groups
of order $p^4$.

## Main declarations

* `isMaximalClassPGroup_of_normalizer`: if $N_G(H)$ is of maximal class in a finite $p$-group $G$,
  then $G$ is of maximal class.
* `not_isMaximalClassPGroup_of_cyclic_center_quotient`: if $N \trianglelefteq G$ has $|N| > p$,
  $|G / N| > p$, $Z(G / N)$ is cyclic, and $R / N \trianglelefteq G / N$ has order $p$, then $R$
  is not of maximal class.
* `isMaximalClassPGroup_of_relIndex_prime_subgroups`,
  `isMaximalClassPGroup_of_card_mul_pow_subgroups`: overgroup criteria for maximal class.
* `exponent_quotient_eq_prime_of_normal_index_cube`,
  `exponent_quotient_center_dihedralGroup_eight`: $\exp(G / N) = p$ when $p > 2$, $m > 3$, and
  $[G : N] = p^3$, with sharpness at $p = 2, m = 4$ on `DihedralGroup 8`.
* `isMaximalClassPGroup_of_abelian_index_prime`,
  `isMaximalClassPGroup_of_maximalClass_index_prime`: maximal-class criteria from an abelian or
  maximal-class subgroup of index $p$ when $[G : [G, G]] = p^2$.
* `isMaximalClassPGroup_of_natCard_eq_prime_pow_four_iff`,
  `isMaximalClassPGroup_of_natCard_eq_prime_pow_four_of_exponent_of_indecomposable`,
  `isMaximalClassPGroup_of_natCard_eq_prime_pow_four_of_exponent_of_not_mulEquiv_prod`,
  `isMaximalClassPGroup_of_natCard_eq_prime_pow_four_of_exponent_of_rank_eq_two`,
  `unipotentShiftFiveThree_exercises_witness`: order-$p^4$ maximal-class characterizations and
  joint intended-domain witness on `Group.UnipotentShiftFiveThree`.

## Source correspondence

* `main.tex` (`arXiv:2006.15737v2`, Section 3, lines 310–409):
  * Proposition 3.5 (lines 310–322): `isMaximalClassPGroup_of_normalizer`.
  * Lemma 3.1 (lines 324–332):
    `not_isMaximalClassPGroup_of_cyclic_center_quotient`.
  * Proposition 3.6 (lines 334–344):
    `isMaximalClassPGroup_of_relIndex_prime_subgroups`.
  * Prose overgroup corollary (lines 346–351): `isMaximalClassPGroup_of_card_mul_pow_subgroups`.
  * Proposition 3.7 (lines 353–362):
    `exponent_quotient_eq_prime_of_normal_index_cube`,
    `exponent_quotient_center_dihedralGroup_eight`.
  * Proposition 3.8 (lines 368–378):
    `isMaximalClassPGroup_of_abelian_index_prime`.
  * Prose maximal-class subgroup criterion (Berkovich, Vol. 1, Theorem 9.10, lines 380–381):
    `isMaximalClassPGroup_of_maximalClass_index_prime`.
  * Proposition 3.9 (lines 383–390):
    `isMaximalClassPGroup_of_natCard_eq_prime_pow_four_iff`.
  * Proposition 3.10 (lines 392–400):
    `isMaximalClassPGroup_of_natCard_eq_prime_pow_four_of_exponent_of_indecomposable`,
    `isMaximalClassPGroup_of_natCard_eq_prime_pow_four_of_exponent_of_not_mulEquiv_prod`.
  * Proposition 3.11 (lines 402–408) and joint witness:
    `isMaximalClassPGroup_of_natCard_eq_prime_pow_four_of_exponent_of_rank_eq_two`,
    `unipotentShiftFiveThree_exercises_witness`.

## Implementation notes

* `main.tex` line 349 (`arXiv:2006.15737v2`): the prose proof prints $|M : H| = p^k - 1$ instead of
  $|M : H| = p^{k-1}$; when $H = \bot$ and $k = 2$, $|M| = p$ does not satisfy $|M| > p$, and
  choosing $F$ of order $p^2$ directly refutes `IsMaximalClassPGroup p F`. See `README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2006_15737

universe u

open Subgroup
open scoped commutatorElement

section SharedHelpers

private lemma comap_map_mk'_of_le {G : Type*} [Group G] {N H : Subgroup G} [N.Normal]
    (hNH : N ≤ H) : (H.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = H := by
  rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hNH]

private lemma index_map_mk'_of_le {G : Type*} [Group G] {N H : Subgroup G} [N.Normal]
    (hNH : N ≤ H) : (H.map (QuotientGroup.mk' N)).index = H.index :=
  ((H.map (QuotientGroup.mk' N)).index_comap_of_surjective
    (QuotientGroup.mk'_surjective N)).symm.trans
      (congrArg Subgroup.index (comap_map_mk'_of_le hNH))

private noncomputable def quotientSubgroupOfEquivMapMk' {G : Type*} [Group G]
    (N H : Subgroup G) [N.Normal] :
    (↥H ⧸ N.subgroupOf H) ≃* ↥(H.map (QuotientGroup.mk' N)) :=
  let q := QuotientGroup.mk' N
  have hker : (q.comp H.subtype).ker = N.subgroupOf H := by
    ext ⟨x, _⟩; exact QuotientGroup.eq_one_iff x
  have hrange : (q.comp H.subtype).range = H.map q := by ext y; simp [q]
  ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivRange (q.comp H.subtype))).trans
    (MulEquiv.subgroupCongr hrange)

private lemma lt_top_of_card_lt {G : Type*} [Group G] {L : Subgroup G}
    (h : Nat.card ↥L < Nat.card G) : L < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦ by rw [htop, Subgroup.card_top] at h; exact h.false

private lemma inf_eq_bot_of_isComplement' {G : Type*} [Group G] {H K : Subgroup G}
    (hcomp : Subgroup.IsComplement' H K) : H ⊓ K = ⊥ := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective] at hcomp
  refine eq_bot_iff.mpr fun g ⟨hgH, hgK⟩ ↦ Subgroup.mem_bot.mpr ?_
  exact congrArg (fun q : ↥H × ↥K ↦ q.1.1)
    (hcomp.1 (a₁ := (⟨g, hgH⟩, 1)) (a₂ := (1, ⟨g, hgK⟩)) (by simp))

private lemma isComplement'_of_normal_inf_bot_sup_top {G : Type*} [Group G] {H K : Subgroup G}
    [H.Normal] (hinf : H ⊓ K = ⊥) (hsup : H ⊔ K = ⊤) : Subgroup.IsComplement' H K := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective]
  refine ⟨fun ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ heq ↦ ?_, fun g ↦ ?_⟩
  · dsimp only at heq
    have hmem : h₂.1⁻¹ * h₁.1 ∈ H ⊓ K := Subgroup.mem_inf.mpr ⟨mul_mem (inv_mem h₂.2) h₁.2, by
      have hk_eq : h₂.1⁻¹ * h₁.1 = k₂.1 * k₁.1⁻¹ := by
        calc h₂.1⁻¹ * h₁.1 = h₂.1⁻¹ * (h₁.1 * k₁.1) * k₁.1⁻¹ := by group
          _ = h₂.1⁻¹ * (h₂.1 * k₂.1) * k₁.1⁻¹ := by rw [heq]
          _ = k₂.1 * k₁.1⁻¹ := by group
      rw [hk_eq]; exact mul_mem k₂.2 (inv_mem k₁.2)⟩
    have hh : h₁.1 = h₂.1 := (inv_mul_eq_one.mp (Subgroup.mem_bot.mp (hinf ▸ hmem))).symm
    exact Prod.ext (Subtype.ext hh) (Subtype.ext (mul_left_cancel (hh ▸ heq)))
  · have hg : g ∈ H ⊔ K := hsup.symm ▸ Subgroup.mem_top g
    rw [← SetLike.mem_coe, Subgroup.normal_mul] at hg
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hg
    exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩

variable {p : ℕ} [Fact p.Prime]

private lemma isMaximalClassPGroup_of_quotient_center {G : Type*} [Group G] [Finite G]
    (hZ : Nat.card ↥(Subgroup.center G) = p)
    (hQ : IsMaximalClassPGroup p (G ⧸ Subgroup.center G)) :
    IsMaximalClassPGroup p G := by
  obtain ⟨k, hk3, hQk_card, hQk_cl⟩ := isMaximalClassPGroup_iff.mp hQ
  have hG_card : Nat.card G = p ^ (k + 1) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
    rwa [hQk_card, hZ, ← pow_succ] at hmul
  have : Group.IsNilpotent G := (IsPGroup.of_card hG_card).isNilpotent
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [hG_card]; exact Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt)
  refine isMaximalClassPGroup_iff.mpr ⟨k + 1, by omega, hG_card, ?_⟩
  rw [Group.nilpotencyClass_eq_quotient_center_add_one, hQk_cl]; omega

private lemma le_center_of_normal_card_eq_prime {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {K : Subgroup G} [K.Normal] (hK : Nat.card ↥K = p) :
    K ≤ Subgroup.center G := by
  have hp : p.Prime := Fact.out
  have : Group.IsNilpotent G := hG.isNilpotent
  have hK_ne : K ≠ ⊥ := fun hbot ↦ hp.ne_one (by rw [← hK, hbot, Subgroup.card_bot])
  have hinf_ne : K ⊓ Subgroup.center G ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hK_ne
  have hgt : 1 < Nat.card ↥(K ⊓ Subgroup.center G) :=
    Finite.one_lt_card_iff_nontrivial.mpr ((Subgroup.nontrivial_iff_ne_bot _).mpr hinf_ne)
  have hdvd : Nat.card ↥(K ⊓ Subgroup.center G) ∣ p :=
    hK ▸ Subgroup.card_dvd_of_le (inf_le_left : K ⊓ Subgroup.center G ≤ K)
  have hcard_eq := (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hgt.ne'
  have heq : K ⊓ Subgroup.center G = K :=
    Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hcard_eq, hK])
  exact heq ▸ inf_le_right

private lemma not_isMulCommutative_of_card_pow_of_index_commutator {G : Type*} [Group G]
    {m : ℕ} (hm : 3 ≤ m) (hcard : Nat.card G = p ^ m) (hcomm : (commutator G).index = p ^ 2) :
    ¬ IsMulCommutative G := fun _ ↦ by
  have hbot : commutator G = ⊥ :=
    le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id G))
  rw [hbot, Subgroup.index_bot, hcard] at hcomm
  have := Nat.pow_right_injective (Fact.out : p.Prime).two_le hcomm; omega

private lemma exists_normal_le_index_sq {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) {A : Subgroup P} [A.Normal] (hA : p < Nat.card ↥A) :
    ∃ T : Subgroup P, T.Normal ∧ T ≤ A ∧ (T.subgroupOf A).index = p ^ 2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨b, hb⟩ := (hP.to_subgroup A).exists_card_eq
  have hb2 : 2 ≤ b := by
    by_contra hlt
    have hpow := Nat.pow_le_pow_right hp.pos (by omega : b ≤ 1)
    rw [pow_one, ← hb] at hpow; omega
  obtain ⟨T, hT_norm, -, hTA, hT_card⟩ := hP.exists_normal_between_card_eq_pow
    (M := ⊥) (N := A) bot_le (a := 0) (b := b) (k := b - 2) (by simp) hb (Nat.zero_le _)
    (by omega)
  refine ⟨T, hT_norm, hTA, ?_⟩
  have hmul := (T.subgroupOf A).card_mul_index
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hTA).toEquiv, hT_card, hb,
    show p ^ b = p ^ (b - 2) * p ^ 2 by rw [← pow_add, Nat.sub_add_cancel hb2]] at hmul
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hmul

private lemma le_and_index_centralizerMod_le_prime {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) {T A : Subgroup P} [T.Normal] [A.Normal]
    (hidx : (T.subgroupOf A).index = p ^ 2) :
    A ≤ Subgroup.centralizerMod A T ∧ (Subgroup.centralizerMod A T).index ≤ p := by
  have hp : p.Prime := Fact.out
  let q := QuotientGroup.mk' T
  let Abar := A.map q
  have : Abar.Normal := Subgroup.Normal.map ‹_› q (QuotientGroup.mk'_surjective T)
  have hAbar_card : Nat.card ↥Abar = p ^ 2 :=
    (Nat.card_congr (quotientSubgroupOfEquivMapMk' T A).symm.toEquiv).trans
      ((T.subgroupOf A).index_eq_card.symm.trans hidx)
  have : IsMulCommutative ↥Abar := IsPGroup.isMulCommutative_of_card_eq_prime_sq hAbar_card
  have hle : A ≤ Subgroup.centralizerMod A T := fun a ha ↦
    Subgroup.mem_centralizerMod_iff.mpr fun b hb ↦ (QuotientGroup.eq_one_iff _).mp <| by
      change q ⁅a, b⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact congrArg Subtype.val
        (mul_comm' (⟨q a, Subgroup.mem_map_of_mem q ha⟩ : ↥Abar)
          ⟨q b, Subgroup.mem_map_of_mem q hb⟩)
  let Cbar := Subgroup.centralizer (Abar : Set (P ⧸ T))
  have hker : (MulAut.conjNormal (G := P ⧸ T) (H := Abar)).ker = Cbar := by
    ext x; simp [Cbar, MulEquiv.ext_iff, Subtype.ext_iff, Subgroup.mem_centralizer_iff,
      eq_mul_inv_iff_mul_eq, eq_comm]
  have hdvd_aut : Cbar.index ∣ Nat.card (MulAut Abar) := by
    rw [← hker, Subgroup.index_ker]; exact Subgroup.card_subgroup_dvd_card _
  obtain ⟨r, hr⟩ := ((hP.to_quotient T).to_quotient Cbar).exists_card_eq
  rw [← Subgroup.index_eq_card] at hr
  have hr_le : r ≤ 1 := by
    by_contra hr2
    exact not_prime_sq_dvd_natCard_mulAut_of_card_eq_prime_sq hAbar_card
      (dvd_trans (Nat.pow_dvd_pow p (by omega : 2 ≤ r)) (hr ▸ hdvd_aut))
  refine ⟨hle, ?_⟩
  rw [Subgroup.centralizerMod_def,
    Cbar.index_comap_of_surjective (QuotientGroup.mk'_surjective T), hr]
  exact (Nat.pow_le_pow_right hp.pos hr_le).trans_eq (pow_one p)

private lemma not_isMaximalClassPGroup_of_le_centralizerMod {P : Type*} [Group P]
    {T A R : Subgroup P} [T.Normal] [A.Normal] (hTA : T ≤ A) (hAR : A ≤ R)
    (hidx : (T.subgroupOf A).index = p ^ 2) (hrel : A.relIndex R = p)
    (hRC : R ≤ Subgroup.centralizerMod A T) :
    ¬ IsMaximalClassPGroup p R := by
  have hp : p.Prime := Fact.out
  let q := QuotientGroup.mk' T
  let Abar := A.map q
  let Rbar := R.map q
  have hAbar_card : Nat.card ↥Abar = p ^ 2 :=
    (Nat.card_congr (quotientSubgroupOfEquivMapMk' T A).symm.toEquiv).trans
      ((T.subgroupOf A).index_eq_card.symm.trans hidx)
  have hrel_bar : Abar.relIndex Rbar = p := by
    have hsub_eq : A.subgroupOf R = Abar.comap (q.comp R.subtype) := by
      ext ⟨x, _⟩; change x ∈ A ↔ q x ∈ Abar; rw [← Subgroup.mem_comap, comap_map_mk'_of_le hTA]
    have hrange : (q.comp R.subtype).range = Rbar := by ext y; simp [Rbar, q]
    let e : ↥(q.comp R.subtype).range ≃* ↥Rbar := MulEquiv.subgroupCongr hrange
    have hcomap_r : Abar.comap (q.comp R.subtype) =
        ((Abar.subgroupOf Rbar).comap e.toMonoidHom).comap (q.comp R.subtype).rangeRestrict := by
      ext x; rfl
    rw [Subgroup.relIndex, ← hrel, Subgroup.relIndex, hsub_eq, hcomap_r,
      Subgroup.index_comap_of_surjective _ (q.comp R.subtype).rangeRestrict_surjective,
      Subgroup.index_comap_of_surjective _ e.surjective]
  have hRbar_card : Nat.card ↥Rbar = p ^ 3 := by
    have hmul := Subgroup.relIndex_mul_card (H := Abar) (K := Rbar)
    rw [inf_of_le_left (Subgroup.map_mono hAR), hrel_bar, hAbar_card] at hmul
    exact hmul.symm.trans (by ring)
  have hAbar_cent : Abar.subgroupOf Rbar ≤ Subgroup.center ↥Rbar := fun ⟨_, _⟩ hyA ↦
    Subgroup.mem_center_iff.mpr fun ⟨_, hzR⟩ ↦ Subtype.ext <| by
      obtain ⟨a, haA, rfl⟩ := Subgroup.mem_map.mp hyA
      obtain ⟨r, hrR, rfl⟩ := Subgroup.mem_map.mp hzR
      have h1 : q ⁅r, a⁆ = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_centralizerMod_iff.mp (hRC hrR) a haA)
      rwa [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h1
  have : IsCyclic (↥Rbar ⧸ Abar.subgroupOf Rbar) :=
    isCyclic_of_prime_card ((Abar.subgroupOf Rbar).index_eq_card.symm.trans hrel_bar)
  have : IsMulCommutative ↥Rbar :=
    (QuotientGroup.mk' (Abar.subgroupOf Rbar)).isMulCommutative_of_isCyclic_of_ker_le_center
      (by rwa [QuotientGroup.ker_mk'])
  let f : ↥R →* ↥Rbar :=
    { toFun := fun x ↦ ⟨q x.1, Subgroup.mem_map_of_mem q x.2⟩
      map_one' := Subtype.ext (map_one q)
      map_mul' := fun x y ↦ Subtype.ext (map_mul q x.1 y.1) }
  have hf_surj : Function.Surjective f := fun ⟨_, hy⟩ ↦ by
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy; exact ⟨⟨x, hx⟩, rfl⟩
  intro hmax
  have hdvd : f.ker.index ∣ (commutator ↥R).index :=
    Subgroup.index_dvd_of_le (Group.Abelianization.commutator_le_ker f)
  rw [Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective f hf_surj, Subgroup.card_top,
    hRbar_card, hmax.index_commutator] at hdvd
  have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd; omega

end SharedHelpers

/-! ### Normalizer and Overgroup Criteria -/

section NormalizerAndOvergroups

variable {p : ℕ} [Fact p.Prime]

private lemma isMaximalClassPGroup_of_normalizer_aux :
    ∀ (c : ℕ) {G : Type*} [Group G] [Finite G],
      Nat.card G = c → IsPGroup p G → ∀ H : Subgroup G,
        IsMaximalClassPGroup p (Subgroup.normalizer (H : Set G)) →
        IsMaximalClassPGroup p G := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro G _ _ rfl hG H hN
    have hp : p.Prime := Fact.out
    have : Group.IsNilpotent G := hG.isNilpotent
    let N := Subgroup.normalizer (H : Set G)
    by_cases hN_top : N = ⊤
    · exact hN.of_mulEquiv ((MulEquiv.subgroupCongr hN_top).trans Subgroup.topEquiv)
    · have hN_lt : N < ⊤ := lt_top_iff_ne_top.mpr hN_top
      obtain ⟨g, hg_norm, hg_not⟩ :=
        IsConcreteLE.exists_of_lt (Group.normalizerCondition_of_isNilpotent N hN_lt)
      let H' : Subgroup ↥N := H.subgroupOf N
      have : H'.Normal := Subgroup.normal_in_normalizer
      have hH'_not_char : ¬ H'.Characteristic := fun hchar ↦ by
        let φ : MulAut ↥N :=
          { toFun := fun x ↦ ⟨g * x.1 * g⁻¹, (Subgroup.mem_normalizer_iff.mp hg_norm x.1).mp x.2⟩
            invFun := fun x ↦ ⟨g⁻¹ * x.1 * g, by
              simpa [mul_assoc] using
                (Subgroup.mem_normalizer_iff.mp (inv_mem hg_norm) x.1).mp x.2⟩
            left_inv := fun x ↦ Subtype.ext (by group)
            right_inv := fun x ↦ Subtype.ext (by group)
            map_mul' := fun x y ↦ Subtype.ext (by simp [mul_assoc]) }
        refine hg_not (Subgroup.mem_normalizer_iff.mpr fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩)
        · have hmem : φ ⟨x, Subgroup.le_normalizer hx⟩ ∈ H'.comap φ.symm.toMonoidHom := by
            rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]; exact hx
          rwa [hchar.fixed φ.symm] at hmem
        · have hxN : x ∈ N := by
            simpa [mul_assoc] using (Subgroup.mem_normalizer_iff.mp (inv_mem hg_norm)
              (g * x * g⁻¹)).mp (Subgroup.le_normalizer hx)
          exact (hchar.fixed φ).le (Subgroup.mem_comap.mpr (show φ ⟨x, hxN⟩ ∈ H' from hx))
      obtain ⟨m, hm3, hN_card, -⟩ := isMaximalClassPGroup_iff.mp hN
      obtain ⟨i, hi⟩ := (hN.isPGroup.to_quotient H').exists_card_eq
      rw [← Subgroup.index_eq_card] at hi
      have him : i ≤ m := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
        (hi ▸ hN_card ▸ Subgroup.index_dvd_card H')
      have hi1 : i = 1 := by
        rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
        · rw [pow_zero] at hi
          exact absurd (Subgroup.index_eq_one.mp hi ▸ Subgroup.topCharacteristic) hH'_not_char
        · by_contra hne1
          have heq := hN.eq_lowerCentralSeries_of_normal_index_eq_pow hN_card (by omega) him hi
          exact hH'_not_char (heq ▸ (central_and_derived_series_basics (i - 1) ⊥).2.1)
      have hH'_idx : H'.index = p := by simpa [hi1] using hi
      have hH_card : Nat.card ↥H = p ^ (m - 1) := by
        have hmul := H'.card_mul_index
        rw [hH'_idx, hN_card, Nat.card_congr (Subgroup.subgroupOfEquivOfLe
          (Subgroup.le_normalizer (H := H))).toEquiv,
          show p ^ m = p ^ (m - 1) * p by rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at hmul
        exact Nat.eq_of_mul_eq_mul_right hp.pos hmul
      have hG_nonab : ¬ IsMulCommutative G := fun _ ↦ hN.not_isMulCommutative inferInstance
      rcases eq_or_lt_of_le hm3 with rfl | hm4
      · have hH_sq : Nat.card ↥H = p ^ 2 := hH_card
        have : IsMulCommutative ↥H := IsPGroup.isMulCommutative_of_card_eq_prime_sq hH_sq
        have hCH : Subgroup.centralizer (H : Set G) = H := by
          by_contra hne
          have hlt := lt_of_le_of_ne (Subgroup.le_centralizer H) (Ne.symm hne)
          have hC_le_N : Subgroup.centralizer (H : Set G) ≤ N :=
            (centralizer_normalizer_basics H).2.1
          obtain ⟨a, ha⟩ := Subgroup.card_dvd_of_le hlt.le
          obtain ⟨b, hb⟩ := Subgroup.card_dvd_of_le hC_le_N
          have hab : a * b = p := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥H)) <| by
            calc Nat.card ↥H * (a * b) = Nat.card ↥H * a * b := (mul_assoc _ _ _).symm
              _ = Nat.card ↥N := by rw [← ha, ← hb]
              _ = Nat.card ↥H * p := by rw [hN_card, hH_sq]; ring
          have ha1 : a ≠ 1 := fun h1 ↦
            hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le (by simp [ha, h1]))
          have hb1 : b = 1 := by
            rcases hp.eq_one_or_self_of_dvd a ⟨b, hab.symm⟩ with h1 | hp'
            · exact absurd h1 ha1
            · rw [hp'] at hab; exact Nat.eq_of_mul_eq_mul_left hp.pos (hab.trans (mul_one p).symm)
          have hCN : Subgroup.centralizer (H : Set G) = N :=
            Subgroup.eq_of_le_of_card_ge hC_le_N (by simp [hb, hb1])
          have hH'_cent : H' ≤ Subgroup.center ↥N := fun x hx ↦
            Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext
              (Subgroup.mem_centralizer_iff.mp (hCN.symm ▸ y.2) x.1 hx).symm
          have hle_card := Subgroup.card_le_of_le hH'_cent
          rw [hN.natCard_center, Nat.card_congr (Subgroup.subgroupOfEquivOfLe
            (Subgroup.le_normalizer (H := H))).toEquiv, hH_sq] at hle_card
          have : p < p ^ 2 := by simpa using Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 2)
          omega
        exact hG.isMaximalClassPGroup_of_centralizer_eq_self hG_nonab
          (lt_of_le_of_lt Subgroup.le_normalizer hN_lt) hH_sq hCH
      · have hZ_le_N : Subgroup.center G ≤ N :=
          (Subgroup.center_le_centralizer (H : Set G)).trans (centralizer_normalizer_basics H).2.1
        have hZN_le : (Subgroup.center G).subgroupOf N ≤ Subgroup.center ↥N := fun _ hz ↦
          Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext (Subgroup.mem_center_iff.mp hz y.1)
        have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp <| lt_of_lt_of_le
          (by rw [hN_card]; exact Nat.one_lt_pow (by omega) hp.one_lt)
          ((Subgroup.card_le_of_le (le_top : N ≤ ⊤)).trans_eq Subgroup.card_top)
        have hZ_gt1 : 1 < Nat.card ↥(Subgroup.center G) :=
          Finite.one_lt_card_iff_nontrivial.mpr hG.center_nontrivial
        have hZ_dvd : Nat.card ↥(Subgroup.center G) ∣ p := by
          rw [← hN.natCard_center,
            ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ_le_N).toEquiv]
          exact Subgroup.card_dvd_of_le hZN_le
        have hZ_card : Nat.card ↥(Subgroup.center G) = p :=
          (hp.eq_one_or_self_of_dvd _ hZ_dvd).resolve_left hZ_gt1.ne'
        have hZN_eq : (Subgroup.center G).subgroupOf N = Subgroup.center ↥N :=
          Subgroup.eq_of_le_of_card_ge hZN_le (by
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ_le_N).toEquiv, hZ_card,
              hN.natCard_center])
        have hZN_le_H' : Subgroup.center ↥N ≤ H' := by
          have hZ_lcs : Subgroup.center ↥N = (⊤ : Subgroup ↥N).lowerCentralSeries (m - 2) := by
            rw [← Subgroup.upperCentralSeries_one,
              hN.upperCentralSeries_eq_lowerCentralSeries hN_card (by omega),
              show m - 1 - 1 = m - 2 by omega]
          have hlcs_frat : (⊤ : Subgroup ↥N).lowerCentralSeries (m - 2) ≤ frattini ↥N := by
            rw [hN.frattini_eq_commutator, ← Subgroup.top_lowerCentralSeries_one]
            exact (⊤ : Subgroup ↥N).lowerCentralSeries_antitone (by omega)
          exact hZ_lcs.le.trans (hlcs_frat.trans
            (frattini_le_coatom (Subgroup.isCoatom_of_index_prime (hH'_idx ▸ hp))))
        have hZ_le_H : Subgroup.center G ≤ H := fun z hz ↦
          hZN_le_H' (hZN_eq ▸ (show (⟨z, hZ_le_N hz⟩ : ↥N) ∈ (Subgroup.center G).subgroupOf N
            from hz))
        let q := QuotientGroup.mk' (Subgroup.center G)
        let Hbar := H.map q
        have hHbar_comap := comap_map_mk'_of_le hZ_le_H
        have hnorm_eq : Subgroup.normalizer (Hbar : Set (G ⧸ Subgroup.center G)) = N.map q := by
          ext y
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) y
          change q x ∈ Subgroup.normalizer (Hbar : Set _) ↔ x ∈ (N.map q).comap q
          rw [comap_map_mk'_of_le hZ_le_N, Subgroup.mem_normalizer_iff,
            Subgroup.mem_normalizer_iff]
          refine ⟨fun h a ↦ ?_, fun h u ↦ ?_⟩
          · have ha := h (q a)
            rwa [← map_inv, ← map_mul, ← map_mul, ← Subgroup.mem_comap, ← Subgroup.mem_comap,
              hHbar_comap] at ha
          · obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) u
            change q a ∈ Hbar ↔ q (x * a * x⁻¹) ∈ Hbar
            rw [← Subgroup.mem_comap, ← Subgroup.mem_comap, hHbar_comap]; exact h a
        let eN : (↥N ⧸ Subgroup.center ↥N) ≃* ↥(N.map q) :=
          (QuotientGroup.quotientMulEquivOfEq hZN_eq.symm).trans
            (quotientSubgroupOfEquivMapMk' (Subgroup.center G) N)
        have hnorm_max := ((hN.quotient_center hN_card hm4).of_mulEquiv eN).of_mulEquiv
          (MulEquiv.subgroupCongr hnorm_eq.symm)
        have hQ_lt : Nat.card (G ⧸ Subgroup.center G) < Nat.card G := by
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
          rw [hZ_card] at hmul; nlinarith [Nat.card_pos (α := G ⧸ Subgroup.center G), hp.one_lt]
        exact isMaximalClassPGroup_of_quotient_center hZ_card
          (ih _ hQ_lt rfl (hG.to_quotient _) Hbar hnorm_max)

/-- If a finite $p$-group $G$ contains a subgroup $H$ whose normalizer $N_G(H)$ is of maximal
class, then $G$ is of maximal class. -/
theorem isMaximalClassPGroup_of_normalizer {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    {H : Subgroup G} (hN : IsMaximalClassPGroup p (Subgroup.normalizer (H : Set G))) :
    IsMaximalClassPGroup p G :=
  isMaximalClassPGroup_of_normalizer_aux (Nat.card G) rfl hG H hN

private lemma subgroup_eq_of_isCyclic_of_natCard_eq {Z : Type*} [Group Z] [Finite Z] [IsCyclic Z]
    {A B : Subgroup Z} {m : ℕ} (hm : 0 < m) (hA : Nat.card ↥A = m) (hB : Nat.card ↥B = m) :
    A = B := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Z)
  have hord : orderOf g = Nat.card Z := orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨d, hd⟩ : m ∣ orderOf g := hord ▸ hA ▸ Subgroup.card_subgroup_dvd_card A
  have hd_pos : 0 < d := by have := orderOf_pos g; nlinarith
  let H₀ : Subgroup Z := Subgroup.zpowers (g ^ d)
  have hH0_card : Nat.card ↥H₀ = m := by
    rw [Nat.card_zpowers, orderOf_pow, hd, Nat.gcd_eq_right ⟨m, by rw [mul_comm]⟩,
      Nat.mul_div_cancel _ hd_pos]
  have hle_H0 : ∀ K : Subgroup Z, Nat.card ↥K = m → K ≤ H₀ := fun K hK u hu ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    have hpow1 : (g ^ k) ^ m = 1 :=
      congrArg Subtype.val (hK ▸ pow_card_eq_one' : (⟨g ^ k, hu⟩ : ↥K) ^ m = 1)
    have hdvd_z : ((orderOf g : ℕ) : ℤ) ∣ k * (m : ℤ) :=
      orderOf_dvd_iff_zpow_eq_one.mpr (by rw [zpow_mul, zpow_natCast, hpow1])
    rw [hd, Nat.cast_mul, mul_comm k (m : ℤ)] at hdvd_z
    obtain ⟨t, ht⟩ := Int.dvd_of_mul_dvd_mul_left (by positivity : (m : ℤ) ≠ 0) hdvd_z
    exact Subgroup.mem_zpowers_iff.mpr ⟨t, by rw [← zpow_natCast, ← zpow_mul, ← ht]⟩
  exact (Subgroup.eq_of_le_of_card_ge (hle_H0 A hA) (by rw [hH0_card, hA])).trans
    (Subgroup.eq_of_le_of_card_ge (hle_H0 B hB) (by rw [hH0_card, hB])).symm

/-- Let $G$ be a finite $p$-group and $N \trianglelefteq G$ a normal subgroup of order $> p$ such
that $G / N$ has order $> p$ and cyclic center $Z(G / N)$. If $R \le G$ contains $N$ and $R / N$
is normal of order $p$ in $G / N$, then $R$ is not of maximal class. -/
theorem not_isMaximalClassPGroup_of_cyclic_center_quotient {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {N : Subgroup G} [N.Normal] (hN_card : p < Nat.card ↥N)
    (hGN_card : p < Nat.card (G ⧸ N)) (hZ_cyc : IsCyclic (Subgroup.center (G ⧸ N)))
    {R : Subgroup G} (hNR : N ≤ R) (hR_norm : (R.map (QuotientGroup.mk' N)).Normal)
    (hR_card : Nat.card ↥(R.map (QuotientGroup.mk' N)) = p) :
    ¬ IsMaximalClassPGroup p R := by
  have hp : p.Prime := Fact.out
  obtain ⟨T, _, hTN, hTN_idx⟩ := exists_normal_le_index_sq hG hN_card
  obtain ⟨hNC, hC_idx⟩ := le_and_index_centralizerMod_le_prime hG hTN_idx
  let q := QuotientGroup.mk' N
  let Rbar := R.map q
  let Cbar := (Subgroup.centralizerMod N T).map q
  have hQ_p : IsPGroup p (G ⧸ N) := hG.to_quotient N
  have hRbar_cent : Rbar ≤ Subgroup.center (G ⧸ N) :=
    le_center_of_normal_card_eq_prime hQ_p hR_card
  have hRC : R ≤ Subgroup.centralizerMod N T := by
    by_contra hnot_le
    have hCbar_comap := comap_map_mk'_of_le hNC
    have hnot_bar : ¬ Rbar ≤ Cbar := fun hle ↦ hnot_le fun x hx ↦
      hCbar_comap ▸ Subgroup.mem_comap.mpr (hle (Subgroup.mem_map_of_mem q hx))
    have hCbar_idx : Cbar.index ≤ p := (index_map_mk'_of_le hNC).trans_le hC_idx
    have hCbar_ne_bot : Cbar ≠ ⊥ := fun hbot ↦ by
      rw [hbot, Subgroup.index_bot] at hCbar_idx; omega
    have : Cbar.Normal := Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective N)
    obtain ⟨Z₀, hZ0_le, -, hZ0_card⟩ := hQ_p.exists_le_inf_center_card_eq_prime hCbar_ne_bot
    let Z := Subgroup.center (G ⧸ N)
    have hRZ_card : Nat.card ↥(Rbar.subgroupOf Z) = p :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRbar_cent).toEquiv).trans hR_card
    have hZ0Z_card : Nat.card ↥(Z₀.subgroupOf Z) = p :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hZ0_le.trans inf_le_right)).toEquiv).trans
        hZ0_card
    have hsub_eq := subgroup_eq_of_isCyclic_of_natCard_eq hp.pos hRZ_card hZ0Z_card
    exact hnot_bar fun y hy ↦ (hZ0_le.trans inf_le_left)
      (hsub_eq ▸ hy : (⟨y, hRbar_cent hy⟩ : ↥Z) ∈ Z₀.subgroupOf Z)
  have hrel : N.relIndex R = p := by
    have hrel_ker := Subgroup.relIndex_ker q (K := R)
    rwa [QuotientGroup.ker_mk', hR_card] at hrel_ker
  exact not_isMaximalClassPGroup_of_le_centralizerMod hTN hNR hTN_idx hrel hRC

/-- Let $G$ be a finite $p$-group and $A < G$ a proper subgroup of order $> p$. If every subgroup
$F \le G$ containing $A$ with $[F : A] = p$ is of maximal class, then $G$ is of maximal class. -/
theorem isMaximalClassPGroup_of_relIndex_prime_subgroups {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {A : Subgroup G} (hA_lt : A < ⊤) (hA_card : p < Nat.card ↥A)
    (hall : ∀ F : Subgroup G, A ≤ F → A.relIndex F = p → IsMaximalClassPGroup p F) :
    IsMaximalClassPGroup p G := by
  have hp : p.Prime := Fact.out
  have : Group.IsNilpotent G := hG.isNilpotent
  let N := Subgroup.normalizer (A : Set G)
  have hA_lt_N : A < N := Group.normalizerCondition_of_isNilpotent A hA_lt
  let A' : Subgroup ↥N := A.subgroupOf N
  have : A'.Normal := Subgroup.normal_in_normalizer
  have hPN : IsPGroup p ↥N := hG.to_subgroup N
  obtain ⟨r, hr⟩ := (hPN.to_quotient A').exists_card_eq
  rw [← Subgroup.index_eq_card] at hr
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    rw [show r = 0 by omega, pow_zero] at hr
    have htop : A' = ⊤ := Subgroup.index_eq_one.mp hr
    exact hA_lt_N.not_ge fun x hx ↦ (htop ▸ Subgroup.mem_top (⟨x, hx⟩ : ↥N) : (⟨x, hx⟩ : ↥N) ∈ A')
  rcases eq_or_lt_of_le hr_pos with hr1 | hr2
  · exact isMaximalClassPGroup_of_normalizer hG
      (hall N Subgroup.le_normalizer (by simpa [Subgroup.relIndex, ← hr1] using hr))
  · have hA'_card_eq : Nat.card ↥A' = Nat.card ↥A :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.le_normalizer (H := A))).toEquiv
    obtain ⟨D', _, hDA', hDA'_idx⟩ := exists_normal_le_index_sq hPN (hA'_card_eq.symm ▸ hA_card)
    obtain ⟨hA'C', hC'_idx⟩ := le_and_index_centralizerMod_le_prime hPN hDA'_idx
    have hA'_lt_C' : A' < Subgroup.centralizerMod A' D' := lt_of_le_of_ne hA'C' fun heq ↦ by
      have hidx_le : A'.index ≤ p := heq.symm ▸ hC'_idx
      rw [hr] at hidx_le
      have hp2 : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr2
      have : p < p ^ 2 := by simpa using Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 2)
      omega
    obtain ⟨F', -, hA'F', hF'C', hF'_card, -⟩ := hPN.exists_normal_step_of_lt hA'_lt_C'
    have hrel_F' : A'.relIndex F' = p := by
      have hmul := Subgroup.relIndex_mul_card (H := A') (K := F')
      rw [inf_of_le_left hA'F', hF'_card] at hmul
      exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul
    let F : Subgroup G := F'.map N.subtype
    let eF : ↥F' ≃* ↥F := Subgroup.equivMapOfInjective F' N.subtype N.subtype_injective
    have hAF : A ≤ F := fun a ha ↦
      Subgroup.mem_map.mpr ⟨⟨a, Subgroup.le_normalizer ha⟩, hA'F' ha, rfl⟩
    have hrel_F : A.relIndex F = p := by
      have hmul := Subgroup.relIndex_mul_card (H := A) (K := F)
      rw [inf_of_le_left hAF, ← Nat.card_congr eF.toEquiv, hF'_card, hA'_card_eq] at hmul
      exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul
    exact absurd ((hall F hAF hrel_F).of_mulEquiv eF.symm)
      (not_isMaximalClassPGroup_of_le_centralizerMod hDA' hA'F' hDA'_idx hrel_F' hF'C')

private lemma exists_subgroup_le_natCard_eq_pow_mul {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) (H : Subgroup G) :
    ∀ j : ℕ, p ^ j ≤ H.index → ∃ L : Subgroup G, H ≤ L ∧ Nat.card ↥L = p ^ j * Nat.card ↥H := by
  have hp : p.Prime := Fact.out
  have : Group.IsNilpotent G := hG.isNilpotent
  intro j
  induction j with
  | zero => exact fun _ ↦ ⟨H, le_rfl, by simp⟩
  | succ j ih =>
    intro hj
    have hj_lt : p ^ j < p ^ (j + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self j)
    obtain ⟨L, hHL, hL_card⟩ := ih (hj_lt.le.trans hj)
    have hL_lt : L < ⊤ := lt_top_of_card_lt <|
      calc Nat.card ↥L = p ^ j * Nat.card ↥H := hL_card
        _ < p ^ (j + 1) * Nat.card ↥H := Nat.mul_lt_mul_of_pos_right hj_lt Nat.card_pos
        _ ≤ H.index * Nat.card ↥H := Nat.mul_le_mul_right _ hj
        _ = Nat.card G := by rw [mul_comm, H.card_mul_index]
    let NL := Subgroup.normalizer (L : Set G)
    have hL_lt_NL : L < NL := Group.normalizerCondition_of_isNilpotent L hL_lt
    let L' : Subgroup ↥NL := L.subgroupOf NL
    have : L'.Normal := Subgroup.normal_in_normalizer
    have hL'_lt_top : L' < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hL_lt_NL.not_ge fun x hx ↦
      (htop ▸ Subgroup.mem_top (⟨x, hx⟩ : ↥NL) : (⟨x, hx⟩ : ↥NL) ∈ L')
    obtain ⟨K', -, hL'K', -, hK'_card, -⟩ :=
      (hG.to_subgroup NL).exists_normal_step_of_lt hL'_lt_top
    let K : Subgroup G := K'.map NL.subtype
    have hLK : L ≤ K := fun x hx ↦
      Subgroup.mem_map.mpr ⟨⟨x, Subgroup.le_normalizer hx⟩, hL'K' hx, rfl⟩
    refine ⟨K, hHL.trans hLK, ?_⟩
    rw [← Nat.card_congr
        (Subgroup.equivMapOfInjective K' NL.subtype NL.subtype_injective).toEquiv,
      hK'_card, Nat.card_congr
        (Subgroup.subgroupOfEquivOfLe (Subgroup.le_normalizer (H := L))).toEquiv,
      hL_card, pow_succ', mul_assoc]

/-- Let $G$ be a finite $p$-group, $k > 1$, and $H \le G$ a subgroup of index $> p^k$. If every
subgroup $F \le G$ containing $H$ of order $p^k |H|$ is of maximal class, then $G$ is of maximal
class. -/
theorem isMaximalClassPGroup_of_card_mul_pow_subgroups {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {H : Subgroup G} {k : ℕ} (hk : 1 < k) (hH_idx : p ^ k < H.index)
    (hall : ∀ F : Subgroup G, H ≤ F → Nat.card ↥F = p ^ k * Nat.card ↥H →
      IsMaximalClassPGroup p F) :
    IsMaximalClassPGroup p G := by
  have hp : p.Prime := Fact.out
  obtain ⟨M, hHM, hM_card⟩ := exists_subgroup_le_natCard_eq_pow_mul hG H (k - 1)
    ((Nat.pow_le_pow_right hp.pos (by omega : k - 1 ≤ k)).trans hH_idx.le)
  have hM_lt : M < ⊤ := lt_top_of_card_lt <|
    calc Nat.card ↥M = p ^ (k - 1) * Nat.card ↥H := hM_card
      _ < p ^ k * Nat.card ↥H :=
          Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt (by omega)) Nat.card_pos
      _ < H.index * Nat.card ↥H := Nat.mul_lt_mul_of_pos_right hH_idx Nat.card_pos
      _ = Nat.card G := by rw [mul_comm, H.card_mul_index]
  have hM_ge_p : p ≤ Nat.card ↥M := by
    rw [hM_card]
    exact (by simp : p = p ^ 1 * 1).trans_le
      (Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos (by omega)) Nat.card_pos)
  rcases eq_or_lt_of_le hM_ge_p with hM_eq_p | hM_gt_p
  · obtain ⟨F, hHF, hF_card⟩ := exists_subgroup_le_natCard_eq_pow_mul hG H k hH_idx.le
    have hF_sq : Nat.card ↥F = p ^ 2 := by
      have hp_mul : p * Nat.card ↥M = p ^ k * Nat.card ↥H := by
        rw [hM_card, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hF_card, ← hp_mul, ← hM_eq_p, sq]
    have := (hall F hHF hF_card).three_le_of_natCard_eq_pow hF_sq; omega
  · refine isMaximalClassPGroup_of_relIndex_prime_subgroups hG hM_lt hM_gt_p fun F hMF hrel ↦ ?_
    have hmul := Subgroup.relIndex_mul_card (H := M) (K := F)
    rw [inf_of_le_left hMF, hrel, hM_card, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel (by omega)] at hmul
    exact hall F (hHM.trans hMF) hmul.symm

end NormalizerAndOvergroups

/-! ### Exponent of Prime-Cube Quotients for Odd Primes -/

section QuotientExponent

private lemma exponent_mulEquiv_congr {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    Monoid.exponent A = Monoid.exponent B :=
  Nat.dvd_antisymm
    (Monoid.exponent_dvd_of_forall_pow_eq_one fun a ↦ e.injective
      (by rw [map_pow, Monoid.pow_exponent_eq_one, map_one]))
    (Monoid.exponent_dvd_of_forall_pow_eq_one fun b ↦ e.symm.injective
      (by rw [map_pow, Monoid.pow_exponent_eq_one, map_one]))

private lemma mul_pow_eq_of_commutator_le_center {Q : Type*} [Group Q]
    (hc : commutator Q ≤ Subgroup.center Q) (a b : Q) (j : ℕ) :
    (a * b) ^ j = ⁅b, a⁆ ^ j.choose 2 * a ^ j * b ^ j := by
  let z := ⁅b, a⁆
  have hz : z ∈ Subgroup.center Q :=
    hc (_root_.commutator_def Q ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top b) (Subgroup.mem_top a))
  induction j with
  | zero => simp
  | succ j ih =>
    have hbj_a : b ^ j * a = z ^ j * a * b ^ j := by
      rw [← commutatorElement_pow_left_of_commutator_le_center hc b a j]
      simp [commutatorElement_def, mul_assoc]
    have hzj_comm : a ^ j * z ^ j = z ^ j * a ^ j :=
      Commute.pow_right (Subgroup.mem_center_iff.mp hz (a ^ j)) j
    rw [pow_succ, ih, Nat.choose_succ_succ j 1, Nat.choose_one_right, add_comm j (j.choose 2),
      pow_add]
    calc z ^ j.choose 2 * a ^ j * b ^ j * (a * b)
        = z ^ j.choose 2 * a ^ j * (b ^ j * a) * b := by group
      _ = z ^ j.choose 2 * (a ^ j * z ^ j) * a * (b ^ j * b) := by rw [hbj_a]; group
      _ = z ^ j.choose 2 * z ^ j * (a ^ j * a) * (b ^ j * b) := by rw [hzj_comm]; group
      _ = z ^ j.choose 2 * z ^ j * a ^ (j + 1) * b ^ (j + 1) := by rw [← pow_succ, ← pow_succ]

private lemma exponent_quotient_center_eq_prime_of_order_four {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {H : Type*} [Group H] (hH : IsMaximalClassPGroup p H) (hH_card : Nat.card H = p ^ 4) :
    Monoid.exponent (H ⧸ Subgroup.center H) = p := by
  have hp_prime : p.Prime := Fact.out
  have : Finite H := hH.finite
  have : Group.IsNilpotent H := hH.isNilpotent
  let Q := H ⧸ Subgroup.center H
  have hQ : IsMaximalClassPGroup p Q := hH.quotient_center hH_card le_rfl
  have hQ_card : Nat.card Q = p ^ 3 := hH.natCard_quotient_center hH_card
  obtain ⟨hQP, hQ_frat, hQ_commZ, -⟩ := isExtraspecialPGroup_iff.mp
    ((isMaximalClassPGroup_iff_isExtraspecialPGroup_of_natCard_eq_prime_cube hQ_card).mp hQ)
  have hpow_p2 : ∀ q : Q, q ^ p ^ 2 = 1 := fun q ↦ by
    rw [sq, pow_mul]
    exact hQP.pow_prime_eq_one_of_mem_center hQ_frat hQ_commZ
      (hQP.pow_prime_mem_center hQ_frat hQ_commZ q)
  have hall_pow_p : ∀ q : Q, q ^ p = 1 := by
    by_contra! hex
    obtain ⟨a, hap⟩ := hex
    have hidx_zpow : ∀ u : Q, u ^ p ≠ 1 → (Subgroup.zpowers u).index = p := fun u hup ↦ by
      obtain ⟨r, hr_le, hr⟩ :=
        (Nat.dvd_prime_pow hp_prime).mp (orderOf_dvd_of_pow_eq_one (hpow_p2 u))
      have hord : orderOf u = p ^ 2 := by
        rcases eq_or_lt_of_le hr_le with rfl | hlt
        · exact hr
        · interval_cases r
          · have hu1 : u = 1 := orderOf_eq_one_iff.mp (by simpa using hr)
            exact absurd (by rw [hu1, one_pow]) hup
          · exact absurd (by rw [← pow_one p, ← hr]; exact pow_orderOf_eq_one u) hup
      have hmul := (Subgroup.zpowers u).card_mul_index
      rw [Nat.card_zpowers, hord, hQ_card, show p ^ 3 = p ^ 2 * p by ring] at hmul
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp_prime.pos 2) hmul
    let A : Subgroup Q := Subgroup.zpowers a
    have hA_idx : A.index = p := hidx_zpow a hap
    have hA_ne_top : A ≠ ⊤ := (Subgroup.isCoatom_of_index_prime (hA_idx ▸ hp_prime)).ne_top
    obtain ⟨b, hb_not⟩ : ∃ b : Q, b ∉ A := by
      by_contra! hall; exact hA_ne_top (eq_top_iff.mpr fun q _ ↦ hall q)
    have hab_pow : (a * b) ^ p = a ^ p * b ^ p := by
      rw [mul_pow_eq_of_commutator_le_center hQ_commZ.le a b p]
      obtain ⟨t, ht⟩ := hp_prime.dvd_choose_self (by decide : 2 ≠ 0) hp
      rw [ht, pow_mul, hQP.commutatorElement_pow_prime_eq_one hQ_frat hQ_commZ, one_pow, one_mul]
    obtain ⟨c, hc_not, hcp⟩ : ∃ c : Q, c ∉ A ∧ c ^ p ≠ 1 := by
      by_cases hbp : b ^ p = 1
      · refine ⟨a * b, fun hmem ↦ hb_not ?_, by rw [hab_pow, hbp, mul_one]; exact hap⟩
        simpa using mul_mem (inv_mem (Subgroup.mem_zpowers a)) hmem
      · exact ⟨b, hb_not, hbp⟩
    let C₂ : Subgroup Q := Subgroup.zpowers c
    have hC2_idx : C₂.index = p := hidx_zpow c hcp
    let π := QuotientGroup.mk' (Subgroup.center H)
    have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective _
    let M₁ := A.comap π
    let M₂ := C₂.comap π
    have hM_ab : ∀ u : Q, IsMulCommutative ↥((Subgroup.zpowers u).comap π) := fun u ↦ by
      let U := Subgroup.zpowers u
      let M := U.comap π
      let f : ↥M →* ↥U :=
        { toFun := fun x ↦ ⟨π x.1, x.2⟩
          map_one' := Subtype.ext (map_one π)
          map_mul' := fun x y ↦ Subtype.ext (map_mul π x.1 y.1) }
      have hf_ker : f.ker ≤ Subgroup.center ↥M := fun x hx ↦
        Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext <|
          Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff x.1).mp (congrArg Subtype.val hx))
            y.1
      have : IsCyclic (↥M ⧸ f.ker) :=
        isCyclic_of_surjective _ (QuotientGroup.quotientKerEquivRange f).symm.surjective
      exact (QuotientGroup.mk' f.ker).isMulCommutative_of_isCyclic_of_ker_le_center
        (by rwa [QuotientGroup.ker_mk'])
    have : IsMulCommutative ↥M₁ := hM_ab a
    have : IsMulCommutative ↥M₂ := hM_ab c
    have hM1_idx : M₁.index = p := (A.index_comap_of_surjective hπ_surj).trans hA_idx
    have hM2_idx : M₂.index = p := (C₂.index_comap_of_surjective hπ_surj).trans hC2_idx
    have hM1_coatom : IsCoatom M₁ := Subgroup.isCoatom_of_index_prime (hM1_idx ▸ hp_prime)
    have : M₁.Normal := (hH.isPGroup.normal_and_index_eq_prime_of_isCoatom hM1_coatom).1
    have hnot_M2_le_M1 : ¬ M₂ ≤ M₁ := fun hle ↦ by
      obtain ⟨x, hx⟩ := hπ_surj c
      exact hc_not (hx ▸ hle (show π x ∈ C₂ by rw [hx]; exact Subgroup.mem_zpowers c))
    have hsup_top : M₂ ⊔ M₁ = ⊤ :=
      hM1_coatom.2 _ (lt_of_le_of_ne le_sup_right fun heq ↦ hnot_M2_le_M1 (heq ▸ le_sup_left))
    have hinf_cent : M₁ ⊓ M₂ ≤ Subgroup.center H := fun x ⟨hx1, hx2⟩ ↦
      Subgroup.mem_center_iff.mpr fun g ↦ by
        have hg : g ∈ M₂ ⊔ M₁ := hsup_top.symm ▸ Subgroup.mem_top g
        rw [sup_comm, ← SetLike.mem_coe, Subgroup.normal_mul] at hg
        obtain ⟨u, hu1, v, hv2, rfl⟩ := Set.mem_mul.mp hg
        have hux : u * x = x * u := congrArg Subtype.val (mul_comm' (⟨u, hu1⟩ : ↥M₁) ⟨x, hx1⟩)
        have hvx : v * x = x * v := congrArg Subtype.val (mul_comm' (⟨v, hv2⟩ : ↥M₂) ⟨x, hx2⟩)
        calc u * v * x = u * (v * x) := mul_assoc _ _ _
          _ = u * (x * v) := by rw [hvx]
          _ = (u * x) * v := (mul_assoc _ _ _).symm
          _ = (x * u) * v := by rw [hux]
          _ = x * (u * v) := mul_assoc _ _ _
    have hM2_card : Nat.card ↥M₂ = p ^ 3 := by
      have hmul := M₂.card_mul_index
      rw [hM2_idx, hH_card, show p ^ 4 = p ^ 3 * p by ring] at hmul
      exact Nat.eq_of_mul_eq_mul_right hp_prime.pos hmul
    have hquot_inf : Nat.card (↥M₂ ⧸ M₁.subgroupOf M₂) = p := by
      rw [Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalQuotient M₂ M₁).toEquiv,
        ← Subgroup.index_eq_card, ← Subgroup.relIndex, hsup_top, Subgroup.relIndex_top_right]
      exact hM1_idx
    have hinf_card : Nat.card ↥(M₁ ⊓ M₂) = p ^ 2 := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (M₁.subgroupOf M₂)
      have hsub_eq : M₁.subgroupOf M₂ = (M₁ ⊓ M₂).subgroupOf M₂ := by ext ⟨w, _⟩; simp
      rw [hquot_inf, hsub_eq, Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv,
        hM2_card, show p ^ 3 = p * p ^ 2 by ring] at hmul
      exact Nat.eq_of_mul_eq_mul_left hp_prime.pos hmul.symm
    have hle_Z := Subgroup.card_le_of_le hinf_cent
    rw [hinf_card, hH.natCard_center] at hle_Z
    have : p < p ^ 2 := by simpa using Nat.pow_lt_pow_right hp_prime.one_lt (by decide : 1 < 2)
    omega
  refine (hp_prime.eq_one_or_self_of_dvd _
    (Monoid.exponent_dvd_of_forall_pow_eq_one hall_pow_p)).resolve_left fun h1 ↦ ?_
  have : Nontrivial Q := hQ.nontrivial
  obtain ⟨q, hq⟩ := exists_ne (1 : Q)
  exact hq (by rw [← pow_one q, ← h1, Monoid.pow_exponent_eq_one])

/-- For any odd prime $p > 2$, any maximal-class $p$-group $G$ of order $p^m$ ($m > 3$), and any
normal subgroup $N \trianglelefteq G$ of index $p^3$, the quotient $G / N$ has exponent $p$. -/
theorem exponent_quotient_eq_prime_of_normal_index_cube {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {G : Type*} [Group G] (hG : IsMaximalClassPGroup p G) {m : ℕ} (hm : 3 < m)
    (hcard : Nat.card G = p ^ m) {N : Subgroup G} [N.Normal] (hN_idx : N.index = p ^ 3) :
    Monoid.exponent (G ⧸ N) = p := by
  have hN_eq : N = (⊤ : Subgroup G).lowerCentralSeries 2 :=
    hG.eq_lowerCentralSeries_of_normal_index_eq_pow hcard (by decide) (by omega) hN_idx
  let T := (⊤ : Subgroup G).lowerCentralSeries 3
  have hTN : T ≤ N := hN_eq ▸ (⊤ : Subgroup G).lowerCentralSeries_antitone (by decide)
  let H := G ⧸ T
  have hH : IsMaximalClassPGroup p H :=
    hG.quotient_lowerCentralSeries hcard (by decide) (by omega)
  have hH_card : Nat.card H = p ^ 4 :=
    hG.natCard_quotient_lowerCentralSeries hcard (by decide) (by omega)
  let qT := QuotientGroup.mk' T
  have hN_map : N.map qT = Subgroup.center H := by
    rw [hN_eq, Subgroup.map_lowerCentralSeries,
      Subgroup.map_top_of_surjective qT (QuotientGroup.mk'_surjective T),
      ← show 4 - 1 - 1 = 2 by decide,
      ← hH.upperCentralSeries_eq_lowerCentralSeries hH_card (by decide),
      Subgroup.upperCentralSeries_one]
  let πZ := QuotientGroup.mk' (Subgroup.center H)
  let φ : G ⧸ N →* H ⧸ Subgroup.center H :=
    QuotientGroup.lift N (πZ.comp qT) fun g hg ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, ← hN_map]
      exact Subgroup.mem_map_of_mem qT hg
  have hφ_surj : Function.Surjective φ := fun u ↦ by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ u
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective T y; exact ⟨x, rfl⟩
  have hφ_inj : Function.Injective φ := by
    rw [QuotientGroup.injective_lift_iff]; ext g
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, ← hN_map, ← Subgroup.mem_comap, comap_map_mk'_of_le hTN]
  rw [exponent_mulEquiv_congr (MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)]
  exact exponent_quotient_center_eq_prime_of_order_four hp hH hH_card

/-- Sharpness witness at $p = 2$, $m = 4$: in the maximal-class $2$-group `DihedralGroup 8` of
order $2^4 = 16$, the central quotient has exponent $4 \ne 2$. -/
theorem exponent_quotient_center_dihedralGroup_eight :
    Monoid.exponent (DihedralGroup 8 ⧸ Subgroup.center (DihedralGroup 8)) = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hD : IsMaximalClassPGroup 2 (DihedralGroup 8) :=
    isMaximalClassPGroup_two_dihedralGroup_two_pow (m := 3) (by decide)
  have hD_card : Nat.card (DihedralGroup 8) = 2 ^ 4 := by rw [DihedralGroup.nat_card]; decide
  have hZ_eq : Subgroup.center (DihedralGroup 8) = Subgroup.zpowers (DihedralGroup.r 4) := by
    rw [← Subgroup.upperCentralSeries_one,
      hD.upperCentralSeries_eq_lowerCentralSeries hD_card (by decide),
      show 4 - 1 - 1 = 2 by decide,
      DihedralGroup.lowerCentralSeries_top_eq_zpowers_r_two_pow (by decide)]; rfl
  have hall4 : ∀ q : DihedralGroup 8 ⧸ Subgroup.center (DihedralGroup 8), q ^ 4 = 1 := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hZ_eq]
    rcases g with i | i
    · have hr4 : (DihedralGroup.r i) ^ 4 = DihedralGroup.r (4 * i) := by
        rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq, DihedralGroup.r_mul_r,
          DihedralGroup.r_mul_r]
        congr 1; ring
      rw [hr4]; exact Subgroup.mem_zpowers_iff.mpr ⟨i.val, by
        rw [DihedralGroup.r_zpow, Int.cast_natCast, ZMod.natCast_zmod_val]⟩
    · have h2 : (DihedralGroup.sr i) ^ 2 = 1 := by
        rw [sq, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero]
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, one_pow]; exact one_mem _
  let q₁ : DihedralGroup 8 ⧸ Subgroup.center (DihedralGroup 8) :=
    (DihedralGroup.r 1 : DihedralGroup 8)
  have hq1_sq : q₁ ^ 2 ≠ 1 := fun h2 ↦ by
    have hmem : (DihedralGroup.r (1 : ZMod 8)) ^ 2 ∈ Subgroup.zpowers (DihedralGroup.r 4) := by
      rw [← hZ_eq, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]; exact h2
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    rw [sq, DihedralGroup.r_mul_r, DihedralGroup.r_zpow, DihedralGroup.r.injEq] at hk
    exact (by decide : ∀ u : ZMod 8, 4 * u ≠ 1 + 1) (k : ZMod 8) hk
  have hord4 : orderOf q₁ = 4 := by
    obtain ⟨r, hr_le, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (orderOf_dvd_of_pow_eq_one (by simpa using hall4 q₁ : q₁ ^ 2 ^ 2 = 1))
    interval_cases r
    · have hq1 : q₁ = 1 := orderOf_eq_one_iff.mp (by simpa using hr)
      exact absurd (by rw [hq1, one_pow]) hq1_sq
    · exact absurd (by rw [← pow_one 2, ← hr]; exact pow_orderOf_eq_one q₁) hq1_sq
    · exact hr
  exact Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one hall4)
    (hord4 ▸ Monoid.order_dvd_exponent q₁)

end QuotientExponent

/-! ### Index-$p$ Subgroup Criteria and Order-$p^4$ Characterizations -/

section MaximalSubgroupAndOrderFour

variable {p : ℕ} [Fact p.Prime]

private lemma isMaximalClassPGroup_of_abelian_index_prime_aux :
    ∀ (c : ℕ) {G : Type*} [Group G] [Finite G],
      Nat.card G = c → IsPGroup p G → ¬ IsMulCommutative G →
        ∀ A : Subgroup G, IsMulCommutative ↥A → A.index = p →
          (commutator G).index = p ^ 2 → IsMaximalClassPGroup p G := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro G _ _ rfl hG hnonab A hA_ab hA_idx hcomm_idx
    have hp : p.Prime := Fact.out
    have : Group.IsNilpotent G := hG.isNilpotent
    obtain ⟨m, hm⟩ := hG.exists_card_eq
    have hm3 : 3 ≤ m := by
      by_contra hlt
      interval_cases m
      · rw [pow_zero] at hm
        have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hm.le
        exact hnonab inferInstance
      · rw [pow_one] at hm
        have : IsCyclic G := isCyclic_of_prime_card hm
        exact hnonab inferInstance
      · exact hnonab (IsPGroup.isMulCommutative_of_card_eq_prime_sq hm)
    rcases eq_or_lt_of_le hm3 with rfl | hm4
    · exact (isMaximalClassPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube hm).mpr hnonab
    · have hberk := natCard_eq_prime_mul_commutator_mul_center_of_abelian_index_prime
        hG hnonab hA_ab hA_idx
      have hcomm_mul := (commutator G).card_mul_index
      rw [hcomm_idx] at hcomm_mul
      have hZ_card : Nat.card ↥(Subgroup.center G) = p := by
        have heq : Nat.card ↥(commutator G) * (p * Nat.card ↥(Subgroup.center G)) =
            Nat.card ↥(commutator G) * (p * p) := by
          calc Nat.card ↥(commutator G) * (p * Nat.card ↥(Subgroup.center G))
              = p * Nat.card ↥(commutator G) * Nat.card ↥(Subgroup.center G) := by ring
            _ = Nat.card ↥(commutator G) * p ^ 2 := hberk.symm.trans hcomm_mul.symm
            _ = Nat.card ↥(commutator G) * (p * p) := by ring
        exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.eq_of_mul_eq_mul_left Nat.card_pos heq)
      have hcomm_ne_bot : commutator G ≠ ⊥ := fun hbot ↦ by
        rw [hbot, Subgroup.card_bot, one_mul, hm] at hcomm_mul
        have := Nat.pow_right_injective hp.two_le hcomm_mul; omega
      have hZ_le_comm : Subgroup.center G ≤ commutator G := by
        have hinf_ne : commutator G ⊓ Subgroup.center G ≠ ⊥ :=
          Group.IsNilpotent.inf_center_ne_bot_of_normal hcomm_ne_bot
        have hgt : 1 < Nat.card ↥(commutator G ⊓ Subgroup.center G) :=
          Finite.one_lt_card_iff_nontrivial.mpr ((Subgroup.nontrivial_iff_ne_bot _).mpr hinf_ne)
        have hdvd : Nat.card ↥(commutator G ⊓ Subgroup.center G) ∣ p :=
          hZ_card ▸ Subgroup.card_dvd_of_le (inf_le_right : commutator G ⊓ _ ≤ Subgroup.center G)
        have hcard_eq := (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hgt.ne'
        have heq : commutator G ⊓ Subgroup.center G = Subgroup.center G :=
          Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hcard_eq, hZ_card])
        exact heq ▸ inf_le_left
      have hA_coatom : IsCoatom A := Subgroup.isCoatom_of_index_prime (hA_idx ▸ hp)
      have : A.Normal := (hG.normal_and_index_eq_prime_of_isCoatom hA_coatom).1
      have hZ_le_A : Subgroup.center G ≤ A := by
        by_contra hnot
        obtain ⟨z, hzZ, hz_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
        have hsup : A ⊔ Subgroup.zpowers z = ⊤ :=
          hA_coatom.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦
            hz_not (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers z)))
        refine hnonab ⟨⟨fun g₁ g₂ ↦ ?_⟩⟩
        have hg1 : g₁ ∈ A ⊔ Subgroup.zpowers z := hsup.symm ▸ Subgroup.mem_top g₁
        have hg2 : g₂ ∈ A ⊔ Subgroup.zpowers z := hsup.symm ▸ Subgroup.mem_top g₂
        rw [← SetLike.mem_coe, Subgroup.normal_mul] at hg1 hg2
        obtain ⟨a₁, ha₁, z₁, hz₁, rfl⟩ := Set.mem_mul.mp hg1
        obtain ⟨a₂, ha₂, z₂, hz₂, rfl⟩ := Set.mem_mul.mp hg2
        have hz1c := Subgroup.zpowers_le.mpr hzZ hz₁
        have hz2c := Subgroup.zpowers_le.mpr hzZ hz₂
        have ha12 : a₁ * a₂ = a₂ * a₁ :=
          congrArg Subtype.val (mul_comm' (⟨a₁, ha₁⟩ : ↥A) ⟨a₂, ha₂⟩)
        calc a₁ * z₁ * (a₂ * z₂) = a₁ * (z₁ * a₂) * z₂ := by group
          _ = a₁ * (a₂ * z₁) * z₂ := by rw [Subgroup.mem_center_iff.mp hz1c a₂]
          _ = a₁ * a₂ * (z₁ * z₂) := by group
          _ = a₂ * a₁ * (z₂ * z₁) := by rw [ha12, Subgroup.mem_center_iff.mp hz1c z₂]
          _ = a₂ * (a₁ * z₂) * z₁ := by group
          _ = a₂ * (z₂ * a₁) * z₁ := by rw [Subgroup.mem_center_iff.mp hz2c a₁]
          _ = a₂ * z₂ * (a₁ * z₁) := by group
      let q := QuotientGroup.mk' (Subgroup.center G)
      let Q := G ⧸ Subgroup.center G
      have hcommQ_eq : commutator Q = (commutator G).map q := by
        rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
          Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective _)]
      have hcommQ_idx : (commutator Q).index = p ^ 2 := by
        rw [hcommQ_eq, index_map_mk'_of_le hZ_le_comm, hcomm_idx]
      have hQ_card : Nat.card Q = p ^ (m - 1) := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
        rw [hm, hZ_card,
          show p ^ m = p ^ (m - 1) * p by rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at hmul
        exact Nat.eq_of_mul_eq_mul_right hp.pos hmul.symm
      have hQ_nonab := not_isMulCommutative_of_card_pow_of_index_commutator
        (by omega) hQ_card hcommQ_idx
      let Abar := A.map q
      have hAbar_idx : Abar.index = p := (index_map_mk'_of_le hZ_le_A).trans hA_idx
      have hAbar_ab : IsMulCommutative ↥Abar := ⟨⟨fun ⟨_, hu⟩ ⟨_, hv⟩ ↦ Subtype.ext <| by
        obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hu
        obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hv
        simp only [Subgroup.coe_mul, ← map_mul]
        exact congrArg q (congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : ↥A) ⟨b, hb⟩))⟩⟩
      have hQ_lt : Nat.card Q < Nat.card G := by
        rw [hQ_card, hm]; exact Nat.pow_lt_pow_right hp.one_lt (by omega)
      exact isMaximalClassPGroup_of_quotient_center hZ_card
        (ih _ hQ_lt rfl (hG.to_quotient _) hQ_nonab Abar hAbar_ab hAbar_idx hcommQ_idx)

/-- If a nonabelian finite $p$-group $G$ has an abelian subgroup $A$ of index $p$ and satisfies
$[G : [G, G]] = p^2$, then $G$ is of maximal class. -/
theorem isMaximalClassPGroup_of_abelian_index_prime {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) (hnonab : ¬ IsMulCommutative G) {A : Subgroup G}
    (hA_ab : IsMulCommutative A) (hA_idx : A.index = p)
    (hcomm_idx : (commutator G).index = p ^ 2) :
    IsMaximalClassPGroup p G :=
  isMaximalClassPGroup_of_abelian_index_prime_aux (Nat.card G) rfl hG hnonab A hA_ab hA_idx
    hcomm_idx

private lemma exists_abelian_index_prime_of_natCard_eq_pow_four {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ 4) (hnonab : ¬ IsMulCommutative G) :
    ∃ A : Subgroup G, IsMulCommutative ↥A ∧ A.index = p := by
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 4 hp.ne_zero)
  obtain ⟨A, k, -, hA_ab, -, hA_card, hk_quad⟩ :=
    IsPGroup.exists_normal_isMulCommutative_natCard_eq_pow_two_mul_le hcard
  have hk_le4 : k ≤ 4 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    (hA_card ▸ hcard ▸ Subgroup.card_subgroup_dvd_card A)
  have hk_ne4 : k ≠ 4 := fun hk4 ↦ by
    have htop : A = ⊤ :=
      Subgroup.eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, hcard, hA_card, hk4])
    let e : ↥A ≃* G := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
    exact hnonab ⟨⟨fun x y ↦ e.symm.injective
      (by rw [map_mul, map_mul, mul_comm' (e.symm x) (e.symm y)])⟩⟩
  have hk3 : k = 3 := by interval_cases k <;> omega
  refine ⟨A, hA_ab, ?_⟩
  have hmul := A.card_mul_index
  rw [hA_card, hk3, hcard, show p ^ 4 = p ^ 3 * p by ring] at hmul
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3) hmul

/-- A group $G$ of order $p^4$ is of maximal class if and only if $[G : [G, G]] = p^2$. -/
theorem isMaximalClassPGroup_of_natCard_eq_prime_pow_four_iff {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ 4) :
    IsMaximalClassPGroup p G ↔ (commutator G).index = p ^ 2 := by
  have hp : p.Prime := Fact.out
  refine ⟨fun h ↦ h.index_commutator, fun hcomm_idx ↦ ?_⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 4 hp.ne_zero)
  have hnonab := not_isMulCommutative_of_card_pow_of_index_commutator
    (by decide) hcard hcomm_idx
  obtain ⟨A, hA_ab, hA_idx⟩ := exists_abelian_index_prime_of_natCard_eq_pow_four hcard hnonab
  exact isMaximalClassPGroup_of_abelian_index_prime (IsPGroup.of_card hcard) hnonab hA_ab hA_idx
    hcomm_idx

private lemma normal_map_characteristic_of_normal {G : Type*} [Group G] {M : Subgroup G}
    [M.Normal] {K : Subgroup ↥M} (hK : K.Characteristic) : (K.map M.subtype).Normal := by
  refine ⟨fun y hy g ↦ ?_⟩
  obtain ⟨m, hm, rfl⟩ := Subgroup.mem_map.mp hy
  let ψ : MulAut ↥M :=
    { toFun := fun x ↦ ⟨g * x.1 * g⁻¹, ‹M.Normal›.conj_mem _ x.2 g⟩
      invFun := fun x ↦ ⟨g⁻¹ * x.1 * g, by simpa [mul_assoc] using ‹M.Normal›.conj_mem _ x.2 g⁻¹⟩
      left_inv := fun x ↦ Subtype.ext (by group)
      right_inv := fun x ↦ Subtype.ext (by group)
      map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) }
  exact Subgroup.mem_map.mpr ⟨ψ m, (SetLike.ext_iff.mp (hK.fixed ψ) m).mpr hm, rfl⟩

private lemma isMaximalClassPGroup_of_maximalClass_index_prime_aux :
    ∀ (d : ℕ) {G : Type*} [Group G] [Finite G],
      IsPGroup p G → ∀ M : Subgroup G, IsMaximalClassPGroup p M →
        Nat.card ↥M = p ^ (d + 3) → M.index = p → (commutator G).index = p ^ 2 →
        IsMaximalClassPGroup p G
  | 0, G, _, _, _, M, _, hM_card, hM_idx, hcomm_idx => by
      have hG_card : Nat.card G = p ^ 4 := by
        have hmul := M.card_mul_index
        rw [hM_card, hM_idx] at hmul; exact hmul.symm.trans (by ring)
      exact (isMaximalClassPGroup_of_natCard_eq_prime_pow_four_iff hG_card).mpr hcomm_idx
  | d + 1, G, _, _, hG, M, hM, hM_card, hM_idx, hcomm_idx => by
      have hp : p.Prime := Fact.out
      have : Group.IsNilpotent G := hG.isNilpotent
      have hG_card : Nat.card G = p ^ (d + 5) := by
        have hmul := M.card_mul_index
        rw [hM_card, hM_idx] at hmul; exact hmul.symm.trans (by ring)
      have hM_coatom : IsCoatom M := Subgroup.isCoatom_of_index_prime (hM_idx ▸ hp)
      have : M.Normal := (hG.normal_and_index_eq_prime_of_isCoatom hM_coatom).1
      let ZM := (Subgroup.center ↥M).map M.subtype
      have : ZM.Normal := normal_map_characteristic_of_normal Subgroup.centerCharacteristic
      have hZM_card : Nat.card ↥ZM = p :=
        (Nat.card_congr
          (Subgroup.equivMapOfInjective _ M.subtype M.subtype_injective).toEquiv).symm
          |>.trans hM.natCard_center
      have hZM_le_M : ZM ≤ M := fun _ hx ↦ by
        obtain ⟨m, -, rfl⟩ := Subgroup.mem_map.mp hx; exact m.2
      have hZM_le_lcs : ZM ≤ (⊤ : Subgroup G).lowerCentralSeries (d + 2) := by
        have hZ_eq : Subgroup.center ↥M = (⊤ : Subgroup ↥M).lowerCentralSeries (d + 2) := by
          rw [← Subgroup.upperCentralSeries_one,
            hM.upperCentralSeries_eq_lowerCentralSeries hM_card (by omega),
            show d + 1 + 3 - 1 - 1 = d + 2 by omega]
        change (Subgroup.center ↥M).map M.subtype ≤ _
        rw [hZ_eq]; exact (central_and_derived_series_basics (d + 2) M).2.2.2.1
      have hZM_le_comm : ZM ≤ commutator G := by
        rw [← Subgroup.top_lowerCentralSeries_one]
        exact hZM_le_lcs.trans ((⊤ : Subgroup G).lowerCentralSeries_antitone (by omega))
      let q := QuotientGroup.mk' ZM
      have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective ZM
      let Mbar := M.map q
      have hZM_sub : ZM.subgroupOf M = Subgroup.center ↥M := by
        ext ⟨x, hx⟩
        exact ⟨fun h ↦ by
            obtain ⟨m, hm, hm_eq⟩ := Subgroup.mem_map.mp h
            exact M.subtype_injective hm_eq ▸ hm,
          fun h ↦ Subgroup.mem_map.mpr ⟨⟨x, hx⟩, h, rfl⟩⟩
      let eM : (↥M ⧸ Subgroup.center ↥M) ≃* ↥Mbar :=
        (QuotientGroup.quotientMulEquivOfEq hZM_sub.symm).trans
          (quotientSubgroupOfEquivMapMk' ZM M)
      have hMbar_max : IsMaximalClassPGroup p ↥Mbar :=
        (hM.quotient_center hM_card (by omega)).of_mulEquiv eM
      have hMbar_card : Nat.card ↥Mbar = p ^ (d + 3) :=
        (Nat.card_congr eM.symm.toEquiv).trans (hM.natCard_quotient_center hM_card)
      have hcommQ_eq : commutator (G ⧸ ZM) = (commutator G).map q := by
        rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
          Subgroup.map_top_of_surjective q hq_surj]
      have hcommQ_idx : (commutator (G ⧸ ZM)).index = p ^ 2 := by
        rw [hcommQ_eq, index_map_mk'_of_le hZM_le_comm, hcomm_idx]
      have hQ_max : IsMaximalClassPGroup p (G ⧸ ZM) :=
        isMaximalClassPGroup_of_maximalClass_index_prime_aux d (hG.to_quotient ZM) Mbar hMbar_max
          hMbar_card ((index_map_mk'_of_le hZM_le_M).trans hM_idx) hcommQ_idx
      have hQ_card : Nat.card (G ⧸ ZM) = p ^ (d + 4) := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup ZM
        rw [hG_card, hZM_card, pow_succ] at hmul
        exact Nat.eq_of_mul_eq_mul_right hp.pos hmul.symm
      have hcl_le : Group.nilpotencyClass G ≤ d + 4 := by
        simpa using IsPGroup.nilpotencyClass_le_pred_of_natCard_eq_pow
          (by omega : 2 ≤ d + 5) hG_card
      have hcl_not_le : ¬ Group.nilpotencyClass G ≤ d + 3 := by
        rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le]
        intro hbot
        let L := (⊤ : Subgroup G).lowerCentralSeries (d + 2)
        have hL_le_Z : L ≤ Subgroup.center G := fun x hx ↦
          Subgroup.mem_center_iff.mpr fun g ↦ (commutatorElement_eq_one_iff_mul_comm.mp <| by
            have hmem : ⁅x, g⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (d + 3) := by
              rw [Subgroup.lowerCentralSeries_succ]
              exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top g)
            exact Subgroup.mem_bot.mp (hbot ▸ hmem)).symm
        have hL_le_M : L ≤ M :=
          ((⊤ : Subgroup G).lowerCentralSeries_antitone (by omega : 1 ≤ d + 2)).trans <| by
            rw [Subgroup.top_lowerCentralSeries_one]
            exact hG.commutator_le_frattini.trans (frattini_le_coatom hM_coatom)
        have hL_le_ZM : L ≤ ZM := fun x hx ↦
          Subgroup.mem_map.mpr ⟨⟨x, hL_le_M hx⟩, Subgroup.mem_center_iff.mpr fun m ↦
            Subtype.ext (Subgroup.mem_center_iff.mp (hL_le_Z hx) m.1), rfl⟩
        have hL_map_card : Nat.card ↥(L.map q) = p := by
          rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective q hq_surj,
            hQ_max.natCard_lowerCentralSeries hQ_card (by omega) (by omega),
            show d + 4 - 1 - (d + 2) = 1 by omega, pow_one]
        have hL_card : Nat.card ↥L = p ^ 2 := by
          have hrel := Subgroup.relIndex_ker q (K := L)
          rw [QuotientGroup.ker_mk', hL_map_card] at hrel
          have hmul := Subgroup.relIndex_mul_card (H := ZM) (K := L)
          rw [inf_of_le_left hZM_le_lcs, hrel, hZM_card, ← sq] at hmul
          exact hmul.symm
        have hle_card := Subgroup.card_le_of_le hL_le_ZM
        rw [hL_card, hZM_card] at hle_card
        have : p < p ^ 2 := by simpa using Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 2)
        omega
      exact isMaximalClassPGroup_iff.mpr ⟨d + 5, by omega, hG_card, by omega⟩

/-- If a finite $p$-group $G$ satisfies $[G : [G, G]] = p^2$ and contains a subgroup $M$ of index
$p$ that is itself of maximal class, then $G$ is of maximal class. -/
theorem isMaximalClassPGroup_of_maximalClass_index_prime {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {M : Subgroup G} (hM : IsMaximalClassPGroup p M) (hM_idx : M.index = p)
    (hcomm_idx : (commutator G).index = p ^ 2) :
    IsMaximalClassPGroup p G := by
  obtain ⟨k, hk3, hM_card, -⟩ := isMaximalClassPGroup_iff.mp hM
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk3
  rw [add_comm 3 d] at hM_card
  exact isMaximalClassPGroup_of_maximalClass_index_prime_aux d hG M hM hM_card hM_idx hcomm_idx

private lemma frattini_eq_commutator_of_forall_pow_eq_one {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) (hpow : ∀ x : P, x ^ p = 1) :
    frattini P = commutator P := by
  have hag : (⊤ : Subgroup P).agemo p 1 = ⊥ :=
    le_bot_iff.mp (Subgroup.agemo_le_iff.mpr fun x _ ↦ by simp [pow_one, hpow x])
  rw [hP.frattini_eq_top_agemo_sup_commutator, hag, bot_sup_eq]

/-- If a $p$-group $G$ of order $p^4$ and exponent $p$ has no nontrivial internal direct product
decomposition ($G = H \times K$ with $H, K \trianglelefteq G$), then $G$ is of maximal class. -/
theorem isMaximalClassPGroup_of_natCard_eq_prime_pow_four_of_exponent_of_indecomposable
    {G : Type*} [Group G] (hcard : Nat.card G = p ^ 4) (hexp : Monoid.exponent G = p)
    (hindec : ∀ H K : Subgroup G, H.Normal → K.Normal → Subgroup.IsComplement' H K →
      H = ⊥ ∨ K = ⊥) :
    IsMaximalClassPGroup p G := by
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 4 hp.ne_zero)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [hcard]; exact Nat.one_lt_pow (by decide) hp.one_lt)
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have : Group.IsNilpotent G := hG.isNilpotent
  have hpow : ∀ g : G, g ^ p = 1 := fun g ↦ hexp ▸ Monoid.pow_exponent_eq_one g
  have hfrat : frattini G = commutator G := frattini_eq_commutator_of_forall_pow_eq_one hG hpow
  have hZ_le_frat : Subgroup.center G ≤ frattini G := by
    by_contra hnot
    obtain ⟨z, hzZ, hz_not_frat⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    obtain ⟨M, hM_coatom, hz_not_M⟩ : ∃ M : Subgroup G, IsCoatom M ∧ z ∉ M := by
      by_contra! hall
      exact hz_not_frat (Subgroup.mem_iInf.mpr fun M ↦ Subgroup.mem_iInf.mpr fun hM ↦ hall M hM)
    obtain ⟨hM_norm, hM_idx⟩ := hG.normal_and_index_eq_prime_of_isCoatom hM_coatom
    let K := Subgroup.zpowers z
    have hK_norm : K.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hzZ)
    have hK_card : Nat.card ↥K = p :=
      (Nat.card_zpowers z).trans (orderOf_eq_prime (hpow z) fun h1 ↦ hz_not_M (h1 ▸ one_mem M))
    have hMK_inf : M ⊓ K = ⊥ := by
      rcases hp.eq_one_or_self_of_dvd _
          (hK_card ▸ Subgroup.card_dvd_of_le (inf_le_right : M ⊓ K ≤ K)) with h1 | hp'
      · exact Subgroup.eq_bot_of_card_eq _ h1
      · exfalso; apply hz_not_M
        have heq : M ⊓ K = K := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hp', hK_card])
        exact (heq ▸ inf_le_left : K ≤ M) (Subgroup.mem_zpowers z)
    have hMK_sup : M ⊔ K = ⊤ :=
      hM_coatom.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦
        hz_not_M (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers z)))
    rcases hindec M K hM_norm hK_norm (isComplement'_of_normal_inf_bot_sup_top hMK_inf hMK_sup)
        with hM_bot | hK_bot
    · rw [hM_bot, Subgroup.index_bot, hcard] at hM_idx
      have := Nat.pow_right_injective hp.two_le (hM_idx.trans (pow_one p).symm); omega
    · rw [hK_bot, Subgroup.card_bot] at hK_card; exact hp.ne_one hK_card.symm
  have hZ_le_comm : Subgroup.center G ≤ commutator G := hfrat ▸ hZ_le_frat
  have hZ_gt1 : 1 < Nat.card ↥(Subgroup.center G) :=
    Finite.one_lt_card_iff_nontrivial.mpr hG.center_nontrivial
  obtain ⟨r, hr⟩ := (hG.to_quotient (commutator G)).exists_card_eq
  rw [← Subgroup.index_eq_card] at hr
  have hr_ge2 : 2 ≤ r := (Nat.pow_le_pow_iff_right hp.one_lt).mp
    (hr ▸ nilpotent_pgroup_index_commutator (by decide : 2 ≤ 4) hcard)
  have hr_le3 : r ≤ 3 := by
    have hr_le4 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      (hr ▸ hcard ▸ Subgroup.index_dvd_card _)
    have hr_ne4 : r ≠ 4 := fun hr4 ↦ by
      have hmul := (commutator G).card_mul_index
      rw [hr, hr4, hcard] at hmul
      have hc1 := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 4) (hmul.trans (one_mul _).symm)
      have := hZ_gt1.trans_le ((Subgroup.card_le_of_le hZ_le_comm).trans_eq hc1); omega
    omega
  have hr2 : r = 2 := by
    rcases eq_or_lt_of_le hr_ge2 with rfl | hr_gt2
    · rfl
    · exfalso
      have hr3 : r = 3 := by omega
      have hcomm_card : Nat.card ↥(commutator G) = p := by
        have hmul := (commutator G).card_mul_index
        rw [hr, hr3, hcard, show p ^ 4 = p * p ^ 3 by ring] at hmul
        exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 3) hmul
      have hcomm_eq_Z : commutator G = Subgroup.center G :=
        le_antisymm (le_center_of_normal_card_eq_prime hG hcomm_card) hZ_le_comm
      have hES : IsExtraspecialPGroup p G := isExtraspecialPGroup_iff.mpr
        ⟨hG, hfrat, hcomm_eq_Z, hcomm_eq_Z ▸ hcomm_card⟩
      obtain ⟨m, -, -, -, hcard_es⟩ := hES.exists_rank_and_natCard
      have := Nat.pow_right_injective hp.two_le (hcard.symm.trans hcard_es); omega
  exact (isMaximalClassPGroup_of_natCard_eq_prime_pow_four_iff hcard).mpr
    (by simpa [hr2] using hr)

/-- External direct-product formulation: if a group $G$ of order $p^4$ and exponent $p$ is not
isomorphic to a direct product $A \times B$ of two nontrivial groups, then $G$ is of maximal
class. -/
theorem isMaximalClassPGroup_of_natCard_eq_prime_pow_four_of_exponent_of_not_mulEquiv_prod
    {G : Type u} [Group G] (hcard : Nat.card G = p ^ 4) (hexp : Monoid.exponent G = p)
    (hindec : ¬ ∃ (A B : Type u) (_ : Group A) (_ : Group B),
      Nontrivial A ∧ Nontrivial B ∧ Nonempty (G ≃* A × B)) :
    IsMaximalClassPGroup p G := by
  refine isMaximalClassPGroup_of_natCard_eq_prime_pow_four_of_exponent_of_indecomposable hcard
    hexp fun H K hHN hKN hcomp ↦ ?_
  by_contra! hne
  obtain ⟨hH_ne, hK_ne⟩ := hne
  have hHK_inf : H ⊓ K = ⊥ := inf_eq_bot_of_isComplement' hcomp
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective] at hcomp
  have hHK_comm : ∀ (x y : G), x ∈ H → y ∈ K → x * y = y * x := fun x y hx hy ↦ by
    refine commutatorElement_eq_one_iff_mul_comm.mp
      (Subgroup.mem_bot.mp (hHK_inf ▸ Subgroup.mem_inf.mpr ⟨?_, ?_⟩))
    · have hid : ⁅x, y⁆ = x * (y * x⁻¹ * y⁻¹) := by simp [commutatorElement_def, mul_assoc]
      exact hid ▸ mul_mem hx (hHN.conj_mem _ (inv_mem hx) y)
    · have hid : ⁅x, y⁆ = (x * y * x⁻¹) * y⁻¹ := by simp [commutatorElement_def, mul_assoc]
      exact hid ▸ mul_mem (hKN.conj_mem _ hy x) (inv_mem hy)
  let φ : ↥H × ↥K →* G :=
    { toFun := fun q ↦ q.1.1 * q.2.1
      map_one' := mul_one 1
      map_mul' := fun q₁ q₂ ↦
        calc (q₁.1.1 * q₂.1.1) * (q₁.2.1 * q₂.2.1)
            = q₁.1.1 * (q₂.1.1 * q₁.2.1) * q₂.2.1 := by group
          _ = q₁.1.1 * (q₁.2.1 * q₂.1.1) * q₂.2.1 := by rw [hHK_comm q₂.1.1 q₁.2.1 q₂.1.2 q₁.2.2]
          _ = (q₁.1.1 * q₁.2.1) * (q₂.1.1 * q₂.2.1) := by group }
  exact hindec ⟨↥H, ↥K, inferInstance, inferInstance,
    (Subgroup.nontrivial_iff_ne_bot H).mpr hH_ne, (Subgroup.nontrivial_iff_ne_bot K).mpr hK_ne,
    ⟨(MulEquiv.ofBijective φ hcomp).symm⟩⟩

/-- If a finitely generated group $G$ of order $p^4$ and exponent $p$ has generator rank
$\mathrm{rank}(G) = 2$, then $G$ is of maximal class. -/
theorem isMaximalClassPGroup_of_natCard_eq_prime_pow_four_of_exponent_of_rank_eq_two
    {G : Type*} [Group G] [Group.FG G] (hcard : Nat.card G = p ^ 4) (hexp : Monoid.exponent G = p)
    (hrank : Group.rank G = 2) :
    IsMaximalClassPGroup p G := by
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 4 hp.ne_zero)
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have hpow : ∀ g : G, g ^ p = 1 := fun g ↦ hexp ▸ Monoid.pow_exponent_eq_one g
  have hcomm_idx : (commutator G).index = p ^ 2 := by
    rw [← frattini_eq_commutator_of_forall_pow_eq_one hG hpow, hG.index_frattini_eq_pow_rank,
      hrank]
  have hnonab := not_isMulCommutative_of_card_pow_of_index_commutator
    (by decide) hcard hcomm_idx
  obtain ⟨A, hA_ab, hA_idx⟩ := exists_abelian_index_prime_of_natCard_eq_pow_four hcard hnonab
  exact isMaximalClassPGroup_of_abelian_index_prime hG hnonab hA_ab hA_idx hcomm_idx

end MaximalSubgroupAndOrderFour

/-! ### Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuityWitness

/-- Joint intended-domain witness on `Group.UnipotentShiftFiveThree`
($(\mathbb{Z}/5\mathbb{Z})^3 \rtimes (\mathbb{Z}/5\mathbb{Z})$): simultaneously has order $5^4$,
exponent $5$, finite generation with generator rank $2$, no nontrivial internal direct factors,
and maximal nilpotency class as a $5$-group. -/
theorem unipotentShiftFiveThree_exercises_witness :
    let G := Group.UnipotentShiftFiveThree
    Nat.card G = 5 ^ 4 ∧
      Monoid.exponent G = 5 ∧
      Group.FG G ∧
      (∀ [Group.FG G], Group.rank G = 2) ∧
      (∀ H K : Subgroup G, H.Normal → K.Normal → Subgroup.IsComplement' H K →
        H = ⊥ ∨ K = ⊥) ∧
      IsMaximalClassPGroup 5 G := by
  intro G
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmax : IsMaximalClassPGroup 5 G := Group.isMaximalClassPGroup_five_unipotentShiftFiveThree
  have : Finite G := hmax.finite
  have hall5 : ∀ x : G, x ^ 5 = 1 := by
    let act (s : ZMod 5) (w : Fin 3 → ZMod 5) : Fin 3 → ZMod 5 := fun i ↦ match i with
      | ⟨0, _⟩ => w 0 + s * w 1 + 3 * s * (s - 1) * w 2
      | ⟨1, _⟩ => w 1 + s * w 2
      | ⟨2, _⟩ => w 2
    have hmul : ∀ (u w : Fin 3 → ZMod 5) (s r : ZMod 5),
        (⟨Multiplicative.ofAdd u, Multiplicative.ofAdd s⟩ : G) *
          ⟨Multiplicative.ofAdd w, Multiplicative.ofAdd r⟩ =
          ⟨Multiplicative.ofAdd (u + act s w), Multiplicative.ofAdd (s + r)⟩ := fun u w s r ↦ by
      ext
      · rw [SemidirectProduct.mul_left, Group.unipotentShiftFiveThreeHom_def, ← ofAdd_add]; rfl
      · rw [SemidirectProduct.mul_right, ← ofAdd_add]
    intro ⟨vM, tM⟩
    set v := Multiplicative.toAdd vM
    set t := Multiplicative.toAdd tM
    change (⟨Multiplicative.ofAdd v, Multiplicative.ofAdd t⟩ : G) ^ 5 = 1
    rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one, hmul, hmul, hmul, hmul]
    have h5 : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
    have h10 : (10 : ZMod 5) = 0 := by rw [show (10 : ZMod 5) = 2 * 5 by ring, h5, mul_zero]
    have h30 : (30 : ZMod 5) = 0 := by rw [show (30 : ZMod 5) = 6 * 5 by ring, h5, mul_zero]
    have h90 : (90 : ZMod 5) = 0 := by rw [show (90 : ZMod 5) = 18 * 5 by ring, h5, mul_zero]
    ext j
    · change (v + act t v + act (t + t) v + act (t + t + t) v + act (t + t + t + t) v) j = 0
      fin_cases j <;>
        · simp only [act, Pi.add_apply]
          ring_nf
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h10, h30, h90, mul_zero, add_zero]
          calc _ = _ * (5 : ZMod 5) := by ring
            _ = 0 := by rw [h5, mul_zero]
    · change t + t + t + t + t = 0
      ring_nf; simp [h5]
  have hexp5 : Monoid.exponent G = 5 := by
    let s : G := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 5))
    have hs_ne1 : s ≠ 1 := fun h1 ↦
      one_ne_zero (congrArg Multiplicative.toAdd (congrArg SemidirectProduct.right h1))
    have hord5 : orderOf s = 5 := orderOf_eq_prime (hall5 s) hs_ne1
    have hdvd : orderOf s ∣ Monoid.exponent G := Monoid.order_dvd_exponent s
    rw [hord5] at hdvd
    exact Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one hall5) hdvd
  refine ⟨Group.natCard_unipotentShiftFiveThree, hexp5, hmax.fg,
    fun [Group.FG G] ↦ hmax.rank_eq_two, ?_, hmax⟩
  intro H K hHN hKN hcomp
  by_contra! hne
  obtain ⟨hH_ne, hK_ne⟩ := hne
  have hZ_card : Nat.card ↥(Subgroup.center G) = 5 := hmax.natCard_center
  have hZ_le : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → Subgroup.center G ≤ N := fun N _ hN_ne ↦ by
    obtain ⟨Z₀, hZ0_le, -, hZ0_card⟩ := hmax.isPGroup.exists_le_inf_center_card_eq_prime hN_ne
    have hZ0_eq : Z₀ = Subgroup.center G :=
      Subgroup.eq_of_le_of_card_ge (hZ0_le.trans inf_le_right) (by rw [hZ0_card, hZ_card])
    exact hZ0_eq ▸ (hZ0_le.trans inf_le_left)
  have hZ_bot : Subgroup.center G = ⊥ :=
    le_bot_iff.mp (inf_eq_bot_of_isComplement' hcomp ▸
      le_inf (hZ_le H hHN hH_ne) (hZ_le K hKN hK_ne))
  rw [hZ_bot, Subgroup.card_bot] at hZ_card; omega

end NonVacuityWitness

end Papers.arxiv_2006_15737

end
