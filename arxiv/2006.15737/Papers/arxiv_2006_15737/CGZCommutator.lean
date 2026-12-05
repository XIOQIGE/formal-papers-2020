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

public import Papers.arxiv_2006_15737.CGZSubgroups

import Papers.arxiv_2006_15737.CGZPrimeThree
import Papers.arxiv_2006_15737.FundamentalSubgroup
import PaperLib.GroupTheory.PGroup.BlackburnPowerCommutator
import PaperLib.GroupTheory.PGroup.MaximalClassDegree
import PaperLib.GroupTheory.PGroup.MaximalClassPower
import PaperLib.GroupTheory.PGroup.Regular
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases

/-!
# Commutator Subgroup Abelianness in Maximal-Class $CGZ$-Groups

This module formalizes **Proposition 5.4** of Noureddine Snanou, *On p-groups of maximal class*
(`arXiv:2006.15737v2`, Section 5, lines 547–549): in every maximal-class $p$-group $G$ that is
also a $CGZ$-group, the commutator subgroup $[G, G]$ is abelian
(`isMulCommutative_commutator_of_isMaximalClassPGroup_of_isCGZGroup`); moreover, for $p \ge 5$ or
$p = 2$ and $|G| > p^3$, the fundamental subgroup $G_1$ is abelian
(`isMulCommutative_firstTwoStepCentralizer_of_isMaximalClassPGroup_of_isCGZGroup`).
-/

public section

namespace Papers.arxiv_2006_15737

universe u

open Subgroup
open scoped commutatorElement

section PropFiveFourAndFundamentalAbelian

private lemma commutator_self_eq_bot_iff {G : Type*} [Group G] (H : Subgroup G) :
    ⁅H, H⁆ = ⊥ ↔ IsMulCommutative ↥H := by
  rw [eq_bot_iff, Subgroup.commutator_le]
  constructor
  · intro h
    exact ⟨⟨fun a b ↦ Subtype.ext <| commutatorElement_eq_one_iff_mul_comm.mp
      (Subgroup.mem_bot.mp (h a.1 a.2 b.1 b.2))⟩⟩
  · intro h a ha b hb
    exact Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
      (congrArg Subtype.val (@mul_comm' _ _ h ⟨a, ha⟩ ⟨b, hb⟩)))

private lemma mul_pow_eq_of_isRegular_commutator_agemo_bot {p : ℕ}
    {H : Type*} [Group H] (hreg : Group.IsRegularPGroup p H)
    (hag : (commutator H).agemo p 1 = ⊥) (x y : H) : (x * y) ^ p = x ^ p * y ^ p := by
  obtain ⟨d, hd, hpow⟩ := Group.isRegularPGroup_iff.mp hreg x y
  have hle : ⁅Subgroup.closure ({x, y} : Set H), Subgroup.closure ({x, y} : Set H)⁆ ≤
      commutator H := by
    rw [_root_.commutator_def]; exact Subgroup.commutator_mono le_top le_top
  have hd_bot : d ∈ (⊥ : Subgroup H) := hag ▸ Subgroup.agemo_mono hle hd
  rw [Subgroup.mem_bot.mp hd_bot, mul_one] at hpow
  exact hpow

private lemma hom_pow_prime_card_omega_one_le {p : ℕ} [Fact p.Prime] {A : Type*} [Group A]
    [Finite A] [IsMulCommutative A] :
    let Ω₁ : Subgroup A :=
      { carrier := {x : A | x ^ p = 1}
        one_mem' := one_pow p
        mul_mem' := fun {x y} hx hy ↦ by
          change (x * y) ^ p = 1
          rw [(show Commute x y from mul_comm' x y).mul_pow, hx, hy, mul_one]
        inv_mem' := fun hx ↦ by change (_⁻¹) ^ p = 1; rw [inv_pow, hx, inv_one] }
    Nat.card (A ⧸ (⊤ : Subgroup A).agemo p 1) = Nat.card ↥Ω₁ := by
  intro Ω₁
  have hΩ_norm : Ω₁.Normal := ⟨fun x hx g ↦ by simpa [mul_comm' g x] using hx⟩
  let f : A →* A :=
    { toFun := fun x ↦ x ^ p
      map_one' := one_pow p
      map_mul' := fun x y ↦ (show Commute x y from mul_comm' x y).mul_pow p }
  have hker : f.ker = Ω₁ := by ext x; rfl
  have hrange : f.range = (⊤ : Subgroup A).agemo p 1 := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      have hmem := Subgroup.pow_mem_agemo (p := p) (k := 1) (Subgroup.mem_top x)
      rw [pow_one] at hmem; exact hmem
    · rw [Subgroup.agemo_le_iff]; rintro x -; exact ⟨x, by simp [f]⟩
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  have hmul' := Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
  rw [hrange] at hmul'
  rw [hker] at hmul
  have hcard_range : Nat.card ↥((⊤ : Subgroup A).agemo p 1) = Nat.card (A ⧸ Ω₁) := hmul'.symm
  have hmul2 := Subgroup.card_eq_card_quotient_mul_card_subgroup ((⊤ : Subgroup A).agemo p 1)
  rw [hmul, ← hcard_range, mul_comm (Nat.card ↥((⊤ : Subgroup A).agemo p 1))] at hmul2
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul2.symm

private lemma agemo_quotient_card_le_of_fg {p : ℕ} [Fact p.Prime] {A : Type*} [Group A] [Finite A]
    [IsMulCommutative A] {S : Finset A} (hS : Subgroup.closure (S : Set A) = ⊤) :
    Nat.card (A ⧸ (⊤ : Subgroup A).agemo p 1) ≤ p ^ S.card := by
  classical
  have hp : p.Prime := Fact.out
  let N := (⊤ : Subgroup A).agemo p 1
  let Q := A ⧸ N
  let π := QuotientGroup.mk' N
  have hQ_ab : IsMulCommutative Q := ⟨⟨fun x y ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N y
    change π a * π b = π b * π a
    rw [← map_mul, ← map_mul, mul_comm' a b]⟩⟩
  have hq_pow : ∀ q : Q, q ^ p = 1 := fun q ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N q
    rw [QuotientGroup.mk'_apply, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    simpa only [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1) (Subgroup.mem_top a)
  have hS_gen : Subgroup.closure (S.image π : Set Q) = ⊤ := by
    rw [Finset.coe_image, ← MonoidHom.map_closure, hS, Subgroup.map_top,
      MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)]
  have hcard_le_pow : ∀ (T : Finset Q),
      Nat.card ↥(Subgroup.closure (T : Set Q)) ≤ p ^ T.card := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | @insert t T' ht ih =>
      have hsup : Subgroup.closure (↑(insert t T') : Set Q) =
          Subgroup.closure (T' : Set Q) ⊔ Subgroup.zpowers t := by
        rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, sup_comm,
          Subgroup.zpowers_eq_closure]
      let K := Subgroup.closure (T' : Set Q)
      have hKN : K.Normal := ⟨fun x hx g ↦ by simpa [mul_comm' g x] using hx⟩
      let f : ↥K × ↥(Subgroup.zpowers t) → ↥(K ⊔ Subgroup.zpowers t) := fun u ↦
        ⟨u.1.1 * u.2.1, mul_mem (Subgroup.mem_sup_left u.1.2) (Subgroup.mem_sup_right u.2.2)⟩
      have hf_surj : Function.Surjective f := fun ⟨g, hg⟩ ↦ by
        rw [← SetLike.mem_coe, Subgroup.normal_mul] at hg
        obtain ⟨k, hk, z, hz, rfl⟩ := Set.mem_mul.mp hg
        exact ⟨(⟨k, hk⟩, ⟨z, hz⟩), rfl⟩
      let φm : ↥K × ↥(Subgroup.zpowers t) →* ↥(K ⊔ Subgroup.zpowers t) :=
        { toFun := f
          map_one' := Subtype.ext (mul_one 1)
          map_mul' := fun a b ↦ Subtype.ext (by
            change (a.1.1 * b.1.1) * (a.2.1 * b.2.1) = (a.1.1 * a.2.1) * (b.1.1 * b.2.1)
            calc (a.1.1 * b.1.1) * (a.2.1 * b.2.1)
                = a.1.1 * (b.1.1 * a.2.1) * b.2.1 := by group
              _ = a.1.1 * (a.2.1 * b.1.1) * b.2.1 := by rw [mul_comm' b.1.1 a.2.1]
              _ = (a.1.1 * a.2.1) * (b.1.1 * b.2.1) := by group) }
      have hφm_range : φm.range = ⊤ := MonoidHom.range_eq_top.mpr hf_surj
      have hhle : Nat.card ↥(K ⊔ Subgroup.zpowers t) ≤
          Nat.card ↥K * Nat.card ↥(Subgroup.zpowers t) := by
        have h1 : Nat.card ↥φm.range = Nat.card ((↥K × ↥(Subgroup.zpowers t)) ⧸ φm.ker) :=
          (Nat.card_congr (QuotientGroup.quotientKerEquivRange φm).toEquiv).symm
        rw [hφm_range, Subgroup.card_top] at h1
        have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup φm.ker
        rw [Nat.card_prod, ← h1] at h2
        rw [h2]
        exact Nat.le_mul_of_pos_right _ Nat.card_pos
      have hz_le : Nat.card ↥(Subgroup.zpowers t) ≤ p := by
        rw [Nat.card_zpowers]
        exact Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one (hq_pow t))
      change Nat.card ↥(Subgroup.closure (↑(insert t T') : Set Q)) ≤ p ^ (insert t T').card
      rw [hsup, Finset.card_insert_of_notMem ht, pow_succ]
      exact hhle.trans (Nat.mul_le_mul ih hz_le)
  calc Nat.card Q = Nat.card ↥(⊤ : Subgroup Q) := (Subgroup.card_top).symm
    _ = Nat.card ↥(Subgroup.closure (S.image π : Set Q)) := by rw [hS_gen]
    _ ≤ p ^ (S.image π).card := hcard_le_pow (S.image π)
    _ ≤ p ^ S.card := Nat.pow_le_pow_right hp.pos Finset.card_image_le

private def subgroupMulEquivOfEq {G : Type*} [Group G] {H K : Subgroup G}
    (h : H = K) : ↥H ≃* ↥K where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  map_mul' _ _ := rfl

private lemma normal_map_characteristic_of_normal {G : Type*} [Group G] {H : Subgroup G}
    [H.Normal] {K : Subgroup H} (hK : K.Characteristic) : (K.map H.subtype).Normal :=
  ⟨fun _ hy g ↦ by
    obtain ⟨m, hm, rfl⟩ := Subgroup.mem_map.mp hy
    exact Subgroup.mem_map.mpr ⟨MulAut.conjNormal g m,
      (SetLike.ext_iff.mp (hK.fixed (MulAut.conjNormal g)) m).mpr hm, rfl⟩⟩

private lemma eq_sup_zpowers_of_prime_index_local {p : ℕ} (hp : p.Prime) {G : Type*} [Group G]
    [Finite G] {K H : Subgroup G} (hKH : K ≤ H) {x : G} (hx : x ∈ H) (hx_not : x ∉ K)
    (hcard : Nat.card ↥H = p * Nat.card ↥K) : H = K ⊔ Subgroup.zpowers x := by
  have hle : K ⊔ Subgroup.zpowers x ≤ H := sup_le hKH (Subgroup.zpowers_le.mpr hx)
  have hlt : Nat.card ↥K < Nat.card ↥(K ⊔ Subgroup.zpowers x) :=
    lt_of_le_of_ne (Subgroup.card_le_of_le le_sup_left) fun heq ↦ hx_not
      ((Subgroup.eq_of_le_of_card_ge le_sup_left heq.ge) ▸
        Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
  obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le (le_sup_left : K ≤ K ⊔ Subgroup.zpowers x)
  have hm_dvd : m ∣ p := (mul_dvd_mul_iff_left Nat.card_pos.ne').mp <| by
    have h := Subgroup.card_dvd_of_le hle; rw [hm, hcard] at h; simpa [mul_comm] using h
  rcases hp.eq_one_or_self_of_dvd m hm_dvd with rfl | rfl
  · rw [mul_one] at hm; exact absurd hm.symm hlt.ne
  · exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hcard, hm, mul_comm])).symm

private lemma mem_of_pow_prime_mem_of_zpow_mem_local {p : ℕ} (hp : p.Prime) {G : Type*}
    [Group G] {N : Subgroup G} {y : G} {C : ℤ} (hndvd : ¬ (p : ℤ) ∣ C)
    (hp_mem : y ^ p ∈ N) (hC_mem : y ^ C ∈ N) : y ∈ N := by
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hndvd
  have hy : y = (y ^ p) ^ a * (y ^ C) ^ b := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm (p : ℤ), mul_comm C, hab,
      zpow_one]
  exact hy ▸ mul_mem (zpow_mem hp_mem a) (zpow_mem hC_mem b)

private lemma exists_maximalClassSeries_diff_local {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsMaximalClassPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n)
    {j : ℕ} (hj : j < n) :
    ∃ u ∈ Group.maximalClassSeries G j, u ∉ Group.maximalClassSeries G (j + 1) := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  refine IsConcreteLE.not_le_iff_exists.mp fun hle ↦ ?_
  have hc := Subgroup.card_le_of_le hle
  rw [hG.natCard_maximalClassSeries hcard hn (by omega),
    hG.natCard_maximalClassSeries hcard hn (by omega)] at hc
  have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hc; omega

private lemma commutatorElement_pow_left_of_commute {G : Type*} [Group G] {a b : G}
    (hc : Commute a ⁅a, b⁆) (n : ℕ) : ⁅a ^ n, b⁆ = ⁅a, b⁆ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', commutatorElement_mul_left_eq_conj_mul]
    have hconj : a * ⁅a ^ n, b⁆ * a⁻¹ = ⁅a ^ n, b⁆ := by
      have hca : Commute a ⁅a ^ n, b⁆ := by rw [ih]; exact hc.pow_right n
      rw [hca.eq]; group
    rw [hconj, ih, pow_succ]

private lemma commutatorElement_zpow_left_of_commute {G : Type*} [Group G] {a b : G}
    (hc : Commute a ⁅a, b⁆) (k : ℤ) : ⁅a ^ k, b⁆ = ⁅a, b⁆ ^ k := by
  cases k with
  | ofNat n => simpa using commutatorElement_pow_left_of_commute hc n
  | negSucc n =>
    simp only [zpow_negSucc]
    rw [show ⁅(a ^ (n + 1))⁻¹, b⁆ = (a ^ (n + 1))⁻¹ * ⁅a ^ (n + 1), b⁆⁻¹ * a ^ (n + 1) by
      simp [commutatorElement_def, mul_assoc]]
    rw [commutatorElement_pow_left_of_commute hc (n + 1)]
    have hcom : Commute (a ^ (n + 1)) (⁅a, b⁆ ^ (n + 1))⁻¹ :=
      ((hc.pow_left (n + 1)).pow_right (n + 1)).inv_right
    rw [hcom.inv_left.eq]
    group

private lemma commutatorElement_zpow_right_of_commute {G : Type*} [Group G] {a b : G}
    (hc : Commute b ⁅a, b⁆) (k : ℤ) : ⁅a, b ^ k⁆ = ⁅a, b⁆ ^ k := by
  have hc' : Commute b ⁅b, a⁆ := by
    rw [← commutatorElement_inv a b]; exact hc.inv_right
  have h := commutatorElement_zpow_left_of_commute hc' k
  rw [← commutatorElement_inv (b ^ k) a, h, ← commutatorElement_inv b a, inv_zpow]

private lemma card_subgroup_le_prime_pow_of_closure {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] {A : Subgroup G} (hA_ab : IsMulCommutative ↥A) {S : Finset G}
    (hgen : A = Subgroup.closure (S : Set G)) {B : Subgroup G} (hBA : B ≤ A)
    (hBp : ∀ b ∈ B, b ^ p = 1) : Nat.card ↥B ≤ p ^ S.card := by
  classical
  let _ := Fintype.ofFinite ↥A
  have hp : p.Prime := Fact.out
  let S' : Finset ↥A := Finset.univ.filter (fun x : ↥A ↦ (x : G) ∈ S)
  have hS'_card : S'.card ≤ S.card := by
    calc S'.card = (S'.image (fun x : ↥A ↦ (x : G))).card :=
          (Finset.card_image_of_injective S' Subtype.coe_injective).symm
      _ ≤ S.card := Finset.card_le_card fun g hg ↦ by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
          exact (Finset.mem_filter.mp hx).2
  have hS'_gen : Subgroup.closure (S' : Set ↥A) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hxA : x.1 ∈ Subgroup.closure (S : Set G) := hgen ▸ x.2
    have hmap : (Subgroup.closure (S' : Set ↥A)).map A.subtype = Subgroup.closure (S : Set G) := by
      rw [MonoidHom.map_closure]
      congr 1
      ext g
      simp only [Finset.mem_coe, Set.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (Finset.mem_filter.mp hy).2
      · intro hg
        exact ⟨⟨g, hgen ▸ Subgroup.subset_closure hg⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩
    have hx_map : x.1 ∈ (Subgroup.closure (S' : Set ↥A)).map A.subtype := hmap ▸ hxA
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx_map
    exact Subtype.ext hyx ▸ hy
  let Ω₁ : Subgroup ↥A :=
    { carrier := {x : ↥A | x ^ p = 1}
      one_mem' := one_pow p
      mul_mem' := fun {x y} hx hy ↦ by
        change (x * y) ^ p = 1
        rw [(show Commute x y from mul_comm' x y).mul_pow, hx, hy, mul_one]
      inv_mem' := fun hx ↦ by change (_⁻¹) ^ p = 1; rw [inv_pow, hx, inv_one] }
  have hB_le : B.subgroupOf A ≤ Ω₁ := fun ⟨b, _⟩ hb ↦
    Subtype.ext (hBp b hb)
  calc Nat.card ↥B = Nat.card ↥(B.subgroupOf A) :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hBA).toEquiv.symm
    _ ≤ Nat.card ↥Ω₁ := Subgroup.card_le_of_le hB_le
    _ = Nat.card (↥A ⧸ (⊤ : Subgroup ↥A).agemo p 1) :=
        (@hom_pow_prime_card_omega_one_le p _ ↥A _ _ hA_ab).symm
    _ ≤ p ^ S'.card := agemo_quotient_card_le_of_fg hS'_gen
    _ ≤ p ^ S.card := Nat.pow_le_pow_right hp.pos hS'_card

private lemma center_map_normal_of_normal {G : Type*} [Group G] {H : Subgroup G} [H.Normal] :
    ((Subgroup.center ↥H).map H.subtype).Normal := by
  refine ⟨fun z hz g ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hz
  refine Subgroup.mem_map.mpr ⟨MulAut.conjNormal g u, Subgroup.mem_center_iff.mpr fun y ↦ ?_, rfl⟩
  have hy := Subgroup.mem_center_iff.mp hu ((MulAut.conjNormal g).symm y)
  have hy' := congrArg (MulAut.conjNormal g) hy
  simpa [map_mul] using hy'

private lemma center_closure_pair_of_commutator_central {G : Type*} [Group G] [Finite G]
    {s₁ y : G} (hne : ⁅s₁, y⁆ ≠ 1)
    (hcent_s1 : Commute s₁ ⁅s₁, y⁆) (hcent_y : Commute y ⁅s₁, y⁆) :
    let H := Subgroup.closure ({s₁, y} : Set G)
    let z₀ := ⁅s₁, y⁆
    let q := orderOf z₀
    ¬ IsMulCommutative ↥H ∧
      (Subgroup.center ↥H).map H.subtype = Subgroup.closure ({s₁ ^ q, y ^ q, z₀} : Set G) := by
  intro H z₀ q
  have hH_nonab : ¬ IsMulCommutative ↥H := fun hab ↦ hne <|
    commutatorElement_eq_one_iff_mul_comm.mpr
    (congrArg Subtype.val <| mul_comm'
      (⟨s₁, Subgroup.subset_closure (by simp)⟩ : ↥H)
      ⟨y, Subgroup.subset_closure (by simp)⟩)
  have hs1H : s₁ ∈ H := Subgroup.subset_closure (by simp)
  have hyH : y ∈ H := Subgroup.subset_closure (by simp)
  have hz0H : z₀ ∈ H := H.mul_mem (H.mul_mem (H.mul_mem hs1H hyH) (H.inv_mem hs1H)) (H.inv_mem hyH)
  let hs1 : ↥H := ⟨s₁, hs1H⟩
  let hy : ↥H := ⟨y, hyH⟩
  let hz0 : ↥H := ⟨z₀, hz0H⟩
  have hz0_cent : hz0 ∈ Subgroup.center ↥H := Subgroup.mem_center_iff.mpr fun w ↦ Subtype.ext <| by
    change w.1 * z₀ = z₀ * w.1
    have hw : w.1 ∈ Subgroup.closure ({s₁, y} : Set G) := w.2
    suffices h : w.1 ∈ Subgroup.centralizer ({z₀} : Set G) from
      (Subgroup.mem_centralizer_iff.mp h z₀ rfl).symm
    have hcl : H ≤ Subgroup.centralizer ({z₀} : Set G) := by
      rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact Subgroup.mem_centralizer_iff.mpr fun u hu ↦
          Set.mem_singleton_iff.mp hu ▸ hcent_s1.symm.eq
      · exact Subgroup.mem_centralizer_iff.mpr fun u hu ↦
          Set.mem_singleton_iff.mp hu ▸ hcent_y.symm.eq
    exact hcl hw
  have hs1q_cent : hs1 ^ q ∈ Subgroup.center ↥H := Subgroup.mem_center_iff.mpr fun w ↦
    Subtype.ext <| by
      change w.1 * s₁ ^ q = s₁ ^ q * w.1
      have hcomm_wy : Commute (s₁ ^ q) y := by
        rw [← commutatorElement_eq_one_iff_commute, ← zpow_natCast,
          commutatorElement_zpow_left_of_commute hcent_s1 q, zpow_natCast, pow_orderOf_eq_one]
      have hcomm_ws : Commute (s₁ ^ q) s₁ := Commute.pow_left rfl q
      suffices h : w.1 ∈ Subgroup.centralizer ({s₁ ^ q} : Set G) from
        (Subgroup.mem_centralizer_iff.mp h (s₁ ^ q) rfl).symm
      have hcl : H ≤ Subgroup.centralizer ({s₁ ^ q} : Set G) := by
        rw [Subgroup.closure_le]
        rintro g (rfl | rfl)
        · exact Subgroup.mem_centralizer_iff.mpr fun u hu ↦
            Set.mem_singleton_iff.mp hu ▸ hcomm_ws.eq
        · exact Subgroup.mem_centralizer_iff.mpr fun u hu ↦
            Set.mem_singleton_iff.mp hu ▸ hcomm_wy.eq
      exact hcl w.2
  have hyq_cent : hy ^ q ∈ Subgroup.center ↥H := Subgroup.mem_center_iff.mpr fun w ↦
    Subtype.ext <| by
      change w.1 * y ^ q = y ^ q * w.1
      have hcomm_ws : Commute s₁ (y ^ q) := by
        rw [← commutatorElement_eq_one_iff_commute, ← zpow_natCast,
          commutatorElement_zpow_right_of_commute hcent_y q, zpow_natCast, pow_orderOf_eq_one]
      have hcomm_wy : Commute (y ^ q) y := Commute.pow_left rfl q
      suffices h : w.1 ∈ Subgroup.centralizer ({y ^ q} : Set G) from
        (Subgroup.mem_centralizer_iff.mp h (y ^ q) rfl).symm
      have hcl : H ≤ Subgroup.centralizer ({y ^ q} : Set G) := by
        rw [Subgroup.closure_le]
        rintro g (rfl | rfl)
        · exact Subgroup.mem_centralizer_iff.mpr fun u hu ↦
            Set.mem_singleton_iff.mp hu ▸ hcomm_ws.symm.eq
        · exact Subgroup.mem_centralizer_iff.mpr fun u hu ↦
            Set.mem_singleton_iff.mp hu ▸ hcomm_wy.eq
      exact hcl w.2
  refine ⟨hH_nonab, le_antisymm ?_ ?_⟩
  · intro w hw
    obtain ⟨w', hw'_cent, rfl⟩ := Subgroup.mem_map.mp hw
    let N0 : Subgroup ↥H := Subgroup.zpowers hz0
    have hN0_le : N0 ≤ Subgroup.center ↥H := Subgroup.zpowers_le.mpr hz0_cent
    have hN0_norm : N0.Normal := Subgroup.normal_of_le_center hN0_le
    let π := QuotientGroup.mk' N0
    have hQ_gen : Subgroup.closure ({π hs1, π hy} : Set (↥H ⧸ N0)) = ⊤ := by
      rw [← Set.image_pair, ← MonoidHom.map_closure]
      have hcl : Subgroup.closure ({hs1, hy} : Set ↥H) = ⊤ := by
        refine eq_top_iff.mpr fun u _ ↦ ?_
        have hmap : (Subgroup.closure ({hs1, hy} : Set ↥H)).map H.subtype = H := by
          rw [MonoidHom.map_closure]
          simp [H, hs1, hy]
        have hu' : u.1 ∈ (Subgroup.closure ({hs1, hy} : Set ↥H)).map H.subtype :=
          hmap.symm ▸ u.2
        obtain ⟨v, hv, hvu⟩ := Subgroup.mem_map.mp hu'
        exact Subtype.ext hvu ▸ hv
      rw [hcl, Subgroup.map_top, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N0)]
    have hQ_comm : Commute (π hs1) (π hy) := by
      rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers hz0)
    have hQ_ab : IsMulCommutative (↥H ⧸ N0) :=
      isMulCommutative_of_closure_pair_commute hQ_gen hQ_comm
    have hQ_sup : Subgroup.zpowers (π hs1) ⊔ Subgroup.zpowers (π hy) = ⊤ := by
      rw [← hQ_gen]
      refine le_antisymm (sup_le (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
        (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))) ?_
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
      · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    have hπw : π w' ∈ Subgroup.zpowers (π hs1) ⊔ Subgroup.zpowers (π hy) :=
      hQ_sup.symm ▸ Subgroup.mem_top (π w')
    rw [← SetLike.mem_coe, Subgroup.normal_mul] at hπw
    obtain ⟨u₁, hu1, u₂, hu2, hw'_eq⟩ := Set.mem_mul.mp hπw
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu1
    obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu2
    have hquot : ((hs1 ^ a * hy ^ b)⁻¹ * w') ∈ N0 := by
      refine (QuotientGroup.eq_one_iff _).mp ?_
      change π ((hs1 ^ a * hy ^ b)⁻¹ * w') = 1
      rw [map_mul, map_inv, map_mul, map_zpow, map_zpow, hw'_eq, inv_mul_cancel]
    obtain ⟨c, hc⟩ := Subgroup.mem_zpowers_iff.mp hquot
    have hw'_repr : w' = hs1 ^ a * hy ^ b * hz0 ^ c := by
      have h1 := congrArg (fun t ↦ (hs1 ^ a * hy ^ b) * t) hc
      simpa [mul_assoc] using h1.symm
    have hwy : w'.1 * y = y * w'.1 :=
      (congrArg Subtype.val (Subgroup.mem_center_iff.mp hw'_cent hy)).symm
    have hws : s₁ * w'.1 = w'.1 * s₁ :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hw'_cent hs1)
    have hzc_y : Commute (z₀ ^ c) y := (hcent_y.symm).zpow_left c
    have hzc_s : Commute s₁ (z₀ ^ c) := hcent_s1.zpow_right c
    have hs1a_y : s₁ ^ a * y = y * s₁ ^ a := by
      have hw1 : w'.1 = s₁ ^ a * y ^ b * z₀ ^ c := congrArg Subtype.val hw'_repr
      rw [hw1] at hwy
      have hybc : (y ^ b * z₀ ^ c) * y = y * (y ^ b * z₀ ^ c) := by
        have hyb : Commute (y ^ b) y := Commute.zpow_left rfl b
        calc (y ^ b * z₀ ^ c) * y = y ^ b * (z₀ ^ c * y) := mul_assoc _ _ _
          _ = y ^ b * (y * z₀ ^ c) := by rw [hzc_y.eq]
          _ = (y ^ b * y) * z₀ ^ c := (mul_assoc _ _ _).symm
          _ = (y * y ^ b) * z₀ ^ c := by rw [hyb.eq]
          _ = y * (y ^ b * z₀ ^ c) := mul_assoc _ _ _
      have heq : (s₁ ^ a * y) * (y ^ b * z₀ ^ c) = (y * s₁ ^ a) * (y ^ b * z₀ ^ c) := by
        calc (s₁ ^ a * y) * (y ^ b * z₀ ^ c)
            = s₁ ^ a * (y * (y ^ b * z₀ ^ c)) := mul_assoc _ _ _
          _ = s₁ ^ a * ((y ^ b * z₀ ^ c) * y) := by rw [← hybc]
          _ = (s₁ ^ a * y ^ b * z₀ ^ c) * y := by group
          _ = y * (s₁ ^ a * y ^ b * z₀ ^ c) := hwy
          _ = (y * s₁ ^ a) * (y ^ b * z₀ ^ c) := by group
      exact mul_right_cancel heq
    have hs1_yb : s₁ * y ^ b = y ^ b * s₁ := by
      have hw1 : w'.1 = s₁ ^ a * y ^ b * z₀ ^ c := congrArg Subtype.val hw'_repr
      rw [hw1] at hws
      have hs1a_s : s₁ * s₁ ^ a = s₁ ^ a * s₁ := (Commute.zpow_right rfl a).eq
      have heq : s₁ ^ a * (s₁ * y ^ b) * z₀ ^ c = s₁ ^ a * (y ^ b * s₁) * z₀ ^ c := by
        calc s₁ ^ a * (s₁ * y ^ b) * z₀ ^ c
            = (s₁ ^ a * s₁) * y ^ b * z₀ ^ c := by group
          _ = (s₁ * s₁ ^ a) * y ^ b * z₀ ^ c := by rw [hs1a_s]
          _ = s₁ * (s₁ ^ a * y ^ b * z₀ ^ c) := by group
          _ = (s₁ ^ a * y ^ b * z₀ ^ c) * s₁ := hws
          _ = s₁ ^ a * y ^ b * (z₀ ^ c * s₁) := by group
          _ = s₁ ^ a * y ^ b * (s₁ * z₀ ^ c) := by rw [← hzc_s.eq]
          _ = s₁ ^ a * (y ^ b * s₁) * z₀ ^ c := by group
      exact mul_left_cancel (mul_right_cancel heq)
    have hza : z₀ ^ a = 1 := by
      rw [← commutatorElement_zpow_left_of_commute hcent_s1 a,
        commutatorElement_eq_one_iff_mul_comm]
      exact hs1a_y
    have hzb : z₀ ^ b = 1 := by
      rw [← commutatorElement_zpow_right_of_commute hcent_y b,
        commutatorElement_eq_one_iff_mul_comm]
      exact hs1_yb
    obtain ⟨a', rfl⟩ := orderOf_dvd_iff_zpow_eq_one.mpr hza
    obtain ⟨b', rfl⟩ := orderOf_dvd_iff_zpow_eq_one.mpr hzb
    have hw1 : w'.1 = (s₁ ^ q) ^ a' * (y ^ q) ^ b' * z₀ ^ c := by
      have hw0 := congrArg Subtype.val hw'_repr
      simpa [q, Subgroup.coe_mul, Subgroup.coe_zpow, zpow_mul, zpow_natCast] using hw0
    change w'.1 ∈ Subgroup.closure ({s₁ ^ q, y ^ q, z₀} : Set G)
    rw [hw1]
    refine mul_mem (mul_mem ?_ ?_) ?_
    · exact zpow_mem (Subgroup.subset_closure (by simp)) a'
    · exact zpow_mem (Subgroup.subset_closure (by simp)) b'
    · exact zpow_mem (Subgroup.subset_closure (by simp)) c
  · rw [Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl)
    · exact Subgroup.mem_map.mpr ⟨hs1 ^ q, hs1q_cent, by simp [hs1]⟩
    · exact Subgroup.mem_map.mpr ⟨hy ^ q, hyq_cent, by simp [hy]⟩
    · exact Subgroup.mem_map.mpr ⟨hz0, hz0_cent, rfl⟩

private lemma firstTwoStepCentralizer_abelian_of_ge_five {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∀ n : ℕ, 4 ≤ n → ∀ {G : Type u} [Group G],
      IsMaximalClassPGroup p G → IsCGZGroup p G → Nat.card G = p ^ n →
        IsMulCommutative ↥(Group.firstTwoStepCentralizer G) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by omega
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn4 G _ hG hCGZ hcard
    classical
    have : Finite G := hG.finite
    have : Group.IsNilpotent G := hG.isNilpotent
    rcases eq_or_lt_of_le hn4 with rfl | hn5
    · exact hG.isMulCommutative_firstTwoStepCentralizer_of_natCard_eq_pow_four hcard
    · let G₁ := Group.firstTwoStepCentralizer G
      let G₂ := Group.maximalClassSeries G 2
      have hG2_eq : G₂ = commutator G := Group.maximalClassSeries_two G
      have hG2_le_G1 : G₂ ≤ G₁ := hG2_eq ▸ Group.commutator_le_firstTwoStepCentralizer G
      have hG2_ab : IsMulCommutative ↥G₂ := by
        by_cases hnp1 : n ≤ p + 1
        · have hag2 : G₂.agemo p 1 = ⊥ := by
            rw [hG2_eq, ← Subgroup.top_lowerCentralSeries_one]
            have hle := hG.agemo_lowerCentralSeries_le_lowerCentralSeries_min (by omega) hcard
              (by omega) le_rfl
            rw [min_eq_right (by omega), ← hG.nilpotencyClass_eq_of_natCard_eq_pow hcard,
              Subgroup.lowerCentralSeries_nilpotencyClass] at hle
            exact le_bot_iff.mp hle
          by_contra hG2_nonab
          obtain ⟨K0, hK0_nonab, hK0_min⟩ := exists_minimal_nonabelian_subgroup hG2_nonab
          let K := K0.map G₂.subtype
          let eK : ↥K0 ≃* ↥K := Subgroup.equivMapOfInjective K0 G₂.subtype G₂.subtype_injective
          have hK_nonab : ¬ IsMulCommutative ↥K := fun hc ↦ hK0_nonab
            ⟨⟨fun a b ↦ eK.injective (by rw [map_mul, map_mul, mul_comm' (eK a) (eK b)])⟩⟩
          have hK_min : ∀ L : Subgroup ↥K, L < ⊤ → IsMulCommutative ↥L := fun L hL ↦ by
            let L0 : Subgroup ↥K0 := L.comap eK.toMonoidHom
            have hL0_lt : L0 < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hL.ne <|
              eq_top_iff.mpr fun x _ ↦ by
                have hx : eK.symm x ∈ L0 := htop.symm ▸ Subgroup.mem_top _
                simpa [L0] using hx
            let L0' := L0.map K0.subtype
            have hL0'_lt : L0' < K0 := lt_of_le_of_ne (Subgroup.map_subtype_le L0) fun heq ↦
              hL0_lt.ne <| eq_top_iff.mpr fun x _ ↦ by
                have hx : x.1 ∈ L0' := heq.symm ▸ x.2
                obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx
                exact Subtype.ext hyx ▸ hy
            have hL0'_ab := hK0_min L0' hL0'_lt
            refine ⟨⟨fun a b ↦ Subtype.ext <| eK.symm.injective <| Subtype.ext ?_⟩⟩
            have haL0 : eK.symm a.1 ∈ L0 := by simp [L0, a.2]
            have hbL0 : eK.symm b.1 ∈ L0 := by simp [L0, b.2]
            have ha' : (eK.symm a.1).1 ∈ L0' := Subgroup.mem_map.mpr ⟨eK.symm a.1, haL0, rfl⟩
            have hb' : (eK.symm b.1).1 ∈ L0' := Subgroup.mem_map.mpr ⟨eK.symm b.1, hbL0, rfl⟩
            have hmul := congrArg Subtype.val
              (@mul_comm' _ _ hL0'_ab ⟨_, ha'⟩ ⟨_, hb'⟩)
            simpa only [map_mul, Subgroup.coe_mul] using hmul
          have hK_pow : ∀ x : ↥K, x ^ p = 1 := fun x ↦ Subtype.ext <| by
            have hxG2 : (x : G) ∈ G₂ := by
              obtain ⟨y, -, hyx⟩ := Subgroup.mem_map.mp x.2
              exact hyx ▸ y.2
            have hxp : (x : G) ^ p ∈ G₂.agemo p 1 := by
              simpa only [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1) hxG2
            rw [hag2, Subgroup.mem_bot] at hxp
            exact hxp
          have hK_le_G2 : K ≤ G₂ := Subgroup.map_subtype_le K0
          obtain ⟨hK_card, hK_max, hZK_card⟩ := minimal_nonabelian_of_exponent_prime_card_cube
            (hG.isPGroup.to_subgroup K) hK_nonab hK_min hK_pow
          let Z2 := Subgroup.upperCentralSeries G 2
          have hZ2_card : Nat.card ↥Z2 = p ^ 2 := hG.natCard_upperCentralSeries hcard (by omega)
          have hZ2_comm_G2 : ⁅Z2, G₂⁆ = ⊥ := by
            have hleZ : ⁅Z2, (⊤ : Subgroup G)⁆ ≤ Subgroup.center G := by
              rw [← Subgroup.upperCentralSeries_one, Subgroup.commutator_le]
              intro u hu v _
              exact Subgroup.mem_upperCentralSeries_succ_iff.mp hu v
            have hleZ' : ⁅(⊤ : Subgroup G), Z2⁆ ≤ Subgroup.center G := by
              rwa [Subgroup.commutator_comm]
            have hrot1 : ⁅⁅(⊤ : Subgroup G), Z2⁆, (⊤ : Subgroup G)⁆ ≤ ⊥ :=
              Subgroup.commutator_le.mpr fun a ha g _ ↦ Subgroup.mem_bot.mpr <|
                commutatorElement_eq_one_iff_mul_comm.mpr
                  (Subgroup.mem_center_iff.mp (hleZ' ha) g).symm
            have hrot2 : ⁅⁅Z2, (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆ ≤ ⊥ :=
              Subgroup.commutator_le.mpr fun a ha g _ ↦ Subgroup.mem_bot.mpr <|
                commutatorElement_eq_one_iff_mul_comm.mpr
                  (Subgroup.mem_center_iff.mp (hleZ ha) g).symm
            rw [hG2_eq, _root_.commutator_def, Subgroup.commutator_comm]
            exact le_bot_iff.mp (Subgroup.commutator_commutator_le_of_rotate hrot1 hrot2)
          have hZ2_le_centK : Z2 ≤ Subgroup.centralizer (K : Set G) := fun z hz ↦
            Subgroup.mem_centralizer_iff.mpr fun k hk ↦ by
              exact (commutatorElement_eq_one_iff_mul_comm.mp <| Subgroup.mem_bot.mp <|
                hZ2_comm_G2 ▸ Subgroup.commutator_mem_commutator hz (hK_le_G2 hk)).symm
          have hZ2_le_ZK : Z2 ≤ (Subgroup.center ↥K).map K.subtype := by
            rw [← hCGZ.2.2.2 K hK_nonab]; exact hZ2_le_centK
          have hle_card := Subgroup.card_le_of_le hZ2_le_ZK
          rw [Nat.card_congr (Subgroup.equivMapOfInjective (Subgroup.center ↥K) K.subtype
            K.subtype_injective).toEquiv.symm, hZ2_card, hZK_card] at hle_card
          have hp_gt : 1 < p := hp.one_lt
          nlinarith
        · have hn_gt : p + 1 < n := by omega
          obtain ⟨hG1_coatom, hG1_not_max, hcount, hall_other, -⟩ :=
            maximalSubgroups_partition_of_prime_add_one_lt hp3 hG hcard (by omega)
          have hex_other : ∃ M : Subgroup G, IsCoatom M ∧ M ≠ G₁ := by
            by_contra! hall
            have : ∀ M : {M : Subgroup G | IsCoatom M}, M = ⟨G₁, hG1_coatom⟩ := fun M ↦
              Subtype.ext (hall M.1 M.2)
            have hle1 : Nat.card {M : Subgroup G | IsCoatom M} ≤ 1 := by
              rw [Finite.card_le_one_iff_subsingleton]
              exact ⟨fun a b ↦ (this a).trans (this b).symm⟩
            omega
          obtain ⟨M, hM_coatom, hM_ne⟩ := hex_other
          have hM_max : IsMaximalClassPGroup p M := hall_other M hM_coatom hM_ne
          have hM_nonab : ¬ IsMulCommutative ↥M := hM_max.not_isMulCommutative
          have hM_cgz : IsCGZGroup p ↥M := isCGZGroup_of_subgroup hCGZ hM_nonab
          have hM_card : Nat.card ↥M = p ^ (n - 1) := by
            obtain ⟨-, hM_idx⟩ := hG.isPGroup.normal_and_index_eq_prime_of_isCoatom hM_coatom
            have hmul := M.card_mul_index
            rw [hcard, hM_idx, show p ^ n = p ^ (n - 1) * p by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at hmul
            exact Nat.eq_of_mul_eq_mul_right hp.pos hmul
          have hM1_ab : IsMulCommutative ↥(Group.firstTwoStepCentralizer M) :=
            ih (n - 1) (by omega) (by omega) hM_max hM_cgz hM_card
          obtain ⟨-, -, hM1_frat, _, _⟩ := firstTwoStepCentralizer_coatom_eq_frattini_and_inf hG
            (hcard ▸ Nat.pow_lt_pow_right hp.one_lt (by omega : 4 < n)) hM_coatom hM_max
          have hM1_eq : (Group.firstTwoStepCentralizer M).map M.subtype = G₂ := by
            rw [hM1_frat, hG.frattini_eq_commutator, hG2_eq]
          let eM1 : ↥(Group.firstTwoStepCentralizer M) ≃* ↥G₂ :=
            (Subgroup.equivMapOfInjective (Group.firstTwoStepCentralizer M) M.subtype
              M.subtype_injective).trans (subgroupMulEquivOfEq hM1_eq)
          exact ⟨⟨fun a b ↦ eM1.symm.injective
            (by rw [map_mul, map_mul, mul_comm' (eM1.symm a) (eM1.symm b)])⟩⟩
      by_contra hG1_nonab
      have hG1_norm : G₁.Normal := inferInstance
      let Z₁ : Subgroup G := (Subgroup.center ↥G₁).map G₁.subtype
      have hZ1_norm : Z₁.Normal := center_map_normal_of_normal
      have hZ1_le_G1 : Z₁ ≤ G₁ := Subgroup.map_subtype_le (Subgroup.center ↥G₁)
      have hZ_le_Z1 : Subgroup.center G ≤ Z₁ := fun z hz ↦ by
        have hzG2 : z ∈ G₂ := by
          rw [← hG.maximalClassSeries_pred_eq_center hcard] at hz
          exact Group.maximalClassSeries_antitone G (by omega : 2 ≤ n - 1) hz
        exact Subgroup.mem_map.mpr ⟨⟨z, hG2_le_G1 hzG2⟩, Subgroup.mem_center_iff.mpr fun y ↦
          Subtype.ext (Subgroup.mem_center_iff.mp hz y.1), rfl⟩
      have hZ1_lt_G1 : Z₁ < G₁ := lt_of_le_of_ne hZ1_le_G1 fun heq ↦ hG1_nonab <|
        ⟨⟨fun a b ↦ by
          have ha : a.1 ∈ Z₁ := heq.symm ▸ a.2
          obtain ⟨u, hu, hua⟩ := Subgroup.mem_map.mp ha
          have hua' : (u : G) = (a : G) := hua
          exact Subtype.ext <| by
            change a.1 * b.1 = b.1 * a.1
            rw [← hua']
            exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp hu b)).symm⟩⟩
      have hZ1_lt_G2 : Z₁ < G₂ := by
        have hnot_cyc : ¬ IsCyclic (↥G₁ ⧸ (Subgroup.center ↥G₁)) := fun hc ↦ hG1_nonab
          (isMulCommutative_of_isCyclic_quotient_center_self ↥G₁)
        have hZ1_ne_G2 : Z₁ ≠ G₂ := fun heq ↦ hnot_cyc <| by
          have hmul1 := (G₂.subgroupOf G₁).card_mul_index
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hG2_le_G1).toEquiv,
            hG.natCard_maximalClassSeries hcard (by omega) (by omega),
            hG.natCard_firstTwoStepCentralizer hcard (by omega),
            show p ^ (n - 1) = p ^ (n - 2) * p by rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]]
            at hmul1
          have hidx2 : (G₂.subgroupOf G₁).index = p :=
            Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hmul1
          have hsub_eq : Subgroup.center ↥G₁ = G₂.subgroupOf G₁ := by
            ext ⟨x, hx⟩
            refine ⟨fun hxc ↦ ?_, fun hx2 ↦ ?_⟩
            · have : x ∈ Z₁ := Subgroup.mem_map.mpr ⟨⟨x, hx⟩, hxc, rfl⟩
              rwa [heq] at this
            · have : x ∈ Z₁ := heq.symm ▸ hx2
              obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp this
              have hyx' : ⟨x, hx⟩ = y := Subtype.ext hyx.symm
              exact hyx' ▸ hy
          have : (G₂.subgroupOf G₁).Normal :=
            Subgroup.Normal.subgroupOf (Group.maximalClassSeries_normal G 2) G₁
          have hQ_cyc : IsCyclic (↥G₁ ⧸ G₂.subgroupOf G₁) :=
            isCyclic_of_prime_card (by rw [← Subgroup.index_eq_card, hidx2])
          exact isCyclic_of_surjective _
            (QuotientGroup.quotientMulEquivOfEq hsub_eq).symm.surjective
        by_contra hle
        have hnot_le : ¬ Z₁ ≤ G₂ := fun hle' ↦ hZ1_ne_G2 (hle'.eq_of_not_lt hle)
        obtain ⟨z, hzZ1, hzG2⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
        have hG1_sup : G₁ = G₂ ⊔ Subgroup.zpowers z := eq_sup_zpowers_of_prime_index_local hp
          hG2_le_G1 (hZ1_le_G1 hzZ1) hzG2 <| by
            rw [hG.natCard_firstTwoStepCentralizer hcard (by omega),
              hG.natCard_maximalClassSeries hcard (by omega) (by omega),
              show n - 1 = (n - 2) + 1 by omega, pow_succ, mul_comm]
        have hz_cent : ∀ w ∈ G₁, w * z = z * w := fun w hw ↦ by
          obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hzZ1
          exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hu ⟨w, hw⟩)
        exact hG1_nonab ⟨⟨fun a b ↦ Subtype.ext <| by
          have ha : a.1 ∈ G₂ ⊔ Subgroup.zpowers z := hG1_sup ▸ a.2
          have hb : b.1 ∈ G₂ ⊔ Subgroup.zpowers z := hG1_sup ▸ b.2
          rw [← SetLike.mem_coe, Subgroup.normal_mul] at ha hb
          obtain ⟨c₁, hc1, w₁, hw1, ha_eq⟩ := Set.mem_mul.mp ha
          obtain ⟨c₂, hc2, w₂, hw2, hb_eq⟩ := Set.mem_mul.mp hb
          obtain ⟨k₁, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw1
          obtain ⟨k₂, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw2
          have hc12 : c₁ * c₂ = c₂ * c₁ := congrArg Subtype.val
            (@mul_comm' _ _ hG2_ab ⟨c₁, hc1⟩ ⟨c₂, hc2⟩)
          have hz_c2 : z ^ k₁ * c₂ = c₂ * z ^ k₁ :=
            (Commute.zpow_left (hz_cent c₂ (hG2_le_G1 hc2)).symm k₁).eq
          have hc1_z : c₁ * z ^ k₂ = z ^ k₂ * c₁ :=
            (Commute.zpow_right (hz_cent c₁ (hG2_le_G1 hc1)) k₂).eq
          have hzz : z ^ k₁ * z ^ k₂ = z ^ k₂ * z ^ k₁ := Commute.zpow_zpow_self z k₁ k₂
          change a.1 * b.1 = b.1 * a.1
          rw [← ha_eq, ← hb_eq]
          calc (c₁ * z ^ k₁) * (c₂ * z ^ k₂)
              = c₁ * (z ^ k₁ * c₂) * z ^ k₂ := by simp only [mul_assoc]
            _ = (c₁ * c₂) * (z ^ k₁ * z ^ k₂) := by rw [hz_c2]; simp only [mul_assoc]
            _ = (c₂ * c₁) * (z ^ k₂ * z ^ k₁) := by rw [hc12, hzz]
            _ = c₂ * (c₁ * z ^ k₂) * z ^ k₁ := by simp only [mul_assoc]
            _ = (c₂ * z ^ k₂) * (c₁ * z ^ k₁) := by rw [hc1_z]; simp only [mul_assoc]⟩⟩
      obtain ⟨r, hr⟩ := (hG.isPGroup.to_subgroup Z₁).exists_card_eq
      have hr_ge1 : 1 ≤ r := by
        have hle := Subgroup.card_le_of_le hZ_le_Z1
        rw [hG.natCard_center, hr] at hle
        exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (by simpa using hle)
      have hr_lt : r < n - 2 := by
        have hlt_card : Nat.card ↥Z₁ < Nat.card ↥G₂ :=
          lt_of_le_of_ne (Subgroup.card_le_of_le hZ1_lt_G2.le) fun heq ↦ hZ1_lt_G2.ne
            (Subgroup.eq_of_le_of_card_ge hZ1_lt_G2.le heq.symm.le)
        rw [hr, hG.natCard_maximalClassSeries hcard (by omega) (by omega)] at hlt_card
        exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt_card
      let m := n - r
      have hm3 : 3 ≤ m := by omega
      have hm_le : m ≤ n - 1 := by omega
      have hZ1_eq_Gm : Z₁ = Group.maximalClassSeries G m := by
        have hZ1_idx : Z₁.index = p ^ m := by
          have hmul := Z₁.card_mul_index
          rw [hr, hcard,
            show p ^ n = p ^ r * p ^ m by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
            at hmul
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos r) hmul
        have hm_eq :
            Group.maximalClassSeries G m = (⊤ : Subgroup G).lowerCentralSeries (m - 1) := by
          have h' := Group.maximalClassSeries_add_two G (m - 2)
          rwa [show m - 2 + 2 = m by omega, show m - 2 + 1 = m - 1 by omega] at h'
        rw [hG.eq_lowerCentralSeries_of_normal_index_eq_pow hcard (by omega) (by omega) hZ1_idx,
          ← hm_eq]
      obtain ⟨s₁, hs1_G1, hs1_not_G2⟩ := exists_maximalClassSeries_diff_local hG hcard (by omega)
        (j := 1) (by omega)
      have hs1_G1' : s₁ ∈ G₁ := by
        have h := hs1_G1
        rwa [Group.maximalClassSeries_one] at h
      have hG1_sup : G₁ = G₂ ⊔ Subgroup.zpowers s₁ := eq_sup_zpowers_of_prime_index_local hp
        hG2_le_G1 hs1_G1' hs1_not_G2 <| by
          rw [hG.natCard_firstTwoStepCentralizer hcard (by omega),
            hG.natCard_maximalClassSeries hcard (by omega) (by omega),
            show n - 1 = (n - 2) + 1 by omega, pow_succ, mul_comm]
      have hG1_comm_G2 : ⁅G₁, G₂⁆ ≤ Group.maximalClassSeries G 4 := by
        rw [show (4 : ℕ) = 1 + 2 + 1 by rfl, Group.maximalClassSeries_add_two,
          show 1 + 2 = 3 by rfl]
        refine Subgroup.commutator_le.mpr fun a ha b hb ↦ ?_
        have hb' : b ∈ (⊤ : Subgroup G).lowerCentralSeries 1 :=
          (Subgroup.top_lowerCentralSeries_one (G := G)) ▸ hG2_eq ▸ hb
        simpa only [commutatorElement_inv] using
          inv_mem (Group.mem_firstTwoStepCentralizer_iff.mp ha b hb')
      have hG2_norm : G₂.Normal := Group.maximalClassSeries_normal G 2
      have hcomm_s1_G2 : ∀ a : G, a ∈ G₂ → ⁅s₁, a⁆ ∈ G₂ := fun a ha ↦ by
        rw [commutatorElement_def]
        exact mul_mem (hG2_norm.conj_mem a ha s₁) (inv_mem ha)
      let φ : ↥G₂ →* ↥G₂ :=
        { toFun := fun a ↦ ⟨⁅s₁, (a : G)⁆, hcomm_s1_G2 a.1 a.2⟩
          map_one' := Subtype.ext (commutatorElement_one_right s₁)
          map_mul' := fun a b ↦ Subtype.ext <| by
            change ⁅s₁, a.1 * b.1⁆ = ⁅s₁, a.1⁆ * ⁅s₁, b.1⁆
            have hv_mem : s₁ * b.1 * s₁⁻¹ ∈ G₂ := hG2_norm.conj_mem b.1 b.2 s₁
            have hvb_comm : (s₁ * b.1 * s₁⁻¹ * b.1⁻¹) * a.1⁻¹ =
                a.1⁻¹ * (s₁ * b.1 * s₁⁻¹ * b.1⁻¹) := congrArg Subtype.val
              (@mul_comm' _ _ hG2_ab ⟨s₁ * b.1 * s₁⁻¹ * b.1⁻¹,
                mul_mem hv_mem (inv_mem b.2)⟩ ⟨a.1⁻¹, inv_mem a.2⟩)
            calc ⁅s₁, a.1 * b.1⁆
                = (s₁ * a.1 * s₁⁻¹) * ((s₁ * b.1 * s₁⁻¹ * b.1⁻¹) * a.1⁻¹) := by group
              _ = (s₁ * a.1 * s₁⁻¹) * (a.1⁻¹ * (s₁ * b.1 * s₁⁻¹ * b.1⁻¹)) := by rw [hvb_comm]
              _ = ⁅s₁, a.1⁆ * ⁅s₁, b.1⁆ := by
                  simp only [commutatorElement_def, mul_assoc] }
      have hφ_ker : φ.ker = Z₁.subgroupOf G₂ := by
        ext ⟨a, ha⟩
        rw [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.mem_subgroupOf]
        change ⁅s₁, a⁆ = 1 ↔ a ∈ Z₁
        constructor
        · intro h1
          have hsa : s₁ * a = a * s₁ := commutatorElement_eq_one_iff_mul_comm.mp h1
          refine Subgroup.mem_map.mpr ⟨⟨a, hG2_le_G1 ha⟩, Subgroup.mem_center_iff.mpr fun w ↦
            Subtype.ext ?_, rfl⟩
          change w.1 * a = a * w.1
          have hw : w.1 ∈ G₂ ⊔ Subgroup.zpowers s₁ := hG1_sup ▸ w.2
          rw [← SetLike.mem_coe, Subgroup.normal_mul] at hw
          obtain ⟨c, hc, z, hz, hw_eq⟩ := Set.mem_mul.mp hw
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
          have hca : c * a = a * c :=
            congrArg Subtype.val (@mul_comm' _ _ hG2_ab ⟨c, hc⟩ ⟨a, ha⟩)
          have hsk : s₁ ^ k * a = a * s₁ ^ k := (Commute.zpow_left hsa k).eq
          rw [← hw_eq]
          calc (c * s₁ ^ k) * a = c * (s₁ ^ k * a) := mul_assoc _ _ _
            _ = c * (a * s₁ ^ k) := by rw [hsk]
            _ = (c * a) * s₁ ^ k := (mul_assoc _ _ _).symm
            _ = (a * c) * s₁ ^ k := by rw [hca]
            _ = a * (c * s₁ ^ k) := mul_assoc _ _ _
        · intro haZ1
          obtain ⟨u, hu, hua⟩ := Subgroup.mem_map.mp haZ1
          have hua' : (u : G) = a := hua
          have hcom := congrArg Subtype.val (Subgroup.mem_center_iff.mp hu ⟨s₁, hs1_G1'⟩)
          simp only [Subgroup.coe_mul] at hcom
          rw [hua'] at hcom
          exact commutatorElement_eq_one_iff_mul_comm.mpr hcom
      have hφ_range : φ.range.map G₂.subtype ≤ Group.maximalClassSeries G 4 := by
        rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
        exact hG1_comm_G2 (Subgroup.commutator_mem_commutator hs1_G1' a.2)
      have hm_le_n2 : m ≤ n - 2 := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv,
          Nat.card_congr (Subgroup.equivMapOfInjective φ.range G₂.subtype
            G₂.subtype_injective).toEquiv,
          hφ_ker,
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ1_lt_G2.le).toEquiv,
          hr, hG.natCard_maximalClassSeries hcard (by omega) (by omega : 2 ≤ n)] at hmul
        have hrange_le : Nat.card ↥(φ.range.map G₂.subtype) ≤ p ^ (n - 4) := by
          have hc := Subgroup.card_le_of_le hφ_range
          rwa [hG.natCard_maximalClassSeries hcard (by omega) (by omega : 4 ≤ n)] at hc
        have hmul' :
            Nat.card ↥(φ.range.map G₂.subtype) * p ^ r = p ^ (m - 2) * p ^ r := by
          rw [← hmul, ← pow_add, show m - 2 + r = n - 2 by omega]
        have hrange_eq : Nat.card ↥(φ.range.map G₂.subtype) = p ^ (m - 2) :=
          Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hmul'
        rw [hrange_eq] at hrange_le
        have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hrange_le
        omega
      have hZ1_cent : ∀ z ∈ Z₁, ∀ g ∈ G₁, z * g = g * z := fun z hz g hg ↦ by
        obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hz
        exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp hu ⟨g, hg⟩)).symm
      by_cases hnp1 : n ≤ p + 1
      · have hG1_p : IsPGroup p ↥G₁ := hG.isPGroup.to_subgroup G₁
        have hG1_reg : Group.IsRegularPGroup p ↥G₁ :=
          hG1_p.isRegularPGroup_of_natCard_le_pow_self <| by
            rw [hG.natCard_firstTwoStepCentralizer hcard (by omega)]
            exact Nat.pow_le_pow_right hp.pos (by omega)
        have hG2_pow_one : ∀ y ∈ G₂, y ^ p = 1 := fun y hy ↦ by
          have hag2 : G₂.agemo p 1 = ⊥ := by
            rw [hG2_eq, ← Subgroup.top_lowerCentralSeries_one]
            have hle := hG.agemo_lowerCentralSeries_le_lowerCentralSeries_min (by omega) hcard
              (by omega) le_rfl
            rw [min_eq_right (by omega), ← hG.nilpotencyClass_eq_of_natCard_eq_pow hcard,
              Subgroup.lowerCentralSeries_nilpotencyClass] at hle
            exact le_bot_iff.mp hle
          have hmem : y ^ p ∈ G₂.agemo p 1 := by
            simpa only [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1) hy
          exact Subgroup.mem_bot.mp (hag2 ▸ hmem)
        have hcomm_G1_le_G2 : commutator ↥G₁ ≤ G₂.subgroupOf G₁ := by
          have hmul1 := (G₂.subgroupOf G₁).card_mul_index
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hG2_le_G1).toEquiv,
            hG.natCard_maximalClassSeries hcard (by omega) (by omega),
            hG.natCard_firstTwoStepCentralizer hcard (by omega),
            show p ^ (n - 1) = p ^ (n - 2) * p by rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]]
            at hmul1
          have hidx2 : (G₂.subgroupOf G₁).index = p :=
            Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hmul1
          have hnorm2 : (G₂.subgroupOf G₁).Normal := Subgroup.Normal.subgroupOf hG2_norm G₁
          have hQ_cyc : IsCyclic (↥G₁ ⧸ G₂.subgroupOf G₁) :=
            isCyclic_of_prime_card (by rw [← Subgroup.index_eq_card, hidx2])
          simpa [QuotientGroup.ker_mk'] using
            Group.Abelianization.commutator_le_ker (QuotientGroup.mk' (G₂.subgroupOf G₁))
        have hag1 : (commutator ↥G₁).agemo p 1 = ⊥ := by
          rw [eq_bot_iff, Subgroup.agemo_le_iff]
          rintro x hx
          exact Subgroup.mem_bot.mpr <| by
            simpa only [pow_one] using Subtype.ext (hG2_pow_one x.1 (hcomm_G1_le_G2 hx))
        have hG1_mul_pow : ∀ x y : G, x ∈ G₁ → y ∈ G₁ → (x * y) ^ p = x ^ p * y ^ p :=
          fun x y hx hy ↦ congrArg Subtype.val
            (mul_pow_eq_of_isRegular_commutator_agemo_bot hG1_reg hag1 ⟨x, hx⟩ ⟨y, hy⟩)
        have hs1p_Z : s₁ ^ p ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g ↦ by
          have hcs : g * s₁ * g⁻¹ * s₁⁻¹ ∈ G₂ := by
            rw [← commutatorElement_def, hG2_eq, _root_.commutator_def]
            exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top s₁)
          have hconj : g * s₁ * g⁻¹ = s₁ * (s₁⁻¹ * (g * s₁ * g⁻¹)) := by group
          have hc2 : s₁⁻¹ * (g * s₁ * g⁻¹) ∈ G₂ := by
            simpa [mul_assoc] using (hG2_norm.conj_mem _ hcs s₁⁻¹)
          calc g * s₁ ^ p = (g * s₁ * g⁻¹) ^ p * g := by simp [conj_pow]
            _ = (s₁ * (s₁⁻¹ * (g * s₁ * g⁻¹))) ^ p * g := by conv_lhs => rw [hconj]
            _ = (s₁ ^ p * (s₁⁻¹ * (g * s₁ * g⁻¹)) ^ p) * g := by
                rw [hG1_mul_pow _ _ hs1_G1' (hG2_le_G1 hc2)]
            _ = s₁ ^ p * g := by rw [hG2_pow_one _ hc2, mul_one]
        have hs1pp_sub : (⟨s₁ ^ p, hs1p_Z⟩ : ↥(Subgroup.center G)) ^ p = 1 := by
          have h := pow_card_eq_one' (x := (⟨s₁ ^ p, hs1p_Z⟩ : ↥(Subgroup.center G)))
          rw [hG.natCard_center] at h
          exact h
        have hs1pp : (s₁ ^ p) ^ p = 1 := congrArg Subtype.val hs1pp_sub
        by_cases hm_eq : m = n - 2
        · have hZ_le_range : Subgroup.center G ≤ φ.range.map G₂.subtype := by
            have hrange_card : Nat.card ↥(φ.range.map G₂.subtype) = p ^ (n - 4) := by
              have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
              rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv,
                Nat.card_congr (Subgroup.equivMapOfInjective φ.range G₂.subtype
                  G₂.subtype_injective).toEquiv,
                hφ_ker,
                Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ1_lt_G2.le).toEquiv,
                hr, hG.natCard_maximalClassSeries hcard (by omega) (by omega : 2 ≤ n),
                show r = 2 by omega] at hmul
              have hmul' :
                  Nat.card ↥(φ.range.map G₂.subtype) * p ^ 2 = p ^ (n - 4) * p ^ 2 := by
                rw [← hmul, ← pow_add, show n - 4 + 2 = n - 2 by omega]
              exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) hmul'
            have hrange_eq : φ.range.map G₂.subtype = Group.maximalClassSeries G 4 :=
              Subgroup.eq_of_le_of_card_ge hφ_range <| by
                rw [hrange_card, hG.natCard_maximalClassSeries hcard (by omega) (by omega)]
            rw [hrange_eq, ← hG.maximalClassSeries_pred_eq_center hcard]
            exact Group.maximalClassSeries_antitone G (by omega)
          obtain ⟨y, hy_mem, hz0_eq⟩ :
              ∃ y ∈ G₂, ⁅s₁, y⁆ ∈ Z₁ ∧ ⁅s₁, y⁆ ≠ 1 ∧
                (s₁ ^ p = 1 → ⁅s₁, y⁆ = ⁅s₁, y⁆) ∧ (s₁ ^ p ≠ 1 → ⁅s₁, y⁆ = s₁ ^ p) := by
            by_cases hs1p_one : s₁ ^ p = 1
            · obtain ⟨y, hy_mem, hy_not⟩ := exists_maximalClassSeries_diff_local hG hcard (by omega)
                (j := m - 1) (by omega)
              have hy_G2 : y ∈ G₂ := Group.maximalClassSeries_antitone G (by omega : 2 ≤ m - 1)
                hy_mem
              have hz0_mem : ⁅s₁, y⁆ ∈ Z₁ := by
                rw [hZ1_eq_Gm, show m = (m - 1 - 2) + 1 + 2 by omega,
                  Group.maximalClassSeries_add_two, Subgroup.lowerCentralSeries_succ,
                  Subgroup.commutator_comm]
                have hy_lcs : y ∈ (⊤ : Subgroup G).lowerCentralSeries (m - 1 - 1) := by
                  have h' := Group.maximalClassSeries_add_two G (m - 1 - 2)
                  rw [show m - 1 - 2 + 2 = m - 1 by omega,
                    show m - 1 - 2 + 1 = m - 1 - 1 by omega] at h'
                  exact h' ▸ hy_mem
                rw [show m - 1 - 2 + 1 = m - 1 - 1 by omega]
                exact Subgroup.commutator_mem_commutator (Subgroup.mem_top s₁) hy_lcs
              have hz0_ne : ⁅s₁, y⁆ ≠ 1 := fun h1 ↦ hy_not <| by
                rw [show m - 1 + 1 = m by omega, ← hZ1_eq_Gm]
                have hker_mem : (⟨y, hy_G2⟩ : ↥G₂) ∈ φ.ker :=
                  Subtype.ext (by simpa [φ] using h1)
                rw [hφ_ker, Subgroup.mem_subgroupOf] at hker_mem
                exact hker_mem
              exact ⟨y, hy_G2, hz0_mem, hz0_ne, fun _ ↦ rfl, fun h ↦ absurd hs1p_one h⟩
            · obtain ⟨⟨y, hy_G2⟩, hy_eq⟩ := Subgroup.mem_map.mp (hZ_le_range hs1p_Z)
              obtain ⟨a, ha⟩ := hy_eq.1
              have hcomm_eq : ⁅s₁, a.1⁆ = s₁ ^ p := by
                have h1 := congrArg Subtype.val ha
                simpa [φ] using h1.trans hy_eq.2
              exact ⟨a.1, a.2, hcomm_eq ▸ hZ_le_Z1 hs1p_Z, hcomm_eq ▸ hs1p_one,
                fun h ↦ absurd h hs1p_one, fun _ ↦ hcomm_eq⟩
          let z₀ := ⁅s₁, y⁆
          have hcent_s1 : Commute s₁ z₀ := (hZ1_cent z₀ hz0_eq.1 s₁ hs1_G1').symm
          have hcent_y : Commute y z₀ := (hZ1_cent z₀ hz0_eq.1 y (hG2_le_G1 hy_mem)).symm
          obtain ⟨hH_nonab, hcen_eq⟩ := center_closure_pair_of_commutator_central hz0_eq.2.1
            hcent_s1 hcent_y
          let H := Subgroup.closure ({s₁, y} : Set G)
          have hH_le_G1 : H ≤ G₁ := (Subgroup.closure_le _).mpr (by
            rintro g (rfl | rfl) <;> [exact hs1_G1'; exact hG2_le_G1 hy_mem])
          have hZ1_le_cen : Z₁ ≤ (Subgroup.center ↥H).map H.subtype := by
            have hK_eq := hCGZ.2.2.2 H hH_nonab
            rw [← hK_eq]
            intro z hz
            exact Subgroup.mem_centralizer_iff.mpr fun g hg ↦ (hZ1_cent z hz g (hH_le_G1 hg)).symm
          have hzp : z₀ ^ p = 1 := hG2_pow_one z₀ (hZ1_lt_G2.le hz0_eq.1)
          have hord_q : orderOf z₀ = p := orderOf_eq_prime hzp hz0_eq.2.1
          have hyp : y ^ p = 1 := hG2_pow_one y hy_mem
          have hcen_cyc : (Subgroup.center ↥H).map H.subtype ≤ Subgroup.zpowers z₀ ∨
              (Subgroup.center ↥H).map H.subtype = Subgroup.zpowers (s₁ ^ p) := by
            by_cases hs1p_one : s₁ ^ p = 1
            · refine Or.inl ?_
              rw [hcen_eq, hord_q, hs1p_one, hyp, Subgroup.closure_le]
              rintro g (rfl | rfl | rfl) <;> [exact one_mem _; exact one_mem _;
                exact Subgroup.mem_zpowers z₀]
            · refine Or.inr ?_
              have hzeq : z₀ = s₁ ^ p := hz0_eq.2.2.2 hs1p_one
              rw [hcen_eq]
              change Subgroup.closure ({s₁ ^ orderOf z₀, y ^ orderOf z₀, z₀} : Set G) =
                Subgroup.zpowers (s₁ ^ p)
              rw [hord_q, hyp, hzeq]
              refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.zpowers_le.mpr
                (Subgroup.subset_closure (by simp)))
              rintro g (rfl | rfl | rfl) <;> [exact Subgroup.mem_zpowers _; exact one_mem _;
                exact Subgroup.mem_zpowers _]
          have hcard_le_p : Nat.card ↥Z₁ ≤ p := by
            have hle := Subgroup.card_le_of_le hZ1_le_cen
            rcases hcen_cyc with hle_z | heq_s
            · exact hle.trans ((Subgroup.card_le_of_le hle_z).trans
                (by rw [Nat.card_zpowers, hord_q]))
            · rw [heq_s, Nat.card_zpowers] at hle
              exact hle.trans (Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one hs1pp))
          rw [hr, show r = 2 by omega, sq] at hcard_le_p
          have hp_gt : 1 < p := hp.one_lt
          nlinarith
        · have hm_lt : m < n - 2 := by omega
          have hr_ge3 : 3 ≤ r := by omega
          obtain ⟨y, hy_mem, hy_not⟩ := exists_maximalClassSeries_diff_local hG hcard (by omega)
            (j := m - 1) (by omega)
          have hy_G2 : y ∈ G₂ := Group.maximalClassSeries_antitone G (by omega : 2 ≤ m - 1) hy_mem
          have hz0_mem : ⁅s₁, y⁆ ∈ Z₁ := by
            rw [hZ1_eq_Gm, show m = (m - 1 - 2) + 1 + 2 by omega, Group.maximalClassSeries_add_two,
              Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
            have hy_lcs : y ∈ (⊤ : Subgroup G).lowerCentralSeries (m - 1 - 1) := by
              have h' := Group.maximalClassSeries_add_two G (m - 1 - 2)
              rw [show m - 1 - 2 + 2 = m - 1 by omega,
                show m - 1 - 2 + 1 = m - 1 - 1 by omega] at h'
              exact h' ▸ hy_mem
            rw [show m - 1 - 2 + 1 = m - 1 - 1 by omega]
            exact Subgroup.commutator_mem_commutator (Subgroup.mem_top s₁) hy_lcs
          have hz0_ne : ⁅s₁, y⁆ ≠ 1 := fun h1 ↦ hy_not <| by
            rw [show m - 1 + 1 = m by omega, ← hZ1_eq_Gm]
            have hker_mem : (⟨y, hy_G2⟩ : ↥G₂) ∈ φ.ker := Subtype.ext (by simpa [φ] using h1)
            rw [hφ_ker, Subgroup.mem_subgroupOf] at hker_mem
            exact hker_mem
          let z₀ := ⁅s₁, y⁆
          have hcent_s1 : Commute s₁ z₀ := (hZ1_cent z₀ hz0_mem s₁ hs1_G1').symm
          have hcent_y : Commute y z₀ := (hZ1_cent z₀ hz0_mem y (hG2_le_G1 hy_G2)).symm
          obtain ⟨hH_nonab, hcen_eq⟩ := center_closure_pair_of_commutator_central hz0_ne
            hcent_s1 hcent_y
          let H := Subgroup.closure ({s₁, y} : Set G)
          have hH_le_G1 : H ≤ G₁ := (Subgroup.closure_le _).mpr (by
            rintro g (rfl | rfl) <;> [exact hs1_G1'; exact hG2_le_G1 hy_G2])
          have hZ1_le_cen : Z₁ ≤ (Subgroup.center ↥H).map H.subtype := by
            have hK_eq := hCGZ.2.2.2 H hH_nonab
            rw [← hK_eq]
            exact fun z hz ↦ Subgroup.mem_centralizer_iff.mpr fun g hg ↦
              (hZ1_cent z hz g (hH_le_G1 hg)).symm
          have hzp : z₀ ^ p = 1 := hG2_pow_one z₀ (hZ1_lt_G2.le hz0_mem)
          have hord_q : orderOf z₀ = p := orderOf_eq_prime hzp hz0_ne
          have hyp : y ^ p = 1 := hG2_pow_one y hy_G2
          let K := (Subgroup.center ↥H).map H.subtype
          have hK_ab : IsMulCommutative ↥K := ⟨⟨fun a b ↦ Subtype.ext <| by
            obtain ⟨a', ha', ha_eq⟩ := Subgroup.mem_map.mp a.2
            obtain ⟨b', hb', hb_eq⟩ := Subgroup.mem_map.mp b.2
            change a.1 * b.1 = b.1 * a.1
            rw [← ha_eq, ← hb_eq]
            exact congrArg Subtype.val (Subgroup.mem_center_iff.mp ha' b').symm⟩⟩
          have hK_gen : K = Subgroup.closure (({s₁ ^ p, z₀} : Finset G) : Set G) := by
            have hK_eq0 : K = Subgroup.closure ({s₁ ^ p, y ^ p, z₀} : Set G) := by
              have hc : K = Subgroup.closure ({s₁ ^ orderOf z₀, y ^ orderOf z₀, z₀} : Set G) :=
                hcen_eq
              rwa [hord_q] at hc
            rw [hK_eq0, hyp, Finset.coe_insert, Finset.coe_singleton]
            refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
            · rintro g (rfl | rfl | rfl)
              · exact Subgroup.subset_closure (by simp)
              · exact one_mem _
              · exact Subgroup.subset_closure (by simp)
            · rintro g (rfl | rfl)
              · exact Subgroup.subset_closure (by simp)
              · exact Subgroup.subset_closure (by simp)
          have hZ1_pow : ∀ z ∈ Z₁, z ^ p = 1 := fun z hz ↦ hG2_pow_one z (hZ1_lt_G2.le hz)
          have hle_p2 := card_subgroup_le_prime_pow_of_closure hK_ab hK_gen hZ1_le_cen hZ1_pow
          rw [hr] at hle_p2
          have hlt_pow : p ^ 3 ≤ p ^ ({s₁ ^ p, z₀} : Finset G).card :=
            (Nat.pow_le_pow_right hp.pos hr_ge3).trans hle_p2
          have hlt2 := (Nat.pow_le_pow_iff_right hp.one_lt).mp hlt_pow
          have hcard2 : ({s₁ ^ p, z₀} : Finset G).card ≤ 2 := Finset.card_le_two
          omega
      · have hn_gt : p + 1 < n := by omega
        have htail_pow : ∀ z ∈ Group.maximalClassSeries G (n - p + 1), z ^ p = 1 := fun z hz ↦
          hG.pow_prime_eq_one_of_mem_maximalClassSeries hp_odd hcard (by omega) (by omega) le_rfl hz
        obtain ⟨y, hy_mem, hy_not⟩ := exists_maximalClassSeries_diff_local hG hcard (by omega)
          (j := m - 1) (by omega)
        have hy_G2 : y ∈ G₂ := Group.maximalClassSeries_antitone G (by omega : 2 ≤ m - 1) hy_mem
        have hz0_mem : ⁅s₁, y⁆ ∈ Z₁ := by
          rw [hZ1_eq_Gm, show m = (m - 1 - 2) + 1 + 2 by omega, Group.maximalClassSeries_add_two,
            Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
          have hy_lcs : y ∈ (⊤ : Subgroup G).lowerCentralSeries (m - 1 - 1) := by
            have h' := Group.maximalClassSeries_add_two G (m - 1 - 2)
            rw [show m - 1 - 2 + 2 = m - 1 by omega,
              show m - 1 - 2 + 1 = m - 1 - 1 by omega] at h'
            exact h' ▸ hy_mem
          rw [show m - 1 - 2 + 1 = m - 1 - 1 by omega]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top s₁) hy_lcs
        have hz0_ne : ⁅s₁, y⁆ ≠ 1 := fun h1 ↦ hy_not <| by
          rw [show m - 1 + 1 = m by omega, ← hZ1_eq_Gm]
          have hker_mem : (⟨y, hy_G2⟩ : ↥G₂) ∈ φ.ker := Subtype.ext (by simpa [φ] using h1)
          rw [hφ_ker, Subgroup.mem_subgroupOf] at hker_mem
          exact hker_mem
        let z₀ := ⁅s₁, y⁆
        let q := orderOf z₀
        have hcent_s1 : Commute s₁ z₀ := (hZ1_cent z₀ hz0_mem s₁ hs1_G1').symm
        have hcent_y : Commute y z₀ := (hZ1_cent z₀ hz0_mem y (hG2_le_G1 hy_G2)).symm
        obtain ⟨hH_nonab, hcen_eq⟩ := center_closure_pair_of_commutator_central hz0_ne
          hcent_s1 hcent_y
        let H := Subgroup.closure ({s₁, y} : Set G)
        have hH_le_G1 : H ≤ G₁ := (Subgroup.closure_le _).mpr (by
          rintro g (rfl | rfl) <;> [exact hs1_G1'; exact hG2_le_G1 hy_G2])
        let K := (Subgroup.center ↥H).map H.subtype
        have hZ1_le_K : Z₁ ≤ K := by
          have hK_eq := hCGZ.2.2.2 H hH_nonab
          dsimp only [K]
          rw [← hK_eq]
          exact fun z hz ↦ Subgroup.mem_centralizer_iff.mpr fun g hg ↦
            (hZ1_cent z hz g (hH_le_G1 hg)).symm
        have hK_ab : IsMulCommutative ↥K := ⟨⟨fun a b ↦ Subtype.ext <| by
          obtain ⟨a', ha', ha_eq⟩ := Subgroup.mem_map.mp a.2
          obtain ⟨b', hb', hb_eq⟩ := Subgroup.mem_map.mp b.2
          change a.1 * b.1 = b.1 * a.1
          rw [← ha_eq, ← hb_eq]
          exact congrArg Subtype.val (Subgroup.mem_center_iff.mp ha' b').symm⟩⟩
        have hK_gen3 : K = Subgroup.closure (({s₁ ^ q, y ^ q, z₀} : Finset G) : Set G) := by
          have hc : K = Subgroup.closure ({s₁ ^ q, y ^ q, z₀} : Set G) := hcen_eq
          simpa only [Finset.coe_insert, Finset.coe_singleton] using hc
        let M_cut := Group.maximalClassSeries G (max m (n - p + 1))
        have hM_le_Z1 : M_cut ≤ Z₁ :=
          hZ1_eq_Gm ▸ Group.maximalClassSeries_antitone G (le_max_left _ _)
        have hM_pow : ∀ b ∈ M_cut, b ^ p = 1 := fun b hb ↦
          htail_pow b (Group.maximalClassSeries_antitone G (le_max_right _ _) hb)
        have hM_le_p3 := card_subgroup_le_prime_pow_of_closure hK_ab hK_gen3
          (hM_le_Z1.trans hZ1_le_K) hM_pow
        have hM_card : Nat.card ↥M_cut = p ^ (n - max m (n - p + 1)) :=
          hG.natCard_maximalClassSeries hcard (by omega) (max_le (by omega) (by omega))
        rw [hM_card] at hM_le_p3
        have hmax_ge : n - max m (n - p + 1) ≤ 3 :=
          (Nat.pow_le_pow_iff_right hp.one_lt).mp
            (hM_le_p3.trans (Nat.pow_le_pow_right hp.pos Finset.card_le_three))
        have hm_ge_n3 : n - 3 ≤ m := by omega
        have htail_le_m1 : n - p + 1 ≤ m - 1 := by omega
        have hyp : y ^ p = 1 :=
          htail_pow y (Group.maximalClassSeries_antitone G htail_le_m1 hy_mem)
        have hzp : z₀ ^ p = 1 :=
          htail_pow z₀ (Group.maximalClassSeries_antitone G (by omega : n - p + 1 ≤ m)
            (hZ1_eq_Gm ▸ hz0_mem))
        have hq_eq_p : q = p := orderOf_eq_prime hzp hz0_ne
        have hK_gen2 : K = Subgroup.closure (({s₁ ^ p, z₀} : Finset G) : Set G) := by
          rw [hK_gen3]
          simp only [Finset.coe_insert, Finset.coe_singleton, hq_eq_p, hyp]
          refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
          · rintro g (rfl | rfl | rfl)
            · exact Subgroup.subset_closure (by simp)
            · exact one_mem _
            · exact Subgroup.subset_closure (by simp)
          · rintro g (rfl | rfl)
            · exact Subgroup.subset_closure (by simp)
            · exact Subgroup.subset_closure (by simp)
        have hZ1_le_tail : Z₁ ≤ Group.maximalClassSeries G (n - p + 1) :=
          hZ1_eq_Gm ▸ Group.maximalClassSeries_antitone G (by omega)
        have hZ1_pow : ∀ b ∈ Z₁, b ^ p = 1 := fun b hb ↦ htail_pow b (hZ1_le_tail hb)
        have hZ1_le_p2 := card_subgroup_le_prime_pow_of_closure hK_ab hK_gen2 hZ1_le_K hZ1_pow
        rw [hr] at hZ1_le_p2
        have hr_le2 : r ≤ 2 := (Nat.pow_le_pow_iff_right hp.one_lt).mp
          (hZ1_le_p2.trans (Nat.pow_le_pow_right hp.pos Finset.card_le_two))
        have hr_eq2 : r = 2 := by omega
        have hm_eq_n2 : m = n - 2 := by omega
        have hs1p_ne1 : s₁ ^ p ≠ 1 := fun hs1p_one ↦ by
          have hK_cyc : K = Subgroup.closure (({z₀} : Finset G) : Set G) := by
            rw [hK_gen2, hs1p_one, Finset.coe_insert, Finset.coe_singleton]
            refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
            · rintro g (rfl | rfl)
              · exact one_mem _
              · exact Subgroup.subset_closure (by simp)
            · rintro g rfl; exact Subgroup.subset_closure (by simp)
          have hle_p := card_subgroup_le_prime_pow_of_closure hK_ab hK_cyc hZ1_le_K hZ1_pow
          rw [hr, hr_eq2, Finset.card_singleton, pow_one, sq] at hle_p
          have hp_gt : 1 < p := hp.one_lt
          nlinarith
        obtain ⟨k, hord_s1p⟩ :=
          (hG.isPGroup.to_subgroup (Subgroup.zpowers (s₁ ^ p))).exists_card_eq
        rw [Nat.card_zpowers] at hord_s1p
        have hk_pos : 1 ≤ k := by
          by_contra hk0; rw [show k = 0 by omega, pow_zero] at hord_s1p
          exact hs1p_ne1 (orderOf_eq_one_iff.mp hord_s1p)
        let w : G := (s₁ ^ p) ^ (p ^ (k - 1))
        have hs1p_K : s₁ ^ p ∈ K := by
          rw [hK_gen2]; exact Subgroup.subset_closure (by simp)
        have hw_mem_K : w ∈ K := pow_mem hs1p_K _
        have hw_pow : w ^ p = 1 := by
          rw [show w ^ p = (s₁ ^ p) ^ (p ^ (k - 1) * p) by simp [w, pow_mul]]
          rw [← pow_succ, Nat.sub_add_cancel hk_pos, ← hord_s1p, pow_orderOf_eq_one]
        have hw_ne1 : w ≠ 1 := fun hw1 ↦ by
          have hdvd := orderOf_dvd_of_pow_eq_one hw1
          rw [hord_s1p] at hdvd
          have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
          omega
        have hw_mem_Z1 : w ∈ Z₁ := by
          let ΩK : Subgroup ↥K :=
            { carrier := {x : ↥K | x ^ p = 1}
              one_mem' := one_pow p
              mul_mem' := fun {a b} ha hb ↦ by
                change (a * b) ^ p = 1
                rw [(show Commute a b from mul_comm' a b).mul_pow, ha, hb, mul_one]
              inv_mem' := fun ha ↦ by change (_⁻¹) ^ p = 1; rw [inv_pow, ha, inv_one] }
          have hΩK_card : Nat.card ↥ΩK ≤ p ^ 2 := by
            have hle := card_subgroup_le_prime_pow_of_closure hK_ab hK_gen2
              (Subgroup.map_subtype_le ΩK) (fun b hb ↦ by
                obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hb
                exact congrArg Subtype.val hu)
            rw [Nat.card_congr (Subgroup.equivMapOfInjective ΩK K.subtype
              K.subtype_injective).toEquiv.symm] at hle
            exact hle.trans (Nat.pow_le_pow_right hp.pos Finset.card_le_two)
          have hsub_le : Z₁.subgroupOf K ≤ ΩK := fun ⟨x, _⟩ hx ↦ Subtype.ext (hZ1_pow x hx)
          have hsub_card : Nat.card ↥(Z₁.subgroupOf K) = p ^ 2 := by
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ1_le_K).toEquiv, hr, hr_eq2]
          have hsub_eq : Z₁.subgroupOf K = ΩK := Subgroup.eq_of_le_of_card_ge hsub_le
            (hsub_card ▸ hΩK_card)
          have hw_Ω : (⟨w, hw_mem_K⟩ : ↥K) ∈ ΩK := Subtype.ext hw_pow
          rw [← hsub_eq] at hw_Ω
          exact hw_Ω
        have hdeg := hG.degreeOfCommutativity_pos_of_gt_add_one hcard hn_gt
        let G4 := Group.maximalClassSeries G (n - 4)
        have hG4_le_G2 : G4 ≤ G₂ := Group.maximalClassSeries_antitone G (by omega : 2 ≤ n - 4)
        have hG4_comm : ⁅G₁, G4⁆ ≤ Z₁ := by
          have hcomm1 := hG.commutator_maximalClassSeries_le_of_le_degreeOfCommutativity hcard
            (by omega) (l := 1) (i := 1) (j := n - 4) hdeg le_rfl (by omega)
          rw [Group.maximalClassSeries_one] at hcomm1
          rw [hZ1_eq_Gm, hm_eq_n2]
          exact hcomm1.trans (Group.maximalClassSeries_antitone G (by omega))
        have hZ1_le_G4 : Z₁ ≤ G4 :=
          hZ1_eq_Gm ▸ Group.maximalClassSeries_antitone G (by omega : n - 4 ≤ m)
        let ψ : ↥G4 →* ↥Z₁ :=
          { toFun := fun a ↦ ⟨⁅s₁, (a : G)⁆, hG4_comm (Subgroup.commutator_mem_commutator
              hs1_G1' a.2)⟩
            map_one' := Subtype.ext (commutatorElement_one_right s₁)
            map_mul' := fun a b ↦ Subtype.ext <| by
              change ⁅s₁, a.1 * b.1⁆ = ⁅s₁, a.1⁆ * ⁅s₁, b.1⁆
              have ha2 : a.1 ∈ G₂ := hG4_le_G2 a.2
              have hb2 : b.1 ∈ G₂ := hG4_le_G2 b.2
              have hv_mem : s₁ * b.1 * s₁⁻¹ ∈ G₂ := hG2_norm.conj_mem b.1 hb2 s₁
              have hvb_comm : (s₁ * b.1 * s₁⁻¹ * b.1⁻¹) * a.1⁻¹ =
                  a.1⁻¹ * (s₁ * b.1 * s₁⁻¹ * b.1⁻¹) := congrArg Subtype.val
                (@mul_comm' _ _ hG2_ab ⟨s₁ * b.1 * s₁⁻¹ * b.1⁻¹,
                  mul_mem hv_mem (inv_mem hb2)⟩ ⟨a.1⁻¹, inv_mem ha2⟩)
              calc ⁅s₁, a.1 * b.1⁆
                  = (s₁ * a.1 * s₁⁻¹) * ((s₁ * b.1 * s₁⁻¹ * b.1⁻¹) * a.1⁻¹) := by group
                _ = (s₁ * a.1 * s₁⁻¹) * (a.1⁻¹ * (s₁ * b.1 * s₁⁻¹ * b.1⁻¹)) := by rw [hvb_comm]
                _ = ⁅s₁, a.1⁆ * ⁅s₁, b.1⁆ := by
                    simp only [commutatorElement_def, mul_assoc] }
        have hψ_ker : ψ.ker = Z₁.subgroupOf G4 := by
          ext ⟨a, ha⟩
          rw [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.mem_subgroupOf]
          change ⁅s₁, a⁆ = 1 ↔ a ∈ Z₁
          have ha_mem : (⟨a, hG4_le_G2 ha⟩ : ↥G₂) ∈ φ.ker ↔ ⁅s₁, a⁆ = 1 := by
            rw [MonoidHom.mem_ker, Subtype.ext_iff]; rfl
          rw [← ha_mem, hφ_ker, Subgroup.mem_subgroupOf]
        have hψ_range_card : Nat.card ↥ψ.range = p ^ 2 := by
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
          rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv, hψ_ker,
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ1_le_G4).toEquiv, hr, hr_eq2,
            hG.natCard_maximalClassSeries hcard (by omega) (by omega : n - 4 ≤ n),
            show n - (n - 4) = 4 by omega, show p ^ 4 = p ^ 2 * p ^ 2 by ring] at hmul
          exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) hmul.symm
        have hψ_range : ψ.range = ⊤ := Subgroup.eq_top_of_card_eq ψ.range <| by
          rw [hψ_range_card, hr, hr_eq2]
        obtain ⟨⟨x, hx_G4⟩, hx_eq⟩ : (⟨w, hw_mem_Z1⟩ : ↥Z₁) ∈ ψ.range := by
          rw [hψ_range]; exact Subgroup.mem_top _
        have hcomm_sx : ⁅s₁, x⁆ = w := congrArg Subtype.val hx_eq
        have hx_G2 : x ∈ G₂ := hG4_le_G2 hx_G4
        have hx_p : x ^ p = 1 := htail_pow x
          (Group.maximalClassSeries_antitone G (by omega : n - p + 1 ≤ n - 4) hx_G4)
        have hcent_s1' : Commute s₁ w := (hZ1_cent w hw_mem_Z1 s₁ hs1_G1').symm
        have hcent_x' : Commute x w := (hZ1_cent w hw_mem_Z1 x (hG2_le_G1 hx_G2)).symm
        obtain ⟨hKx_nonab, hKx_cen⟩ := center_closure_pair_of_commutator_central
          (hcomm_sx.symm ▸ hw_ne1) (hcomm_sx.symm ▸ hcent_s1') (hcomm_sx.symm ▸ hcent_x')
        let Kx := Subgroup.closure ({s₁, x} : Set G)
        have hKx_le_G1 : Kx ≤ G₁ := (Subgroup.closure_le _).mpr (by
          rintro g (rfl | rfl) <;> [exact hs1_G1'; exact hG2_le_G1 hx_G2])
        let ZKx := (Subgroup.center ↥Kx).map Kx.subtype
        have hZ1_le_ZKx : Z₁ ≤ ZKx := by
          have hZKx_eq := hCGZ.2.2.2 Kx hKx_nonab
          dsimp only [ZKx]
          rw [← hZKx_eq]
          exact fun z hz ↦ Subgroup.mem_centralizer_iff.mpr fun g hg ↦
            (hZ1_cent z hz g (hKx_le_G1 hg)).symm
        have hZKx_ab : IsMulCommutative ↥ZKx := ⟨⟨fun a b ↦ Subtype.ext <| by
          obtain ⟨a', ha', ha_eq⟩ := Subgroup.mem_map.mp a.2
          obtain ⟨b', hb', hb_eq⟩ := Subgroup.mem_map.mp b.2
          change a.1 * b.1 = b.1 * a.1
          rw [← ha_eq, ← hb_eq]
          exact congrArg Subtype.val (Subgroup.mem_center_iff.mp ha' b').symm⟩⟩
        have hord_w : orderOf w = p := orderOf_eq_prime hw_pow hw_ne1
        have hw_zpow : w ∈ Subgroup.zpowers (s₁ ^ p) :=
          ⟨(p ^ (k - 1) : ℕ), by simp only [w, zpow_natCast]⟩
        have hZKx_cyc : ZKx = Subgroup.closure (({s₁ ^ p} : Finset G) : Set G) := by
          have hZKx_eq0 : ZKx = Subgroup.closure ({s₁ ^ p, x ^ p, w} : Set G) := by
            have hc : ZKx = Subgroup.closure ({s₁ ^ orderOf ⁅s₁, x⁆,
                x ^ orderOf ⁅s₁, x⁆, ⁅s₁, x⁆} : Set G) := hKx_cen
            rwa [hcomm_sx, hord_w] at hc
          rw [hZKx_eq0, hx_p, Finset.coe_singleton]
          refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
          · rintro g (rfl | rfl | rfl)
            · exact Subgroup.subset_closure rfl
            · exact one_mem _
            · rw [← Subgroup.zpowers_eq_closure]; exact hw_zpow
          · rintro g rfl; exact Subgroup.subset_closure (by simp)
        have hle_p := card_subgroup_le_prime_pow_of_closure hZKx_ab hZKx_cyc hZ1_le_ZKx hZ1_pow
        rw [hr, hr_eq2, Finset.card_singleton, pow_one, sq] at hle_p
        have hp_gt : 1 < p := hp.one_lt
        nlinarith

/-- **Proposition 5.4**: in any maximal-class $p$-group $G$ that is also a $CGZ$-group, the
commutator subgroup $[G, G]$ is abelian. -/
theorem isMulCommutative_commutator_of_isMaximalClassPGroup_of_isCGZGroup {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hG : IsMaximalClassPGroup p G) (hCGZ : IsCGZGroup p G) :
    IsMulCommutative ↥(commutator G) := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, hn3, hcard, -⟩ := isMaximalClassPGroup_iff.mp hG
  rcases eq_or_lt_of_le hn3 with rfl | hn4
  · have : IsCyclic ↥(commutator G) := isCyclic_of_prime_card (p := p) <| by
      simpa using hG.natCard_commutator hcard
    infer_instance
  · rcases hp.eq_two_or_odd' with rfl | hp_odd
    · have hG1_ab : IsMulCommutative ↥(Group.firstTwoStepCentralizer G) :=
        hG.isMulCommutative_firstTwoStepCentralizer_two hcard hn4
      have hle := Group.commutator_le_firstTwoStepCentralizer G
      exact ⟨⟨fun a b ↦ Subtype.ext <| by
        simpa only [Subgroup.coe_mul] using congrArg Subtype.val <|
          @mul_comm' _ _ hG1_ab ⟨a.1, hle a.2⟩ ⟨b.1, hle b.2⟩⟩⟩
    · have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
      rcases eq_or_lt_of_le hp3 with rfl | hp_gt3
      · exact isMulCommutative_commutator_of_isMaximalClassPGroup_three hG
      · have hp5 : 5 ≤ p := by
          have hp4 : p ≠ 4 := fun h4 ↦ by subst h4; exact absurd hp (by decide)
          omega
        have hG1_ab := firstTwoStepCentralizer_abelian_of_ge_five hp5 n hn4 hG hCGZ hcard
        have hle := Group.commutator_le_firstTwoStepCentralizer G
        exact ⟨⟨fun a b ↦ Subtype.ext <| by
          simpa only [Subgroup.coe_mul] using congrArg Subtype.val <|
            @mul_comm' _ _ hG1_ab ⟨a.1, hle a.2⟩ ⟨b.1, hle b.2⟩⟩⟩

/-- When $p \ge 5$ or $p = 2$, the fundamental subgroup $G_1 = \mathrm{firstTwoStepCentralizer}(G)$
of a maximal-class $CGZ$-group of order $> p^3$ is itself abelian. -/
theorem isMulCommutative_firstTwoStepCentralizer_of_isMaximalClassPGroup_of_isCGZGroup {p : ℕ}
    [Fact p.Prime] (hp : 5 ≤ p ∨ p = 2) {G : Type*} [Group G]
    (hG : IsMaximalClassPGroup p G) (hCGZ : IsCGZGroup p G) (hcard_gt : p ^ 3 < Nat.card G) :
    IsMulCommutative ↥(Group.firstTwoStepCentralizer G) := by
  have hp_prime : p.Prime := Fact.out
  obtain ⟨n, -, hcard, -⟩ := isMaximalClassPGroup_iff.mp hG
  have hn4 : 4 ≤ n := by
    have := (Nat.pow_lt_pow_iff_right hp_prime.one_lt).mp (hcard ▸ hcard_gt); omega
  rcases hp with hp5 | rfl
  · exact firstTwoStepCentralizer_abelian_of_ge_five hp5 n hn4 hG hCGZ hcard
  · exact hG.isMulCommutative_firstTwoStepCentralizer_two hcard hn4

end PropFiveFourAndFundamentalAbelian

end Papers.arxiv_2006_15737
