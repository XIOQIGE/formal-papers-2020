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

import Papers.arxiv_2006_15737.MaximalClassSubgroups
import Mathlib.Tactic.FinCases

/-!
# Definition, Elementary Properties, and Order-$p^4$ Criterion for $CGZ$-Groups

This module formalizes the beginning of Section 5 (*$CGZ$-group of exponent $p$*, lines 502–524) of
Noureddine Snanou, *On p-groups of maximal class* (`arXiv:2006.15737v2`):

* `IsCGZGroup`, `isCGZGroup_iff`, `IsCGZGroup.of_mulEquiv`.
* **Proposition 5.1** (`isCGZGroup_of_natCard_eq_prime_pow_four_of_exponent_of_indecomposable`,
  `isCGZGroup_of_natCard_eq_prime_pow_four_of_exponent_of_not_mulEquiv_prod`): an
  indecomposable group of order $p^4$ and exponent $p$ is a $CGZ$-group.
* **Lemma 5.1** (`isCGZGroup_of_subgroup`): every nonabelian subgroup of a $CGZ$-group is a
  $CGZ$-group.
-/

public section

namespace Papers.arxiv_2006_15737

universe u

open Subgroup
open scoped commutatorElement

section DefinitionAndElementary

/-- A finite nonabelian $p$-group $G$ is a **$CGZ$-group** if every nonabelian subgroup
$H \le G$ satisfies $C_G(H) = Z(H)$ (recorded here via `(Subgroup.center ↥H).map H.subtype`). -/
@[expose] def IsCGZGroup (p : ℕ) (G : Type*) [Group G] : Prop :=
  Finite G ∧ IsPGroup p G ∧ ¬ IsMulCommutative G ∧
    ∀ H : Subgroup G, ¬ IsMulCommutative ↥H →
      Subgroup.centralizer (H : Set G) = (Subgroup.center ↥H).map H.subtype

/-- Pointwise characterization of `IsCGZGroup`. -/
theorem isCGZGroup_iff {p : ℕ} {G : Type*} [Group G] :
    IsCGZGroup p G ↔
      Finite G ∧ IsPGroup p G ∧ ¬ IsMulCommutative G ∧
        ∀ H : Subgroup G, ¬ IsMulCommutative ↥H →
          Subgroup.centralizer (H : Set G) = (Subgroup.center ↥H).map H.subtype :=
  Iff.rfl

private lemma centralizer_le_of_isCGZGroup {p : ℕ} {G : Type*} [Group G] (hG : IsCGZGroup p G)
    {H : Subgroup G} (hH : ¬ IsMulCommutative ↥H) : Subgroup.centralizer (H : Set G) ≤ H := by
  rw [hG.2.2.2 H hH]
  rintro _ ⟨x, -, rfl⟩
  exact x.2

private lemma center_le_of_isCGZGroup {p : ℕ} {G : Type*} [Group G] (hG : IsCGZGroup p G)
    {H : Subgroup G} (hH : ¬ IsMulCommutative ↥H) : Subgroup.center G ≤ H :=
  (Subgroup.center_le_centralizer (H : Set G)).trans (centralizer_le_of_isCGZGroup hG hH)

/-- Transport of `IsCGZGroup` along multiplicative group isomorphisms. -/
theorem IsCGZGroup.of_mulEquiv {p : ℕ} {G K : Type*} [Group G] [Group K]
    (hG : IsCGZGroup p G) (e : G ≃* K) : IsCGZGroup p K := by
  have hP : IsPGroup p K := fun k ↦ by
    obtain ⟨r, hr⟩ := hG.2.1 (e.symm k)
    exact ⟨r, e.symm.injective (by simpa using hr)⟩
  refine ⟨e.toEquiv.finite_iff.mp hG.1, hP, fun hK ↦ hG.2.2.1 ?_, fun H hH ↦ ?_⟩
  · exact ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm' (e a) (e b)])⟩⟩
  · let H₀ : Subgroup G := H.comap e.toMonoidHom
    let eH : ↥H₀ ≃* ↥H :=
      { toFun := fun x ↦ ⟨e x.1, x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, by simp [H₀]⟩
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun ⟨_, _⟩ ↦ by simp
        map_mul' := fun x y ↦ Subtype.ext (e.map_mul x.1 y.1) }
    have hH0 : ¬ IsMulCommutative ↥H₀ := fun hcomm ↦ hH
      ⟨⟨fun a b ↦ eH.symm.injective (by rw [map_mul, map_mul, mul_comm' (eH.symm a) (eH.symm b)])⟩⟩
    have hC0 := hG.2.2.2 H₀ hH0
    ext x
    constructor
    · intro hx
      have hx0 : e.symm x ∈ Subgroup.centralizer (H₀ : Set G) :=
        Subgroup.mem_centralizer_iff.mpr fun a ha ↦ e.injective <| by
          simpa using Subgroup.mem_centralizer_iff.mp hx (e a) ha
      rw [hC0] at hx0
      obtain ⟨z, hz, hzx⟩ := Subgroup.mem_map.mp hx0
      refine Subgroup.mem_map.mpr ⟨eH z, Subgroup.mem_center_iff.mpr fun y ↦ ?_, by
        simpa [eH] using congrArg e hzx⟩
      exact eH.symm.injective <| by
        simpa [map_mul] using Subgroup.mem_center_iff.mp hz (eH.symm y)
    · rintro ⟨z, hz, rfl⟩
      exact Subgroup.mem_centralizer_iff.mpr fun y hy ↦
        congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨y, hy⟩)

private lemma not_isMulCommutative_of_subgroup_not {G : Type*} [Group G] {H : Subgroup G}
    (hH : ¬ IsMulCommutative ↥H) : ¬ IsMulCommutative G := fun _ ↦ hH <|
  ⟨⟨fun a b ↦ Subtype.ext (mul_comm' (a : G) (b : G))⟩⟩

/-- **Proposition 5.1** (internal direct-product formulation): any finite $p$-group $G$ of order
$p^4$ and exponent $p$ without nontrivial internal direct factors is a $CGZ$-group. -/
theorem isCGZGroup_of_natCard_eq_prime_pow_four_of_exponent_of_indecomposable {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hcard : Nat.card G = p ^ 4) (hexp : Monoid.exponent G = p)
    (hindec : ∀ H K : Subgroup G, H.Normal → K.Normal → Subgroup.IsComplement' H K →
      H = ⊥ ∨ K = ⊥) :
    IsCGZGroup p G := by
  have hp : p.Prime := Fact.out
  have hmax : IsMaximalClassPGroup p G :=
    isMaximalClassPGroup_of_natCard_eq_prime_pow_four_of_exponent_of_indecomposable hcard hexp
      hindec
  have : Finite G := hmax.finite
  refine ⟨hmax.finite, hmax.isPGroup, hmax.not_isMulCommutative, fun H hH ↦ ?_⟩
  refine le_antisymm ?_ fun _ ⟨z, hz, hzx⟩ ↦
    Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [← hzx]
      exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨y, hy⟩)
  intro x hx
  have hHx : x ∈ H := by
    by_contra hx_not
    rcases eq_or_lt_of_le (le_top : H ≤ ⊤) with rfl | hH_lt
    · exact hx_not (Subgroup.mem_top x)
    · obtain ⟨k, -, hHk⟩ := (Nat.dvd_prime_pow hp).mp
        (hcard ▸ Subgroup.card_top (G := G) ▸ Subgroup.card_dvd_of_le hH_lt.le)
      have hk3 : k = 3 := by
        have hlt_card : Nat.card ↥H < Nat.card G :=
          lt_of_le_of_ne ((Subgroup.card_le_of_le le_top).trans_eq Subgroup.card_top) fun heq ↦
            hH_lt.ne (Subgroup.eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, heq]))
        have hk_lt : k < 4 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by rwa [← hHk, ← hcard])
        have hk_ge3 : 3 ≤ k := by
          by_contra hlt
          interval_cases k
          · have : Subsingleton ↥H := Finite.card_le_one_iff_subsingleton.mp (by rw [hHk, pow_zero])
            exact hH inferInstance
          · have : IsCyclic ↥H := isCyclic_of_prime_card (p := p) (by rw [hHk, pow_one])
            exact hH inferInstance
          · exact hH (IsPGroup.isMulCommutative_of_card_eq_prime_sq (by simpa using hHk))
        omega
      have hH_card : Nat.card ↥H = p ^ 3 := by simpa [hk3] using hHk
      have hH_idx : H.index = p := by
        have hmul := H.card_mul_index
        rw [hH_card, hcard, show p ^ 4 = p ^ 3 * p by ring] at hmul
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3) hmul
      have hH_coatom : IsCoatom H := Subgroup.isCoatom_of_index_prime (hH_idx ▸ hp)
      have : Group.IsNilpotent G := hmax.isNilpotent
      have hH_norm : H.Normal := (hmax.isPGroup.normal_and_index_eq_prime_of_isCoatom hH_coatom).1
      let K := Subgroup.zpowers x
      have hxp : x ^ p = 1 := hexp ▸ Monoid.pow_exponent_eq_one x
      have hK_card : Nat.card ↥K = p :=
        (Nat.card_zpowers x).trans (orderOf_eq_prime hxp fun h1 ↦ hx_not (h1 ▸ one_mem H))
      have hHK_inf : H ⊓ K = ⊥ := by
        rcases hp.eq_one_or_self_of_dvd _ (hK_card ▸ Subgroup.card_dvd_of_le inf_le_right)
            with h1 | hself
        · exact Subgroup.eq_bot_of_card_eq _ h1
        · exfalso; apply hx_not
          have heq : H ⊓ K = K :=
            Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hself, hK_card])
          exact (heq ▸ inf_le_left : K ≤ H) (Subgroup.mem_zpowers x)
      have hHK_sup : H ⊔ K = ⊤ :=
        hH_coatom.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦
          hx_not (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers x)))
      have hK_norm : K.Normal := ⟨fun y hy g ↦ by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
        have hg_sup : g ∈ H ⊔ K := hHK_sup.symm ▸ Subgroup.mem_top g
        rw [← SetLike.mem_coe, Subgroup.normal_mul] at hg_sup
        obtain ⟨h, hh, y', hy', rfl⟩ := Set.mem_mul.mp hg_sup
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy'
        have hcomm_hx : Commute x h := (Subgroup.mem_centralizer_iff.mp hx h hh).symm
        have hcomm_hxk : x ^ k * h = h * x ^ k := (hcomm_hx.zpow_left k).eq
        have hcomm_xmk : x ^ m * x ^ k = x ^ k * x ^ m := (Commute.zpow_zpow_self x m k).eq
        suffices hgoal : (h * x ^ m) * x ^ k * (h * x ^ m)⁻¹ = x ^ k by
          rw [hgoal]; exact Subgroup.zpow_mem_zpowers x k
        calc (h * x ^ m) * x ^ k * (h * x ^ m)⁻¹
            = h * (x ^ m * x ^ k) * (x ^ m)⁻¹ * h⁻¹ := by group
          _ = h * (x ^ k * x ^ m) * (x ^ m)⁻¹ * h⁻¹ := by rw [hcomm_xmk]
          _ = h * x ^ k * h⁻¹ := by group
          _ = x ^ k * h * h⁻¹ := by rw [hcomm_hxk]
          _ = x ^ k := by group⟩
      have hcomp : Subgroup.IsComplement' H K := by
        rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective]
        refine ⟨fun ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ heq ↦ ?_, fun g ↦ ?_⟩
        · dsimp only at heq
          have hmem : h₂.1⁻¹ * h₁.1 ∈ H ⊓ K := Subgroup.mem_inf.mpr
            ⟨mul_mem (inv_mem h₂.2) h₁.2, by
              have hkeq : h₂.1⁻¹ * h₁.1 = k₂.1 * k₁.1⁻¹ := by
                calc h₂.1⁻¹ * h₁.1 = h₂.1⁻¹ * (h₁.1 * k₁.1) * k₁.1⁻¹ := by group
                  _ = h₂.1⁻¹ * (h₂.1 * k₂.1) * k₁.1⁻¹ := by rw [heq]
                  _ = k₂.1 * k₁.1⁻¹ := by group
              rw [hkeq]; exact mul_mem k₂.2 (inv_mem k₁.2)⟩
          have hh : h₁.1 = h₂.1 := (inv_mul_eq_one.mp (Subgroup.mem_bot.mp (hHK_inf ▸ hmem))).symm
          exact Prod.ext (Subtype.ext hh) (Subtype.ext (mul_left_cancel (hh ▸ heq)))
        · have hg : g ∈ H ⊔ K := hHK_sup.symm ▸ Subgroup.mem_top g
          rw [← SetLike.mem_coe, Subgroup.normal_mul] at hg
          obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hg
          exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩
      rcases hindec H K hH_norm hK_norm hcomp with hbot | hbot
      · rw [hbot, Subgroup.card_bot] at hH_card
        exact absurd hH_card.symm (ne_of_gt (one_lt_pow₀ hp.one_lt (by decide)))
      · rw [hbot, Subgroup.card_bot] at hK_card; exact absurd hK_card.symm hp.ne_one
  refine Subgroup.mem_map.mpr ⟨⟨x, hHx⟩, Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext ?_, rfl⟩
  exact Subgroup.mem_centralizer_iff.mp hx y.1 y.2

/-- **Proposition 5.1** (external direct-product formulation): if a group $G$ of order $p^4$ and
exponent $p$ is not isomorphic to a direct product $A \times B$ of two nontrivial groups, then $G$
is a $CGZ$-group. -/
theorem isCGZGroup_of_natCard_eq_prime_pow_four_of_exponent_of_not_mulEquiv_prod
    {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] (hcard : Nat.card G = p ^ 4)
    (hexp : Monoid.exponent G = p)
    (hindec : ¬ ∃ (A B : Type u) (_ : Group A) (_ : Group B),
      Nontrivial A ∧ Nontrivial B ∧ Nonempty (G ≃* A × B)) :
    IsCGZGroup p G := by
  refine isCGZGroup_of_natCard_eq_prime_pow_four_of_exponent_of_indecomposable hcard hexp
    fun H K hHN hKN hcomp ↦ ?_
  by_contra! hne
  obtain ⟨hH_ne, hK_ne⟩ := hne
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective] at hcomp
  have hHK_inf : H ⊓ K = ⊥ := eq_bot_iff.mpr fun g ⟨hgH, hgK⟩ ↦ Subgroup.mem_bot.mpr <|
    congrArg (fun q : ↥H × ↥K ↦ q.1.1)
      (hcomp.1 (a₁ := (⟨g, hgH⟩, 1)) (a₂ := (1, ⟨g, hgK⟩)) (by simp))
  have hHK_comm : ∀ x y : G, x ∈ H → y ∈ K → x * y = y * x := fun x y hx hy ↦
    commutatorElement_eq_one_iff_mul_comm.mp
      (Subgroup.mem_bot.mp (hHK_inf ▸ Subgroup.mem_inf.mpr
        ⟨(by simp [commutatorElement_def, mul_assoc] : ⁅x, y⁆ = x * (y * x⁻¹ * y⁻¹)) ▸
            mul_mem hx (hHN.conj_mem _ (inv_mem hx) y),
          (by simp [commutatorElement_def, mul_assoc] : ⁅x, y⁆ = (x * y * x⁻¹) * y⁻¹) ▸
            mul_mem (hKN.conj_mem _ hy x) (inv_mem hy)⟩))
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

/-- **Lemma 5.1**: every nonabelian subgroup $N \le G$ of a $CGZ$-group $G$ is itself a
$CGZ$-group. -/
theorem isCGZGroup_of_subgroup {p : ℕ} {G : Type*} [Group G] (hG : IsCGZGroup p G)
    {N : Subgroup G} (hN : ¬ IsMulCommutative ↥N) : IsCGZGroup p ↥N := by
  have : Finite G := hG.1
  refine ⟨inferInstance, hG.2.1.to_subgroup N, hN, fun H hH ↦ ?_⟩
  let H₀ : Subgroup G := H.map N.subtype
  let eH : ↥H ≃* ↥H₀ := Subgroup.equivMapOfInjective H N.subtype N.subtype_injective
  have hH0 : ¬ IsMulCommutative ↥H₀ := fun hcomm ↦ hH
    ⟨⟨fun a b ↦ eH.injective (by rw [map_mul, map_mul, mul_comm' (eH a) (eH b)])⟩⟩
  have hC := hG.2.2.2 H₀ hH0
  ext ⟨x, hxN⟩
  constructor
  · intro hxc
    have hx_cent : x ∈ Subgroup.centralizer (H₀ : Set G) := Subgroup.mem_centralizer_iff.mpr <| by
      rintro y ⟨h, hh, rfl⟩
      exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hxc h hh)
    rw [hC] at hx_cent
    obtain ⟨z, hz, hzx⟩ := Subgroup.mem_map.mp hx_cent
    obtain ⟨w, hw, hwz⟩ := z.2
    refine Subgroup.mem_map.mpr ⟨⟨w, hw⟩, Subgroup.mem_center_iff.mpr fun k ↦ Subtype.ext ?_,
      Subtype.ext (hwz.trans hzx)⟩
    exact Subtype.ext <| by
      have hzk := congrArg (fun u : ↥H₀ ↦ (u : G))
        (Subgroup.mem_center_iff.mp hz ⟨k.1, k, k.2, rfl⟩)
      simpa only [Subgroup.coe_mul, Subgroup.coe_subtype, ← hwz] using hzk
  · rintro ⟨z, hz, hzx⟩
    exact Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [← hzx]
      exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨y, hy⟩)

end DefinitionAndElementary

section MinimalNonabelianHelpers

lemma isMulCommutative_of_closure_pair_commute {G : Type*} [Group G] {a b : G}
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) (hcomm : Commute a b) :
    IsMulCommutative G := by
  have hmem : ∀ z ∈ ({a, b} : Set G), ∀ y : G, y * z = z * y := by
    intro z hz y
    have hy : y ∈ Subgroup.closure ({a, b} : Set G) := hgen ▸ Subgroup.mem_top y
    suffices hyc : y ∈ Subgroup.centralizer ({z} : Set G) from
      (Subgroup.mem_centralizer_iff.mp hyc z rfl).symm
    exact (Subgroup.closure_le _).mpr (by
      intro w hw
      refine Subgroup.mem_centralizer_iff.mpr fun u hu ↦ by
        rw [Set.mem_singleton_iff.mp hu]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz hw
        rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;>
          [rfl; exact hcomm.eq; exact hcomm.symm.eq; rfl]) hy
  exact ⟨⟨fun x y ↦ by
    have hx : x ∈ Subgroup.center G :=
      (Subgroup.closure_le _).mpr (fun z hz ↦ Subgroup.mem_center_iff.mpr (hmem z hz))
        (hgen ▸ Subgroup.mem_top x)
    exact (Subgroup.mem_center_iff.mp hx y).symm⟩⟩

lemma exists_minimal_nonabelian_subgroup {G : Type*} [Group G] [Finite G]
    (hnonab : ¬ IsMulCommutative G) :
    ∃ M : Subgroup G, ¬ IsMulCommutative ↥M ∧
      ∀ K : Subgroup G, K < M → IsMulCommutative ↥K := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ M : Subgroup G, Nat.card ↥M = k ∧ ¬ IsMulCommutative ↥M
  have hex : ∃ k, P k := ⟨Nat.card ↥(⊤ : Subgroup G), ⊤, rfl, fun htop ↦ hnonab
    ⟨⟨fun a b ↦ by
      have h := congrArg Subtype.val (mul_comm' (⟨a, Subgroup.mem_top a⟩ : ↥(⊤ : Subgroup G))
        ⟨b, Subgroup.mem_top b⟩)
      exact h⟩⟩⟩
  obtain ⟨M, hMk, hM⟩ := Nat.find_spec hex
  refine ⟨M, hM, fun K hKM ↦ ?_⟩
  by_contra hK
  have hlt : Nat.card ↥K < Nat.card ↥M :=
    lt_of_le_of_ne (Subgroup.card_le_of_le hKM.le) fun heq ↦
      hKM.ne (Subgroup.eq_of_le_of_card_ge hKM.le heq.ge)
  exact Nat.find_min hex (hMk ▸ hlt) ⟨K, rfl, hK⟩

lemma minimal_nonabelian_of_exponent_prime_card_cube {p : ℕ} [Fact p.Prime]
    {M : Type*} [Group M] [Finite M] (hP : IsPGroup p M) (hnonab : ¬ IsMulCommutative M)
    (hmin : ∀ K : Subgroup M, K < ⊤ → IsMulCommutative ↥K) (hpow : ∀ x : M, x ^ p = 1) :
    Nat.card M = p ^ 3 ∧ IsMaximalClassPGroup p M ∧ Nat.card ↥(Subgroup.center M) = p := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨u, v, huv⟩ : ∃ u v : M, u * v ≠ v * u := by
    by_contra! hcomm; exact hnonab ⟨⟨hcomm⟩⟩
  let U : Subgroup M := Subgroup.closure ({u, v} : Set M)
  have hU_nonab : ¬ IsMulCommutative ↥U := fun hcomm ↦ huv <|
    congrArg Subtype.val <| mul_comm'
      (⟨u, Subgroup.subset_closure (by simp)⟩ : ↥U)
      ⟨v, Subgroup.subset_closure (by simp)⟩
  have hU_top : U = ⊤ := by
    by_contra hne
    exact hU_nonab (hmin U (lt_top_iff_ne_top.mpr hne))
  have hfg : Group.FG M := Group.fg_iff.mpr ⟨{u, v}, hU_top, Set.toFinite _⟩
  have hrank_le : Group.rank M ≤ 2 := by
    have hS : Subgroup.closure (({u, v} : Finset M) : Set M) = ⊤ := by
      simpa [Finset.coe_insert, Finset.coe_singleton] using hU_top
    exact (Group.rank_le hS).trans Finset.card_le_two
  have hnot_cyc : ¬ IsCyclic M := fun hcyc ↦ hnonab hcyc.isMulCommutative
  have hrank_ge : 2 ≤ Group.rank M := by
    have := mt Group.isCyclic_iff_rank_le_one.mpr hnot_cyc; omega
  have hrank2 : Group.rank M = 2 := by omega
  have hfrat_idx : (frattini M).index = p ^ 2 := by
    rw [hP.index_frattini_eq_pow_rank, hrank2]
  have hag : (⊤ : Subgroup M).agemo p 1 = ⊥ :=
    le_bot_iff.mp (Subgroup.agemo_le_iff.mpr fun x _ ↦ by simp [pow_one, hpow x])
  have hfrat_eq : frattini M = commutator M := by
    rw [hP.frattini_eq_top_agemo_sup_commutator, hag, bot_sup_eq]
  let Z0 : Subgroup M := Subgroup.zpowers ⁅u, v⁆
  have hZ0_le_Z : Z0 ≤ Subgroup.center M := by
    have hfrat_le_Z : frattini M ≤ Subgroup.center M := by
      intro x hx
      refine Subgroup.mem_center_iff.mpr fun g ↦ ?_
      rcases eq_or_ne (Subgroup.zpowers g) ⊤ with hgt | hne
      · have : IsCyclic M := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, hgt⟩
        exact absurd this hnot_cyc
      · obtain ⟨K, hK_coatom, hle⟩ := (IsCoatomic.eq_top_or_exists_le_coatom
          (Subgroup.zpowers g)).resolve_left hne
        have hK_ab : IsMulCommutative ↥K := hmin K hK_coatom.lt_top
        have hxK : x ∈ K := frattini_le_coatom hK_coatom hx
        have hgK : g ∈ K := hle (Subgroup.mem_zpowers g)
        exact congrArg Subtype.val (mul_comm' (⟨g, hgK⟩ : ↥K) ⟨x, hxK⟩)
    exact (Subgroup.zpowers_le.mpr (hfrat_eq ▸
      (_root_.commutator_def M ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v)))).trans
      hfrat_le_Z
  have hZ0_norm : Z0.Normal := Subgroup.normal_of_le_center hZ0_le_Z
  have huv_ne : ⁅u, v⁆ ≠ 1 := fun h1 ↦ huv (commutatorElement_eq_one_iff_mul_comm.mp h1)
  have hZ0_card : Nat.card ↥Z0 = p :=
    (Nat.card_zpowers ⁅u, v⁆).trans (orderOf_eq_prime (hpow _) huv_ne)
  let π := QuotientGroup.mk' Z0
  have hQ_ab : IsMulCommutative (M ⧸ Z0) := by
    have hgen : Subgroup.closure ({π u, π v} : Set (M ⧸ Z0)) = ⊤ := by
      rw [← Set.image_pair, ← MonoidHom.map_closure]
      change Subgroup.map π U = ⊤
      rw [hU_top, Subgroup.map_top, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective Z0)]
    have hcomm_uv : Commute (π u) (π v) := by
      rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers ⁅u, v⁆)
    exact isMulCommutative_of_closure_pair_commute hgen hcomm_uv
  have hcomm_le_Z0 : commutator M ≤ Z0 :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hQ_ab
  have hZ0_le_comm : Z0 ≤ commutator M := Subgroup.zpowers_le.mpr <|
    _root_.commutator_def M ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v)
  have hcomm_card : Nat.card ↥(commutator M) = p :=
    (le_antisymm hcomm_le_Z0 hZ0_le_comm) ▸ hZ0_card
  have hM_card : Nat.card M = p ^ 3 := by
    have hmul := (commutator M).card_mul_index
    rw [hcomm_card, ← hfrat_eq, hfrat_idx] at hmul
    exact hmul.symm.trans (by ring)
  have hmax : IsMaximalClassPGroup p M :=
    (isMaximalClassPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube hM_card).mpr hnonab
  exact ⟨hM_card, hmax, hmax.natCard_center⟩

end MinimalNonabelianHelpers

end Papers.arxiv_2006_15737
