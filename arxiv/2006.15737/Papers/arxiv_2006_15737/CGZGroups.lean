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
public import Papers.arxiv_2006_15737.CGZCommutator
public import Papers.arxiv_2006_15737.FundamentalSubgroup
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Papers.arxiv_2006_15737.MaximalClassNormal
import Papers.arxiv_2006_15737.MaximalClassSubgroups
import PaperLib.GroupTheory.PGroup.BlackburnPowerCommutator
import PaperLib.GroupTheory.PGroup.MaximalClassPower
import Mathlib.RingTheory.Int.Basic

/-!
# $CGZ$-Groups of Exponent $p$

This module formalizes Section 5 (*$CGZ$-group of exponent $p$*, lines 502–568) of Noureddine
Snanou, *On p-groups of maximal class* (`arXiv:2006.15737v2`):

* Definition of a $CGZ$-group (`IsCGZGroup`): finite nonabelian $p$-group $G$ such that every
  nonabelian subgroup $H \le G$ satisfies $C_G(H) = Z(H)$.
* **Proposition 5.1** (`isCGZGroup_of_natCard_eq_prime_pow_four_of_exponent_of_indecomposable`,
  `isCGZGroup_of_natCard_eq_prime_pow_four_of_exponent_of_not_mulEquiv_prod`): an
  indecomposable group of order $p^4$ and exponent $p$ is a $CGZ$-group.
* **Lemma 5.1** (`isCGZGroup_of_subgroup`): every nonabelian subgroup of a $CGZ$-group is a
  $CGZ$-group.
* **Proposition 5.2** (`isCGZGroup_iff_isMaximalClassPGroup_and_exists_abelian_index_prime`): for
  $p \ge 3$, a nonabelian $p$-group of exponent $p$ is a $CGZ$-group if and only if it is of
  maximal class and possesses an abelian subgroup of index $p$.
* **Proposition 5.3** (`isCGZGroup_iff_forall_proper_nonabelian_isMaximalClassPGroup`,
  `not_isCGZGroup_fin_five_zmod_three`): a nonabelian group $G$ of order $p^n > p^4$ and exponent
  $p$ is a $CGZ$-group if and only if every proper nonabelian subgroup is of maximal class
  (with an elementary abelian counterexample on `(Fin 5 → Multiplicative (ZMod 3))` showing why
  non-commutativity cannot be omitted).
* **Proposition 5.4** (`isMulCommutative_commutator_of_isMaximalClassPGroup_of_isCGZGroup`,
  `isMulCommutative_firstTwoStepCentralizer_of_isMaximalClassPGroup_of_isCGZGroup`): in any
  maximal-class $CGZ$-group, $[G, G]$ is abelian (and for $p \ge 5$ or $p = 2$, $G_1$ is abelian).
* **Remark 5.1** (`firstTwoStepCentralizer_eq_centralizerMod_fundamentalSeries`): when $n \ge 4$,
  $G$ is a $CGZ$-group of order $p^n$ and exponent $p$, and $1 \le i \le n - 2$, one has
  $G_1 = C_G(G_i / G_{i+2})$.
* **Corollary 5.1** (`natCard_exp_le_prime_of_isCGZGroup_of_exponent`,
  `existsUnique_characteristic_elementaryAbelian_index_prime_of_isCGZGroup`,
  `cgz_heisenberg_zmod_three_counterexample`, `isCGZGroup_unipotentShiftFiveThree`): a
  $CGZ$-group of order $p^n$ and exponent $p$ ($p \ge 3$) satisfies $n \le p$, and when
  $4 \le n \le p$ it has a unique characteristic elementary abelian subgroup of index $p$
  (failing existence at $n = 3$ on `TauCeti.HeisenbergGroup (ZMod 3)`, and non-vacuous at
  $p = 5, n = 4$ on `Group.UnipotentShiftFiveThree`).

## Source correspondence

* `main.tex` (`arXiv:2006.15737v2`, Section 5, lines 502–568):
  * Definition of $CGZ$-group (lines 504–508): `IsCGZGroup`.
  * Proposition 5.1 (lines 510–515):
    `isCGZGroup_of_natCard_eq_prime_pow_four_of_exponent_of_indecomposable`,
    `isCGZGroup_of_natCard_eq_prime_pow_four_of_exponent_of_not_mulEquiv_prod`.
  * Lemma 5.1 (lines 517–524): `isCGZGroup_of_subgroup`.
  * Proposition 5.2 (lines 526–529):
    `isCGZGroup_iff_isMaximalClassPGroup_and_exists_abelian_index_prime`.
  * Proposition 5.3 (lines 532–545):
    `isCGZGroup_iff_forall_proper_nonabelian_isMaximalClassPGroup`,
    `not_isCGZGroup_fin_five_zmod_three`.
  * Proposition 5.4 (lines 547–549):
    `isMulCommutative_commutator_of_isMaximalClassPGroup_of_isCGZGroup`.
  * Remark 5.1 (lines 551–554):
    `firstTwoStepCentralizer_eq_centralizerMod_fundamentalSeries`.
  * Corollary 5.1 (lines 558–567): `natCard_exp_le_prime_of_isCGZGroup_of_exponent`,
    `existsUnique_characteristic_elementaryAbelian_index_prime_of_isCGZGroup`,
    `cgz_heisenberg_zmod_three_counterexample`, `isCGZGroup_unipotentShiftFiveThree`.

## Implementation notes

* **Proposition 5.3 (`main.tex` lines 532–536)**: requires $G$ to be nonabelian (implicit from
  the definition of a $CGZ$-group at lines 504–506); on the abelian group
  `Fin 5 → Multiplicative (ZMod 3)`, the condition on proper nonabelian subgroups holds vacuously
  while `¬ IsCGZGroup 3 (Fin 5 → Multiplicative (ZMod 3))`.
* **Remark 5.1 (`main.tex` lines 551–554)**: $G_1 = C_G(G_i / G_{i+2})$ ($1 \le i \le n - 2$)
  presupposes $n \ge 4$ (`firstTwoStepCentralizer` is defined for maximal-class $p$-groups of
  order $> p^3$ in Section 4).
* **Corollary 5.1 (`main.tex` lines 558–567)**: $n \le p$ holds for $3 \le n$, while existence and
  uniqueness of a characteristic elementary abelian subgroup of index $p$ require $4 \le n \le p$
  (failing existence at $n = 3$ on `TauCeti.HeisenbergGroup (ZMod 3)`, which is a $CGZ$-group of
  order $3^3$ and exponent $3$ with no characteristic subgroup of index $3$). See `README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2006_15737

universe u

open Subgroup
open scoped commutatorElement


section PropFiveTwoAndThree

private lemma isCGZGroup_of_isMaximalClassPGroup_of_abelian_index_prime {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hG : IsMaximalClassPGroup p G) {A : Subgroup G}
    (hA_ab : IsMulCommutative ↥A) (hA_idx : A.index = p) : IsCGZGroup p G := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  have : Group.IsNilpotent G := hG.isNilpotent
  have hA_coatom : IsCoatom A := Subgroup.isCoatom_of_index_prime (hA_idx ▸ hp)
  have hA_norm : A.Normal := (hG.isPGroup.normal_and_index_eq_prime_of_isCoatom hA_coatom).1
  refine ⟨hG.finite, hG.isPGroup, hG.not_isMulCommutative, fun H hH_nonab ↦ ?_⟩
  refine le_antisymm ?_ fun _ ⟨z, hz, hzx⟩ ↦
    Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [← hzx]; exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨y, hy⟩)
  intro x hx
  have hnot_le : ¬ H ≤ A := fun hle ↦ hH_nonab ⟨⟨fun a b ↦ Subtype.ext <| by
    simpa only [Subgroup.coe_mul] using
      congrArg Subtype.val (@mul_comm' _ _ hA_ab ⟨a.1, hle a.2⟩ ⟨b.1, hle b.2⟩)⟩⟩
  obtain ⟨h₁, hh₁H, hh₁A⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  have hsup_G : A ⊔ Subgroup.zpowers h₁ = ⊤ :=
    hA_coatom.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦
      hh₁A (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers h₁)))
  have hZ_eq_inf_cent : ∀ y : G, y ∉ A →
      Subgroup.center G = A ⊓ Subgroup.centralizer ({y} : Set G) := fun y hyA ↦ by
    have hsup_y : A ⊔ Subgroup.zpowers y = ⊤ :=
      hA_coatom.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦
        hyA (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers y)))
    refine le_antisymm ?_ (fun z ⟨hzA, hzC⟩ ↦ Subgroup.mem_center_iff.mpr fun g ↦ ?_)
    · intro z hz
      refine ⟨?_, Subgroup.mem_centralizer_iff.mpr fun w hw ↦
        Set.mem_singleton_iff.mp hw ▸ Subgroup.mem_center_iff.mp hz y⟩
      by_contra hz_notA
      have hsup_z : A ⊔ Subgroup.zpowers z = ⊤ :=
        hA_coatom.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦
          hz_notA (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers z)))
      exact hG.not_isMulCommutative ⟨⟨fun g₁ g₂ ↦ by
        have hg1 : g₁ ∈ A ⊔ Subgroup.zpowers z := hsup_z.symm ▸ Subgroup.mem_top g₁
        have hg2 : g₂ ∈ A ⊔ Subgroup.zpowers z := hsup_z.symm ▸ Subgroup.mem_top g₂
        rw [← SetLike.mem_coe, Subgroup.normal_mul] at hg1 hg2
        obtain ⟨a₁, ha1, w₁, hw1, rfl⟩ := Set.mem_mul.mp hg1
        obtain ⟨a₂, ha2, w₂, hw2, rfl⟩ := Set.mem_mul.mp hg2
        obtain ⟨k₁, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw1
        obtain ⟨k₂, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw2
        have hzk1 : ∀ g : G, z ^ k₁ * g = g * z ^ k₁ := fun g ↦
          (Commute.zpow_left (Subgroup.mem_center_iff.mp hz g).symm k₁).eq
        have hzk2 : ∀ g : G, z ^ k₂ * g = g * z ^ k₂ := fun g ↦
          (Commute.zpow_left (Subgroup.mem_center_iff.mp hz g).symm k₂).eq
        have ha12 : a₁ * a₂ = a₂ * a₁ :=
          congrArg Subtype.val (@mul_comm' _ _ hA_ab ⟨a₁, ha1⟩ ⟨a₂, ha2⟩)
        calc (a₁ * z ^ k₁) * (a₂ * z ^ k₂) = a₁ * (z ^ k₁ * a₂) * z ^ k₂ := by group
          _ = (a₁ * a₂) * (z ^ k₁ * z ^ k₂) := by rw [hzk1 a₂]; group
          _ = (a₂ * a₁) * (z ^ k₂ * z ^ k₁) := by rw [ha12, Commute.zpow_zpow_self z k₁ k₂]
          _ = a₂ * (z ^ k₂ * a₁) * z ^ k₁ := by rw [hzk2 a₁]; group
          _ = (a₂ * z ^ k₂) * (a₁ * z ^ k₁) := by group⟩⟩
    · have hg : g ∈ A ⊔ Subgroup.zpowers y := hsup_y.symm ▸ Subgroup.mem_top g
      rw [← SetLike.mem_coe, Subgroup.normal_mul] at hg
      obtain ⟨a, ha, w, hw, rfl⟩ := Set.mem_mul.mp hg
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
      have hza : z * a = a * z :=
        congrArg Subtype.val (@mul_comm' _ _ hA_ab ⟨z, hzA⟩ ⟨a, ha⟩)
      have hzy : y * z = z * y := Subgroup.mem_centralizer_iff.mp hzC y rfl
      have hzyk : y ^ k * z = z * y ^ k := (Commute.zpow_left hzy k).eq
      calc (a * y ^ k) * z = a * (y ^ k * z) := mul_assoc _ _ _
        _ = a * (z * y ^ k) := by rw [hzyk]
        _ = (a * z) * y ^ k := (mul_assoc _ _ _).symm
        _ = (z * a) * y ^ k := by rw [← hza]
        _ = z * (a * y ^ k) := mul_assoc _ _ _
  have hHx : x ∈ H := by
    by_cases hxA : x ∈ A
    · have hmem : x ∈ A ⊓ Subgroup.centralizer ({h₁} : Set G) :=
        ⟨hxA, Subgroup.mem_centralizer_iff.mpr fun y hy ↦
          Set.mem_singleton_iff.mp hy ▸ Subgroup.mem_centralizer_iff.mp hx h₁ hh₁H⟩
      rw [← hZ_eq_inf_cent h₁ hh₁A] at hmem
      by_contra hx_notH
      have hinf_ne : H ⊓ A ≠ ⊥ := fun hbot ↦ by
        let φ : ↥H →* (G ⧸ A) := (QuotientGroup.mk' A).comp H.subtype
        have hker : φ.ker ≤ Subgroup.center ↥H := fun ⟨u, huH⟩ hu_ker ↦ by
          have huA : u ∈ A := (QuotientGroup.eq_one_iff u).mp hu_ker
          have hu_bot : u ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_inf.mpr ⟨huH, huA⟩
          have hu1 : (⟨u, huH⟩ : ↥H) = 1 := Subtype.ext (Subgroup.mem_bot.mp hu_bot)
          rw [hu1]
          exact one_mem _
        have : IsCyclic (G ⧸ A) := isCyclic_of_prime_card (by rw [← Subgroup.index_eq_card, hA_idx])
        exact hH_nonab (MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center φ hker)
      have hinf_norm : (H ⊓ A).Normal := ⟨fun u ⟨huH, huA⟩ g ↦ by
        refine ⟨?_, hA_norm.conj_mem u huA g⟩
        have hg : g ∈ A ⊔ Subgroup.zpowers h₁ := hsup_G.symm ▸ Subgroup.mem_top g
        rw [← SetLike.mem_coe, Subgroup.normal_mul] at hg
        obtain ⟨a, ha, w, hw, rfl⟩ := Set.mem_mul.mp hg
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
        have hca : (h₁ ^ k) * u * (h₁ ^ k)⁻¹ ∈ H :=
          H.mul_mem (H.mul_mem (H.zpow_mem hh₁H k) huH) (H.inv_mem (H.zpow_mem hh₁H k))
        have hca_A : (h₁ ^ k) * u * (h₁ ^ k)⁻¹ ∈ A := hA_norm.conj_mem u huA (h₁ ^ k)
        have ha_c : a * ((h₁ ^ k) * u * (h₁ ^ k)⁻¹) = ((h₁ ^ k) * u * (h₁ ^ k)⁻¹) * a :=
          congrArg Subtype.val (@mul_comm' _ _ hA_ab ⟨a, ha⟩ ⟨_, hca_A⟩)
        have hgoal : (a * h₁ ^ k) * u * (a * h₁ ^ k)⁻¹ = h₁ ^ k * u * (h₁ ^ k)⁻¹ := by
          calc (a * h₁ ^ k) * u * (a * h₁ ^ k)⁻¹
              = a * (h₁ ^ k * u * (h₁ ^ k)⁻¹) * a⁻¹ := by group
            _ = (h₁ ^ k * u * (h₁ ^ k)⁻¹) * a * a⁻¹ := by rw [ha_c]
            _ = h₁ ^ k * u * (h₁ ^ k)⁻¹ := by group
        exact hgoal ▸ hca⟩
      obtain ⟨Z0, hZ0_le, -, hZ0_card⟩ := hG.isPGroup.exists_le_inf_center_card_eq_prime hinf_ne
      have hZ_eq_Z0 : Subgroup.center G = Z0 :=
        (Subgroup.eq_of_le_of_card_ge (hZ0_le.trans inf_le_right)
          (by rw [hZ0_card, hG.natCard_center])).symm
      exact hx_notH ((hZ_eq_Z0 ▸ (hZ0_le.trans inf_le_left)) hmem).1
    · exfalso
      have hinf_le_Z : H ⊓ A ≤ Subgroup.center G := fun u ⟨huH, huA⟩ ↦ by
        rw [hZ_eq_inf_cent x hxA]
        exact ⟨huA, Subgroup.mem_centralizer_iff.mpr fun w hw ↦
          Set.mem_singleton_iff.mp hw ▸ (Subgroup.mem_centralizer_iff.mp hx u huH).symm⟩
      let φ : ↥H →* (G ⧸ A) := (QuotientGroup.mk' A).comp H.subtype
      have hker : φ.ker ≤ Subgroup.center ↥H := fun ⟨u, huH⟩ hu_ker ↦
        Subgroup.mem_center_iff.mpr fun v ↦ Subtype.ext <| by
          have huA : u ∈ A := (QuotientGroup.eq_one_iff u).mp hu_ker
          simpa only [Subgroup.coe_mul] using
            Subgroup.mem_center_iff.mp (hinf_le_Z ⟨huH, huA⟩) v.1
      have : IsCyclic (G ⧸ A) := isCyclic_of_prime_card (by rw [← Subgroup.index_eq_card, hA_idx])
      exact hH_nonab (MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center φ hker)
  exact Subgroup.mem_map.mpr ⟨⟨x, hHx⟩, Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext
    (Subgroup.mem_centralizer_iff.mp hx y.1 y.2), rfl⟩

/-- **Proposition 5.2**: for $p \ge 3$, a finite nonabelian $p$-group $G$ of exponent $p$ is a
$CGZ$-group if and only if $G$ is of maximal class and possesses an abelian subgroup of index $p$.
-/
theorem isCGZGroup_iff_isMaximalClassPGroup_and_exists_abelian_index_prime
    {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {G : Type*} [Group G] [Finite G]
    (hpG : IsPGroup p G) (hnonab : ¬ IsMulCommutative G) (hexp : Monoid.exponent G = p) :
    IsCGZGroup p G ↔
      IsMaximalClassPGroup p G ∧ ∃ A : Subgroup G, IsMulCommutative ↥A ∧ A.index = p := by
  have hp_prime : p.Prime := Fact.out
  have hpow : ∀ x : G, x ^ p = 1 := fun x ↦ hexp ▸ Monoid.pow_exponent_eq_one x
  constructor
  · intro hCGZ
    obtain ⟨B, hB_nonab, hB_min⟩ := exists_minimal_nonabelian_subgroup hnonab
    obtain ⟨hB_card, -, -⟩ := minimal_nonabelian_of_exponent_prime_card_cube
      (hpG.to_subgroup B) hB_nonab (fun K hK ↦ by
        let K' := K.map B.subtype
        have hK'_lt : K' < B := lt_of_le_of_ne (Subgroup.map_subtype_le K) fun heq ↦ hK.ne <|
          eq_top_iff.mpr fun x _ ↦ by
            have hxK' : x.1 ∈ K' := heq.symm ▸ x.2
            obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hxK'
            exact Subtype.ext hyx ▸ hy
        let eK : ↥K ≃* ↥K' := Subgroup.equivMapOfInjective K B.subtype B.subtype_injective
        have hK'_ab := hB_min K' hK'_lt
        exact ⟨⟨fun a b ↦ eK.injective (by rw [map_mul, map_mul, mul_comm' (eK a) (eK b)])⟩⟩)
      (fun x ↦ Subtype.ext (hpow x.1))
    have hCB_lt : Subgroup.centralizer (B : Set G) < B := by
      have hCB_eq := hCGZ.2.2.2 B hB_nonab
      have hCB_le : Subgroup.centralizer (B : Set G) ≤ B := by
        rw [hCB_eq]; rintro _ ⟨x, -, rfl⟩; exact x.2
      refine lt_of_le_of_ne hCB_le fun heq ↦ hB_nonab ?_
      rw [hCB_eq] at heq
      exact ⟨⟨fun a b ↦ Subtype.ext <| by
        have ha : a.1 ∈ (Subgroup.center ↥B).map B.subtype := heq.symm ▸ a.2
        obtain ⟨u, hu, hua⟩ := Subgroup.mem_map.mp ha
        have hua' : (u : G) = a.1 := hua
        change a.1 * b.1 = b.1 * a.1
        rw [← hua']
        exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp hu b)).symm⟩⟩
    have hmax : IsMaximalClassPGroup p G :=
      isMaximalClassPGroup_of_nonabelian_cube_centralizer_lt hpG hB_nonab hB_card hCB_lt
    refine ⟨hmax, ?_⟩
    obtain ⟨n, hn3, hcard, -⟩ := isMaximalClassPGroup_iff.mp hmax
    rcases eq_or_lt_of_le hn3 with rfl | hn4
    · have : Group.IsNilpotent G := hmax.isNilpotent
      have : Nontrivial G := hmax.nontrivial
      obtain ⟨A, hA_coatom, -⟩ :=
        (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
      obtain ⟨-, hA_idx⟩ := hpG.normal_and_index_eq_prime_of_isCoatom hA_coatom
      have hA_card : Nat.card ↥A = p ^ 2 := by
        have hmul := A.card_mul_index
        rw [hA_idx, hcard, show p ^ 3 = p ^ 2 * p by ring] at hmul
        exact Nat.eq_of_mul_eq_mul_right hp_prime.pos hmul
      exact ⟨A, IsPGroup.isMulCommutative_of_card_eq_prime_sq hA_card, hA_idx⟩
    · let R := Group.maximalClassSeries G (n - 2)
      have hR_card : Nat.card ↥R = p ^ 2 := by
        rw [hmax.natCard_maximalClassSeries hcard (by omega) (by omega),
          show n - (n - 2) = 2 by omega]
      have hR_not_Z : ¬ R ≤ Subgroup.center G := fun hle ↦ by
        have := Subgroup.card_le_of_le hle
        rw [hR_card, hmax.natCard_center] at this
        have hp_gt : 1 < p := hp_prime.one_lt
        nlinarith
      let C := Subgroup.centralizer (R : Set G)
      let φ : (G ⧸ C) →* MulAut ↥R := QuotientGroup.lift C (MulAut.conjNormal (G := G) (H := R))
        fun g hg ↦ MulEquiv.ext fun ⟨r, hr⟩ ↦ Subtype.ext <| by
          have hgr := (Subgroup.mem_centralizer_iff.mp hg r hr).symm
          simp only [MulAut.conjNormal_apply, MulAut.one_apply]
          rw [hgr, mul_inv_cancel_right]
      have hφ_inj : Function.Injective φ := by
        rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
        rintro q hq
        induction q using QuotientGroup.induction_on with
        | _ g =>
          rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
          intro r hr
          have h1 : φ (QuotientGroup.mk g) = 1 := hq
          have hgr : g * r * g⁻¹ = r :=
            congrArg (fun f : MulAut ↥R ↦ (f ⟨r, hr⟩ : G)) h1
          exact (mul_inv_eq_iff_eq_mul.mp hgr).symm
      have hC_ne_top : C ≠ ⊤ := fun htop ↦ hR_not_Z fun r hr ↦
        Subgroup.mem_center_iff.mpr fun g ↦
          (Subgroup.mem_centralizer_iff.mp
            (by change g ∈ C; rw [htop]; exact Subgroup.mem_top g) r hr).symm
      have hdvd_idx : C.index ∣ Nat.card (MulAut ↥R) := by
        rw [C.index_eq_card]
        exact Subgroup.card_dvd_of_injective φ hφ_inj
      obtain ⟨k, hk⟩ := (hpG.to_quotient C).exists_card_eq
      rw [← C.index_eq_card] at hk
      have hk_pos : 1 ≤ k := by
        by_contra hk0; rw [show k = 0 by omega, pow_zero] at hk
        exact hC_ne_top (Subgroup.index_eq_one.mp hk)
      have hk_le1 : k ≤ 1 := by
        by_contra hk2
        have hp2_dvd : p ^ 2 ∣ C.index := by
          rw [hk]; exact Nat.pow_dvd_pow p (by omega)
        exact not_prime_sq_dvd_natCard_mulAut_of_card_eq_prime_sq hR_card (hp2_dvd.trans hdvd_idx)
      have hC_idx : C.index = p := by rw [hk, show k = 1 by omega, pow_one]
      have hC_ab : IsMulCommutative ↥C := by
        by_contra hC_nonab
        have hC_cgz := isCGZGroup_of_subgroup hCGZ hC_nonab
        obtain ⟨B', hB'_nonab, hB'_min⟩ := exists_minimal_nonabelian_subgroup hC_nonab
        obtain ⟨hB'_card, -, -⟩ := minimal_nonabelian_of_exponent_prime_card_cube
          (hC_cgz.2.1.to_subgroup B') hB'_nonab (fun K hK ↦ by
            let K' := K.map B'.subtype
            have hK'_lt : K' < B' := lt_of_le_of_ne (Subgroup.map_subtype_le K) fun heq ↦ hK.ne <|
              eq_top_iff.mpr fun x _ ↦ by
                have hxK' : x.1 ∈ K' := heq.symm ▸ x.2
                obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hxK'
                exact Subtype.ext hyx ▸ hy
            let eK : ↥K ≃* ↥K' := Subgroup.equivMapOfInjective K B'.subtype B'.subtype_injective
            have hK'_ab := hB'_min K' hK'_lt
            exact ⟨⟨fun a b ↦ eK.injective (by rw [map_mul, map_mul, mul_comm' (eK a) (eK b)])⟩⟩)
          (fun x ↦ Subtype.ext (Subtype.ext (hpow x.1.1)))
        have hCB'_lt : Subgroup.centralizer (B' : Set ↥C) < B' := by
          have hCB'_eq := hC_cgz.2.2.2 B' hB'_nonab
          have hCB'_le : Subgroup.centralizer (B' : Set ↥C) ≤ B' := by
            rw [hCB'_eq]; rintro _ ⟨x, -, rfl⟩; exact x.2
          refine lt_of_le_of_ne hCB'_le fun heq ↦ hB'_nonab ?_
          rw [hCB'_eq] at heq
          exact ⟨⟨fun a b ↦ Subtype.ext <| by
            have ha : a.1 ∈ (Subgroup.center ↥B').map B'.subtype := heq.symm ▸ a.2
            obtain ⟨u, hu, hua⟩ := Subgroup.mem_map.mp ha
            have hua' : (u : ↥C) = a.1 := hua
            change a.1 * b.1 = b.1 * a.1
            rw [← hua']
            exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp hu b)).symm⟩⟩
        have hC_max : IsMaximalClassPGroup p ↥C :=
          isMaximalClassPGroup_of_nonabelian_cube_centralizer_lt hC_cgz.2.1 hB'_nonab hB'_card
            hCB'_lt
        have hR_le_C : R ≤ C := fun r hr ↦ Subgroup.mem_centralizer_iff.mpr fun r' hr' ↦ by
          have hG2_eq : Group.maximalClassSeries G 2 = commutator G :=
            Group.maximalClassSeries_two G
          have hR_le_G2 : R ≤ Group.maximalClassSeries G 2 :=
            Group.maximalClassSeries_antitone G (by omega : 2 ≤ n - 2)
          have hG2_ab : IsMulCommutative ↥(commutator G) :=
            isMulCommutative_commutator_of_isMaximalClassPGroup_of_isCGZGroup hmax hCGZ
          exact congrArg Subtype.val (@mul_comm' _ _ hG2_ab
            ⟨r', hG2_eq ▸ hR_le_G2 hr'⟩ ⟨r, hG2_eq ▸ hR_le_G2 hr⟩)
        have hR_le_ZC : R.subgroupOf C ≤ Subgroup.center ↥C := fun ⟨r, _⟩ hrR ↦
          Subgroup.mem_center_iff.mpr fun ⟨c, hcC⟩ ↦ Subtype.ext <|
            (Subgroup.mem_centralizer_iff.mp hcC r hrR).symm
        have hle := Subgroup.card_le_of_le hR_le_ZC
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hR_le_C).toEquiv, hR_card,
          hC_max.natCard_center] at hle
        have hp_gt : 1 < p := hp_prime.one_lt
        nlinarith
      exact ⟨C, hC_ab, hC_idx⟩
  · rintro ⟨hmax, A, hA_ab, hA_idx⟩
    exact isCGZGroup_of_isMaximalClassPGroup_of_abelian_index_prime hmax hA_ab hA_idx

private lemma mem_sup_zpowers_of_commute {G : Type*} [Group G] {B : Subgroup G} {x g : G}
    (hx : x ∈ Subgroup.centralizer (B : Set G)) (hg : g ∈ B ⊔ Subgroup.zpowers x) :
    ∃ b ∈ B, ∃ z ∈ Subgroup.zpowers x, g = b * z := by
  let S : Subgroup G :=
    { carrier := {y : G | ∃ b ∈ B, ∃ z ∈ Subgroup.zpowers x, y = b * z}
      one_mem' := ⟨1, one_mem B, 1, one_mem _, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨b₁, hb1, z₁, hz1, rfl⟩ ⟨b₂, hb2, z₂, hz2, rfl⟩
        obtain ⟨k₁, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz1
        have hcomm : x ^ k₁ * b₂ = b₂ * x ^ k₁ :=
          (Commute.zpow_left (Subgroup.mem_centralizer_iff.mp hx b₂ hb2).symm k₁).eq
        refine ⟨b₁ * b₂, mul_mem hb1 hb2, x ^ k₁ * z₂, mul_mem hz1 hz2, ?_⟩
        calc (b₁ * x ^ k₁) * (b₂ * z₂) = b₁ * (x ^ k₁ * b₂) * z₂ := by group
          _ = b₁ * (b₂ * x ^ k₁) * z₂ := by rw [hcomm]
          _ = (b₁ * b₂) * (x ^ k₁ * z₂) := by group
      inv_mem' := by
        rintro _ ⟨b, hb, z, hz, rfl⟩
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        have hcomm : (x ^ k)⁻¹ * b⁻¹ = b⁻¹ * (x ^ k)⁻¹ := by
          have h1 : b * x ^ k = x ^ k * b :=
            (Commute.zpow_right (Subgroup.mem_centralizer_iff.mp hx b hb) k).eq
          calc (x ^ k)⁻¹ * b⁻¹ = (b * x ^ k)⁻¹ := (mul_inv_rev b (x ^ k)).symm
            _ = (x ^ k * b)⁻¹ := by rw [h1]
            _ = b⁻¹ * (x ^ k)⁻¹ := mul_inv_rev (x ^ k) b
        refine ⟨b⁻¹, inv_mem hb, (x ^ k)⁻¹, inv_mem hz, ?_⟩
        rw [mul_inv_rev, hcomm] }
  have hle : B ⊔ Subgroup.zpowers x ≤ S :=
    sup_le (fun b hb ↦ ⟨b, hb, 1, one_mem _, (mul_one b).symm⟩)
      (fun z hz ↦ ⟨1, one_mem B, z, hz, (one_mul z).symm⟩)
  exact hle hg

/-- **Proposition 5.3**: for $p \ge 3$, a finite nonabelian $p$-group $G$ of order $p^n > p^4$ and
exponent $p$ is a $CGZ$-group if and only if every proper nonabelian subgroup of $G$ is of maximal
class. -/
theorem isCGZGroup_iff_forall_proper_nonabelian_isMaximalClassPGroup
    {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {G : Type*} [Group G] [Finite G]
    (hpG : IsPGroup p G) (hnonab : ¬ IsMulCommutative G)
    (hcard_gt : p ^ 4 < Nat.card G) (hexp : Monoid.exponent G = p) :
    IsCGZGroup p G ↔
      ∀ H : Subgroup G, H < ⊤ → ¬ IsMulCommutative ↥H → IsMaximalClassPGroup p H := by
  have hp_prime : p.Prime := Fact.out
  have hpow : ∀ x : G, x ^ p = 1 := fun x ↦ hexp ▸ Monoid.pow_exponent_eq_one x
  have hexp_sub : ∀ H : Subgroup G, ¬ IsMulCommutative ↥H → Monoid.exponent ↥H = p := fun H hH ↦ by
    have : Nontrivial ↥H := by
      by_contra htriv
      rw [not_nontrivial_iff_subsingleton] at htriv
      exact hH inferInstance
    obtain ⟨x, hx1⟩ := exists_ne (1 : ↥H)
    have hxp : x ^ p = 1 := Subtype.ext (hpow x.1)
    have hord : orderOf x = p := orderOf_eq_prime hxp hx1
    exact Nat.dvd_antisymm
      (Monoid.exponent_dvd_of_forall_pow_eq_one fun y ↦ Subtype.ext (hpow y.1))
      (hord ▸ Monoid.order_dvd_exponent x)
  constructor
  · intro hCGZ H _ hH_nonab
    have hH_cgz : IsCGZGroup p ↥H := isCGZGroup_of_subgroup hCGZ hH_nonab
    exact ((isCGZGroup_iff_isMaximalClassPGroup_and_exists_abelian_index_prime hp
      (hpG.to_subgroup H) hH_nonab (hexp_sub H hH_nonab)).mp hH_cgz).1
  · intro hall
    obtain ⟨B, hB_nonab, hB_min⟩ := exists_minimal_nonabelian_subgroup hnonab
    obtain ⟨hB_card, -, hZB_card⟩ := minimal_nonabelian_of_exponent_prime_card_cube
      (hpG.to_subgroup B) hB_nonab (fun K hK ↦ by
        let K' := K.map B.subtype
        have hK'_lt : K' < B := lt_of_le_of_ne (Subgroup.map_subtype_le K) fun heq ↦ hK.ne <|
          eq_top_iff.mpr fun x _ ↦ by
            have hxK' : x.1 ∈ K' := heq.symm ▸ x.2
            obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hxK'
            exact Subtype.ext hyx ▸ hy
        let eK : ↥K ≃* ↥K' := Subgroup.equivMapOfInjective K B.subtype B.subtype_injective
        have hK'_ab := hB_min K' hK'_lt
        exact ⟨⟨fun a b ↦ eK.injective (by rw [map_mul, map_mul, mul_comm' (eK a) (eK b)])⟩⟩)
      (fun x ↦ Subtype.ext (hpow x.1))
    have hCB_lt : Subgroup.centralizer (B : Set G) < B := by
      have hCB_le : Subgroup.centralizer (B : Set G) ≤ B := by
        intro x hx
        by_contra hx_notB
        let K : Subgroup G := B ⊔ Subgroup.zpowers x
        have hK_le : Nat.card ↥K ≤ p ^ 4 := by
          have hcomm_bx : ∀ b ∈ B, ∀ z ∈ Subgroup.zpowers x, b * z = z * b := fun b hb z hz ↦ by
            obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
            exact (Commute.zpow_right (Subgroup.mem_centralizer_iff.mp hx b hb) k).eq
          let φ : ↥B × ↥(Subgroup.zpowers x) →* ↥K :=
            { toFun := fun u ↦ ⟨u.1.1 * u.2.1,
                mul_mem (Subgroup.mem_sup_left u.1.2) (Subgroup.mem_sup_right u.2.2)⟩
              map_one' := Subtype.ext (mul_one 1)
              map_mul' := fun a b ↦ Subtype.ext <| by
                change (a.1.1 * b.1.1) * (a.2.1 * b.2.1) = (a.1.1 * a.2.1) * (b.1.1 * b.2.1)
                have hba := hcomm_bx b.1.1 b.1.2 a.2.1 a.2.2
                calc (a.1.1 * b.1.1) * (a.2.1 * b.2.1)
                    = a.1.1 * (b.1.1 * a.2.1) * b.2.1 := by group
                  _ = a.1.1 * (a.2.1 * b.1.1) * b.2.1 := by rw [hba]
                  _ = (a.1.1 * a.2.1) * (b.1.1 * b.2.1) := by group }
          have hφ_surj : Function.Surjective φ := fun ⟨g, hg⟩ ↦ by
            obtain ⟨b, hb, z, hz, rfl⟩ := mem_sup_zpowers_of_commute hx hg
            exact ⟨(⟨b, hb⟩, ⟨z, hz⟩), rfl⟩
          have hcard_mul := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
          rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv,
            MonoidHom.range_eq_top.mpr hφ_surj, Subgroup.card_top, Nat.card_prod] at hcard_mul
          have hdiv : Nat.card ↥K ≤ Nat.card ↥B * Nat.card ↥(Subgroup.zpowers x) := by
            rw [hcard_mul]; exact Nat.le_mul_of_pos_right _ Nat.card_pos
          have hz_card : Nat.card ↥(Subgroup.zpowers x) = p :=
            (Nat.card_zpowers x).trans (orderOf_eq_prime (hpow x) fun h1 ↦
              hx_notB (h1 ▸ one_mem B))
          rw [hB_card, hz_card, show p ^ 3 * p = p ^ 4 by ring] at hdiv
          exact hdiv
        have hK_lt : K < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
          have : Nat.card ↥K = Nat.card G := by rw [htop, Subgroup.card_top]
          omega
        have hK_nonab : ¬ IsMulCommutative ↥K := fun hK_ab ↦ hB_nonab ⟨⟨fun a b ↦ Subtype.ext <| by
          simpa only [Subgroup.coe_mul] using
            congrArg Subtype.val (@mul_comm' _ _ hK_ab
              ⟨a.1, Subgroup.mem_sup_left a.2⟩ ⟨b.1, Subgroup.mem_sup_left b.2⟩)⟩⟩
        have hK_max := hall K hK_lt hK_nonab
        have hZB_le_ZK : (Subgroup.center ↥B).map B.subtype ≤
            (Subgroup.center ↥K).map K.subtype := by
          rintro _ ⟨z, hz, rfl⟩
          refine Subgroup.mem_map.mpr ⟨⟨z.1, Subgroup.mem_sup_left z.2⟩,
            Subgroup.mem_center_iff.mpr fun ⟨w, hw⟩ ↦ Subtype.ext ?_, rfl⟩
          change w * z.1 = z.1 * w
          obtain ⟨b, hb, z', hz', rfl⟩ := mem_sup_zpowers_of_commute hx hw
          have hzb : b * z.1 = z.1 * b :=
            congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨b, hb⟩)
          have hzz' : z' * z.1 = z.1 * z' := by
            obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz'
            exact (Commute.zpow_left
              (Subgroup.mem_centralizer_iff.mp hx z.1 z.2).symm k).eq
          calc (b * z') * z.1 = b * (z' * z.1) := mul_assoc _ _ _
            _ = b * (z.1 * z') := by rw [hzz']
            _ = (b * z.1) * z' := (mul_assoc _ _ _).symm
            _ = (z.1 * b) * z' := by rw [hzb]
            _ = z.1 * (b * z') := mul_assoc _ _ _
        have hZB_card_eq : Nat.card ↥((Subgroup.center ↥B).map B.subtype) =
            Nat.card ↥((Subgroup.center ↥K).map K.subtype) := by
          rw [Nat.card_congr (Subgroup.equivMapOfInjective _ B.subtype
              B.subtype_injective).toEquiv.symm,
            Nat.card_congr (Subgroup.equivMapOfInjective _ K.subtype
              K.subtype_injective).toEquiv.symm,
            hZB_card, hK_max.natCard_center]
        have hZB_eq := Subgroup.eq_of_le_of_card_ge hZB_le_ZK hZB_card_eq.ge
        have hx_ZK : x ∈ (Subgroup.center ↥K).map K.subtype := Subgroup.mem_map.mpr
          ⟨⟨x, Subgroup.mem_sup_right (Subgroup.mem_zpowers x)⟩,
            Subgroup.mem_center_iff.mpr fun ⟨w, hw⟩ ↦ Subtype.ext <| by
              change w * x = x * w
              obtain ⟨b, hb, z', hz', rfl⟩ := mem_sup_zpowers_of_commute hx hw
              have hbx : b * x = x * b := Subgroup.mem_centralizer_iff.mp hx b hb
              have hz'x : z' * x = x * z' := by
                obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz'
                exact (Commute.zpow_left rfl k).eq
              calc (b * z') * x = b * (z' * x) := mul_assoc _ _ _
                _ = b * (x * z') := by rw [hz'x]
                _ = (b * x) * z' := (mul_assoc _ _ _).symm
                _ = (x * b) * z' := by rw [hbx]
                _ = x * (b * z') := mul_assoc _ _ _, rfl⟩
        rw [← hZB_eq] at hx_ZK
        obtain ⟨u, -, rfl⟩ := Subgroup.mem_map.mp hx_ZK
        exact hx_notB u.2
      refine lt_of_le_of_ne hCB_le fun heq ↦ hB_nonab ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
      exact (Subgroup.mem_centralizer_iff.mp (heq.symm ▸ a.2) b.1 b.2).symm
    have hmax : IsMaximalClassPGroup p G :=
      isMaximalClassPGroup_of_nonabelian_cube_centralizer_lt hpG hB_nonab hB_card hCB_lt
    obtain ⟨n, -, hcard, -⟩ := isMaximalClassPGroup_iff.mp hmax
    have hn5 : 5 ≤ n := by
      have := (Nat.pow_lt_pow_iff_right hp_prime.one_lt).mp (hcard ▸ hcard_gt); omega
    let R := Group.maximalClassSeries G (n - 2)
    have hR_card : Nat.card ↥R = p ^ 2 := by
      rw [hmax.natCard_maximalClassSeries hcard (by omega) (by omega),
        show n - (n - 2) = 2 by omega]
    have hR_not_Z : ¬ R ≤ Subgroup.center G := fun hle ↦ by
      have := Subgroup.card_le_of_le hle
      rw [hR_card, hmax.natCard_center] at this
      have hp_gt : 1 < p := hp_prime.one_lt; nlinarith
    let C := Subgroup.centralizer (R : Set G)
    let φ : (G ⧸ C) →* MulAut ↥R := QuotientGroup.lift C (MulAut.conjNormal (G := G) (H := R))
      fun g hg ↦ MulEquiv.ext fun ⟨r, hr⟩ ↦ Subtype.ext <| by
        have hgr := (Subgroup.mem_centralizer_iff.mp hg r hr).symm
        simp only [MulAut.conjNormal_apply, MulAut.one_apply]
        rw [hgr, mul_inv_cancel_right]
    have hφ_inj : Function.Injective φ := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      rintro q hq
      induction q using QuotientGroup.induction_on with
      | _ g =>
        rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
        intro r hr
        have h1 : φ (QuotientGroup.mk g) = 1 := hq
        have hgr : g * r * g⁻¹ = r :=
          congrArg (fun f : MulAut ↥R ↦ (f ⟨r, hr⟩ : G)) h1
        exact (mul_inv_eq_iff_eq_mul.mp hgr).symm
    have hC_ne_top : C ≠ ⊤ := fun htop ↦ hR_not_Z fun r hr ↦
      Subgroup.mem_center_iff.mpr fun g ↦
        (Subgroup.mem_centralizer_iff.mp
          (by change g ∈ C; rw [htop]; exact Subgroup.mem_top g) r hr).symm
    have hdvd_idx : C.index ∣ Nat.card (MulAut ↥R) := by
      rw [C.index_eq_card]; exact Subgroup.card_dvd_of_injective φ hφ_inj
    obtain ⟨k, hk⟩ := (hpG.to_quotient C).exists_card_eq
    rw [← C.index_eq_card] at hk
    have hk_pos : 1 ≤ k := by
      by_contra hk0; rw [show k = 0 by omega, pow_zero] at hk
      exact hC_ne_top (Subgroup.index_eq_one.mp hk)
    have hk_le1 : k ≤ 1 := by
      by_contra hk2
      have hp2_dvd : p ^ 2 ∣ C.index := by rw [hk]; exact Nat.pow_dvd_pow p (by omega)
      exact not_prime_sq_dvd_natCard_mulAut_of_card_eq_prime_sq hR_card (hp2_dvd.trans hdvd_idx)
    have hC_idx : C.index = p := by rw [hk, show k = 1 by omega, pow_one]
    have hC_ab : IsMulCommutative ↥C := by
      by_contra hC_nonab
      have hC_max := hall C (lt_top_iff_ne_top.mpr hC_ne_top) hC_nonab
      have hR_le_C : R ≤ C := fun r hr ↦ Subgroup.mem_centralizer_iff.mpr fun r' hr' ↦ by
        have hR_cyc_or_ab : IsMulCommutative ↥R :=
          IsPGroup.isMulCommutative_of_card_eq_prime_sq hR_card
        exact congrArg Subtype.val (@mul_comm' _ _ hR_cyc_or_ab ⟨r', hr'⟩ ⟨r, hr⟩)
      have hR_le_ZC : R.subgroupOf C ≤ Subgroup.center ↥C := fun ⟨r, _⟩ hrR ↦
        Subgroup.mem_center_iff.mpr fun ⟨c, hcC⟩ ↦ Subtype.ext <|
          (Subgroup.mem_centralizer_iff.mp hcC r hrR).symm
      have hle := Subgroup.card_le_of_le hR_le_ZC
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hR_le_C).toEquiv, hR_card,
        hC_max.natCard_center] at hle
      have hp_gt : 1 < p := hp_prime.one_lt; nlinarith
    exact isCGZGroup_of_isMaximalClassPGroup_of_abelian_index_prime hmax hC_ab hC_idx

/-- Sharpness witness for **Proposition 5.3**: the elementary abelian group
`Fin 5 → Multiplicative (ZMod 3)` of order $3^5 > 3^4$ and exponent $3$ satisfies the
proper-nonabelian-subgroup hypothesis vacuously, yet is not a $CGZ$-group (showing non-commutativity
cannot be omitted). -/
theorem not_isCGZGroup_fin_five_zmod_three :
    let G := Fin 5 → Multiplicative (ZMod 3)
    Finite G ∧ IsPGroup 3 G ∧ 3 ^ 4 < Nat.card G ∧ Monoid.exponent G = 3 ∧
      (∀ H : Subgroup G, H < ⊤ → ¬ IsMulCommutative ↥H → IsMaximalClassPGroup 3 H) ∧
      ¬ IsCGZGroup 3 G := by
  intro G
  have hcard : Nat.card G = 3 ^ 5 := by
    rw [Nat.card_fun, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hpow : ∀ x : G, x ^ 3 = 1 := fun x ↦ by
    ext i
    have hadd : ∀ t : ZMod 3, t + t + t = 0 := by decide
    change (x i) ^ (1 + 1 + 1) = 1
    rw [pow_add, pow_add, pow_one]
    let y := Multiplicative.toAdd (x i)
    have hsum : x i * x i * x i = Multiplicative.ofAdd (y + y + y) := rfl
    rw [hsum, hadd, ofAdd_zero]
  have hpG : IsPGroup 3 G := fun x ↦ ⟨1, by simpa using hpow x⟩
  have hexp : Monoid.exponent G = 3 := by
    let g : G := fun _ ↦ Multiplicative.ofAdd (1 : ZMod 3)
    have hg1 : g ≠ 1 := fun h ↦ by
      have h0 : (1 : ZMod 3) = 0 := congrArg (fun f : G ↦ Multiplicative.toAdd (f 0)) h
      exact absurd h0 (by decide)
    have hord : orderOf g = 3 := orderOf_eq_prime (hpow g) hg1
    have hdvd := Monoid.order_dvd_exponent g
    rw [hord] at hdvd
    exact Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one hpow) hdvd
  have hvac : ∀ H : Subgroup G, H < ⊤ → ¬ IsMulCommutative ↥H → IsMaximalClassPGroup 3 H :=
    fun H _ hH ↦ absurd ⟨⟨fun a b ↦ Subtype.ext (mul_comm a.1 b.1)⟩⟩ hH
  have hnot_cgz : ¬ IsCGZGroup 3 G := fun hcgz ↦
    hcgz.2.2.1 ⟨⟨fun a b ↦ mul_comm a b⟩⟩
  exact ⟨inferInstance, hpG, by rw [hcard]; decide, hexp, hvac, hnot_cgz⟩

end PropFiveTwoAndThree

section RemarkAndCorollaryFiveOne

private lemma isMaximalClassPGroup_and_abelian_firstTwoStepCentralizer_of_isCGZGroup
    {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {G : Type*} [Group G] (hCGZ : IsCGZGroup p G)
    {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) (hexp : Monoid.exponent G = p) :
    IsMaximalClassPGroup p G ∧ IsMulCommutative ↥(Group.firstTwoStepCentralizer G) := by
  have hp_prime : p.Prime := Fact.out
  have : Finite G := hCGZ.1
  obtain ⟨hmax, A, hA_ab, hA_idx⟩ :=
    (isCGZGroup_iff_isMaximalClassPGroup_and_exists_abelian_index_prime hp hCGZ.2.1 hCGZ.2.2.1
      hexp).mp hCGZ
  have hA_coatom : IsCoatom A := Subgroup.isCoatom_of_index_prime (hA_idx ▸ hp_prime)
  have hcomm_le_A : commutator G ≤ A := hmax.frattini_eq_commutator ▸ frattini_le_coatom hA_coatom
  have hA_le_G1 : A ≤ Group.firstTwoStepCentralizer G := by
    rw [Group.le_firstTwoStepCentralizer_iff, Subgroup.top_lowerCentralSeries_one]
    exact ((Subgroup.commutator_mono le_rfl hcomm_le_A).trans_eq
      (eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun a ha b hb ↦ Subgroup.mem_bot.mpr
        (commutatorElement_eq_one_iff_mul_comm.mpr
          (congrArg Subtype.val (@mul_comm' _ _ hA_ab ⟨a, ha⟩ ⟨b, hb⟩)))))).trans bot_le
  have hA_eq_G1 : A = Group.firstTwoStepCentralizer G := by
    refine Subgroup.eq_of_le_of_card_ge hA_le_G1 ?_
    have hmulA := A.card_mul_index
    have hmulG1 := (Group.firstTwoStepCentralizer G).card_mul_index
    rw [hA_idx, hcard] at hmulA
    rw [hmax.index_firstTwoStepCentralizer hcard hn, hcard] at hmulG1
    exact (Nat.eq_of_mul_eq_mul_right hp_prime.pos (hmulG1.trans hmulA.symm)).le
  exact ⟨hmax, hA_eq_G1 ▸ hA_ab⟩

/-- **Remark 5.1**: if $G$ is a $CGZ$-group of order $p^n$ ($n \ge 4$) and exponent $p$, then for
all $1 \le i \le n - 2$ the fundamental subgroup satisfies
$G_1 = C_G(G_i / G_{i+2})$. -/
theorem firstTwoStepCentralizer_eq_centralizerMod_fundamentalSeries
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] (hCGZ : IsCGZGroup p G)
    {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) (hexp : Monoid.exponent G = p)
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n - 2) :
    Group.firstTwoStepCentralizer G =
      Subgroup.centralizerMod (fundamentalSeries G i) (fundamentalSeries G (i + 2)) := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    rcases hp_prime.eq_two_or_odd' with rfl | hp_odd
    · exfalso; apply hCGZ.2.2.1
      have hpow2 : ∀ x : G, x ^ 2 = 1 := fun x ↦ hexp ▸ Monoid.pow_exponent_eq_one x
      exact ⟨⟨fun a b ↦ by
        have hab : a * b = (a * b)⁻¹ := mul_eq_one_iff_eq_inv.mp (by simpa [sq] using hpow2 (a * b))
        have ha : a⁻¹ = a := (mul_eq_one_iff_eq_inv.mp (by simpa [sq] using hpow2 a)).symm
        have hb : b⁻¹ = b := (mul_eq_one_iff_eq_inv.mp (by simpa [sq] using hpow2 b)).symm
        rw [mul_inv_rev, ha, hb] at hab
        exact hab⟩⟩
    · obtain ⟨t, ht⟩ := hp_odd; have := hp_prime.two_le; omega
  obtain ⟨hmax, hG1_ab⟩ := isMaximalClassPGroup_and_abelian_firstTwoStepCentralizer_of_isCGZGroup
    hp3 hCGZ hcard hn hexp
  have : Finite G := hCGZ.1
  let G₁ := Group.firstTwoStepCentralizer G
  have hG1_coatom : IsCoatom G₁ := Subgroup.isCoatom_of_index_prime <| by
    rw [hmax.index_firstTwoStepCentralizer hcard hn]; exact hp_prime
  have hGi_le : fundamentalSeries G i ≤ G₁ := by
    rcases eq_or_lt_of_le hi1 with rfl | hi2
    · rw [fundamentalSeries_one]
    · rw [fundamentalSeries_of_two_le G hi2]
      exact ((⊤ : Subgroup G).lowerCentralSeries_antitone (by omega : 1 ≤ i - 1)).trans
        ((Subgroup.top_lowerCentralSeries_one (G := G)) ▸
          Group.commutator_le_firstTwoStepCentralizer G)
  have hle : G₁ ≤ Subgroup.centralizerMod (fundamentalSeries G i)
      (fundamentalSeries G (i + 2)) := by
    rw [Subgroup.le_centralizerMod_iff]
    refine ((Subgroup.commutator_mono le_rfl hGi_le).trans_eq ?_).trans bot_le
    exact commutator_self_eq_bot_iff.mpr hG1_ab
  have hne_top : Subgroup.centralizerMod (fundamentalSeries G i)
      (fundamentalSeries G (i + 2)) ≠ ⊤ := by
    intro htop
    rcases eq_or_lt_of_le hi1 with rfl | hi2
    · have h13 : ⁅(⊤ : Subgroup G), G₁⁆ ≤ fundamentalSeries G 3 := by
        have htop' : Subgroup.centralizerMod (fundamentalSeries G 1)
            (fundamentalSeries G 3) = ⊤ := htop
        have := Subgroup.le_centralizerMod_iff.mp (top_le_iff.mpr htop')
        rwa [fundamentalSeries_one] at this
      have h23 : fundamentalSeries G 2 ≤ fundamentalSeries G 3 := by
        let N3 := fundamentalSeries G 3
        have hN3_eq : N3 = (⊤ : Subgroup G).lowerCentralSeries 2 :=
          fundamentalSeries_add_two G 1
        have : N3.Normal := hN3_eq ▸ inferInstance
        have hN3_le_G1 : N3 ≤ G₁ := by
          rw [hN3_eq]
          exact ((⊤ : Subgroup G).lowerCentralSeries_antitone (by omega : 1 ≤ 2)).trans
            ((Subgroup.top_lowerCentralSeries_one (G := G)) ▸
              Group.commutator_le_firstTwoStepCentralizer G)
        let ψ : (G ⧸ N3) →* (G ⧸ G₁) := QuotientGroup.lift N3 (QuotientGroup.mk' G₁)
          fun x hx ↦ (QuotientGroup.eq_one_iff x).mpr (hN3_le_G1 hx)
        have hcyc : IsCyclic (G ⧸ G₁) := isCyclic_of_prime_card
          (by rw [← Subgroup.index_eq_card, hmax.index_firstTwoStepCentralizer hcard hn])
        have hker : ψ.ker ≤ Subgroup.center (G ⧸ N3) := fun q hq ↦ by
          induction q using QuotientGroup.induction_on with
          | _ g =>
            have hgG1 : g ∈ G₁ := (QuotientGroup.eq_one_iff g).mp hq
            refine Subgroup.mem_center_iff.mpr fun t ↦ by
              induction t using QuotientGroup.induction_on with
              | _ a =>
                change QuotientGroup.mk (a * g) = QuotientGroup.mk (g * a)
                rw [eq_comm, QuotientGroup.eq_iff_div_mem]
                have hc : ⁅a, g⁆ ∈ N3 :=
                  h13 (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) hgG1)
                have hdiv : g * a / (a * g) = ⁅a, g⁆⁻¹ := by
                  simp only [commutatorElement_def, div_eq_mul_inv]; group
                rw [hdiv]
                exact inv_mem hc
        have hQ_ab : IsMulCommutative (G ⧸ N3) :=
          MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center ψ hker
        rw [fundamentalSeries_add_two, Subgroup.top_lowerCentralSeries_one]
        exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hQ_ab
      have hcard_le := Subgroup.card_le_of_le h23
      rw [fundamentalSeries_add_two, fundamentalSeries_add_two,
        hmax.natCard_lowerCentralSeries hcard (by decide) (by omega),
        hmax.natCard_lowerCentralSeries hcard (by decide) (by omega)] at hcard_le
      exact (Nat.pow_lt_pow_right hp_prime.one_lt (by omega : n - 3 < n - 2)).not_ge hcard_le
    · have heq_two : Subgroup.centralizerMod (fundamentalSeries G i)
          (fundamentalSeries G (i + 2)) = Group.twoStepCentralizer G (i - 1) := by
        ext g
        rw [Subgroup.mem_centralizerMod_iff, ← Group.lcsTwoStepCentralizer_eq_twoStepCentralizer,
          Group.mem_lcsTwoStepCentralizer_iff, fundamentalSeries_of_two_le G hi2,
          fundamentalSeries_add_two, show i - 1 + 2 = i + 1 by omega]
      rw [heq_two] at htop
      exact hmax.twoStepCentralizer_ne_top hcard hn (by omega) (by omega) htop
  exact ((hG1_coatom.le_iff_eq hne_top).mp hle).symm

private lemma mem_of_pow_prime_mem_of_zpow_mem_cgz {p : ℕ} (hp : p.Prime) {G : Type*}
    [Group G] {N : Subgroup G} {y : G} {C : ℤ} (hndvd : ¬ (p : ℤ) ∣ C)
    (hp_mem : y ^ p ∈ N) (hC_mem : y ^ C ∈ N) : y ∈ N := by
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hndvd
  have hy : y = (y ^ p) ^ a * (y ^ C) ^ b := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm (p : ℤ), mul_comm C, hab,
      zpow_one]
  exact hy ▸ mul_mem (zpow_mem hp_mem a) (zpow_mem hC_mem b)

/-- **Corollary 5.1 (bound $n \le p$)**: every $CGZ$-group $G$ of order $p^n$ and exponent $p$
($p \ge 3$) satisfies $n \le p$. -/
theorem natCard_exp_le_prime_of_isCGZGroup_of_exponent {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {G : Type u} [Group G] (hCGZ : IsCGZGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n)
    (hexp : Monoid.exponent G = p) : n ≤ p := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  have : Finite G := hCGZ.1
  by_contra hlt
  have hnp1 : p + 1 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  obtain ⟨hmax, hG1_ab⟩ := isMaximalClassPGroup_and_abelian_firstTwoStepCentralizer_of_isCGZGroup
    hp hCGZ hcard hn4 hexp
  have hpow : ∀ x : G, x ^ p = 1 := fun x ↦ hexp ▸ Monoid.pow_exponent_eq_one x
  rcases eq_or_lt_of_le hnp1 with hnp | hnp_gt
  · have hnp' : n = p + 1 := hnp.symm
    obtain ⟨C, hC_ndvd, hC⟩ := Group.exists_hallPetrescu_leading_term.{u} p
    obtain ⟨s, s₁, _, hs1, _, _, _, htu, _⟩ := hmax.exists_blackburn_generators hp_odd hcard hn4
    let W : ℕ → Subgroup G := fun m ↦ if m = 0 then ⊤ else Group.maximalClassSeries G m
    have hWeq : ∀ {m : ℕ}, 1 ≤ m → W m = Group.maximalClassSeries G m := fun {m} hm ↦
      ite_eq_right_iff.mpr fun h0 ↦ by omega
    have hrel := hC s s₁ W
      (fun m hm _ ↦ by rw [hWeq hm]; exact Group.maximalClassSeries_normal G m)
      (fun m hm _ ↦ by
        rw [hWeq hm, hWeq (by omega)]
        exact Group.maximalClassSeries_antitone G (Nat.le_succ m))
      (by rw [hWeq le_rfl, Group.maximalClassSeries_one]; exact hs1)
      (by rw [hWeq (by omega), hmax.maximalClassSeries_eq_bot_of_ge hcard (by omega)])
      (fun m hm _ ↦ by
        rw [hWeq hm, hWeq (by omega)]
        exact (hmax.commutator_maximalClassSeries_top hm).le)
      (fun a b ha hb _ ↦ by
        rw [hWeq ha, hWeq hb, hWeq (by omega)]
        refine ((Subgroup.commutator_mono (Group.maximalClassSeries_antitone G ha)
          (Group.maximalClassSeries_antitone G hb)).trans_eq ?_).trans bot_le
        rw [Group.maximalClassSeries_one]
        exact commutator_self_eq_bot_iff.mpr hG1_ab)
      (fun y _ ↦ hpow y)
    rw [hpow s, hpow s₁, hpow (s * s₁), mul_one, one_mul] at hrel
    let u := Group.blackburnSeq s s₁ (p - 1)
    have hu_not1 : u ≠ 1 := fun h1 ↦ by
      have h := (htu (p - 1) (by omega) (by omega)).2
      rw [show p - 1 + 1 = n - 1 by omega] at h
      have hbot : (⊤ : Subgroup G).lowerCentralSeries (n - 1) = ⊥ := by
        have : Group.IsNilpotent G := hmax.isNilpotent
        rw [← hmax.nilpotencyClass_eq_of_natCard_eq_pow hcard,
          Subgroup.lowerCentralSeries_nilpotencyClass]
      have hu_bot : u ∈ (⊤ : Subgroup G).lowerCentralSeries (n - 1) := by
        rw [hbot, Subgroup.mem_bot]
        exact h1
      exact h hu_bot
    have hu_one : u = 1 := Subgroup.mem_bot.mp <|
      mem_of_pow_prime_mem_of_zpow_mem_cgz hp_prime hC_ndvd (N := ⊥)
        (Subgroup.mem_bot.mpr (hpow u)) (Subgroup.mem_bot.mpr hrel.symm)
    exact hu_not1 hu_one
  · have hdvd := hmax.prime_sq_dvd_exponent_firstTwoStepCentralizer (by omega) hcard hnp_gt
    have hexp_dvd : Monoid.exponent ↥(Group.firstTwoStepCentralizer G) ∣ p :=
      Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ Subtype.ext (hpow x.1)
    have hsq_dvd : p ^ 2 ∣ p := hdvd.trans hexp_dvd
    have hp_gt : 1 < p := hp_prime.one_lt
    have : p ^ 2 ≤ p := Nat.le_of_dvd hp_prime.pos hsq_dvd
    nlinarith

/-- **Corollary 5.1 (unique characteristic elementary abelian subgroup of index $p$)**: for
$p \ge 3$ and $4 \le n$, every $CGZ$-group $G$ of order $p^n$ and exponent $p$ satisfies $n \le p$
and admits a unique characteristic elementary abelian subgroup of index $p$ (namely
`Group.firstTwoStepCentralizer G`, which is even unique among all abelian subgroups of index $p$).
-/
theorem existsUnique_characteristic_elementaryAbelian_index_prime_of_isCGZGroup
    {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {G : Type u} [Group G] (hCGZ : IsCGZGroup p G)
    {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) (hexp : Monoid.exponent G = p) :
    n ≤ p ∧
      ∃! A : Subgroup G, A.Characteristic ∧ IsMulCommutative ↥A ∧ (∀ x ∈ A, x ^ p = 1) ∧
        A.index = p := by
  have hp_prime : p.Prime := Fact.out
  have : Finite G := hCGZ.1
  have hn_le : n ≤ p := natCard_exp_le_prime_of_isCGZGroup_of_exponent hp hCGZ hcard hexp
  obtain ⟨hmax, hG1_ab⟩ := isMaximalClassPGroup_and_abelian_firstTwoStepCentralizer_of_isCGZGroup
    hp hCGZ hcard hn hexp
  refine ⟨hn_le, Group.firstTwoStepCentralizer G,
    ⟨firstTwoStepCentralizer_characteristic_of_maximalClass hmax, hG1_ab,
      fun x _ ↦ hexp ▸ Monoid.pow_exponent_eq_one x,
      hmax.index_firstTwoStepCentralizer hcard hn⟩, fun A ⟨_, hA_ab, _, hA_idx⟩ ↦ ?_⟩
  have hA_coatom : IsCoatom A := Subgroup.isCoatom_of_index_prime (hA_idx ▸ hp_prime)
  have hcomm_le_A : commutator G ≤ A := hmax.frattini_eq_commutator ▸ frattini_le_coatom hA_coatom
  have hA_le_G1 : A ≤ Group.firstTwoStepCentralizer G := by
    rw [Group.le_firstTwoStepCentralizer_iff, Subgroup.top_lowerCentralSeries_one]
    exact ((Subgroup.commutator_mono le_rfl hcomm_le_A).trans_eq
      (eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun a ha b hb ↦ Subgroup.mem_bot.mpr
        (commutatorElement_eq_one_iff_mul_comm.mpr
          (congrArg Subtype.val (@mul_comm' _ _ hA_ab ⟨a, ha⟩ ⟨b, hb⟩)))))).trans bot_le
  refine Subgroup.eq_of_le_of_card_ge hA_le_G1 ?_
  have hmulA := A.card_mul_index
  have hmulG1 := (Group.firstTwoStepCentralizer G).card_mul_index
  rw [hA_idx, hcard] at hmulA
  rw [hmax.index_firstTwoStepCentralizer hcard hn, hcard] at hmulG1
  exact (Nat.eq_of_mul_eq_mul_right hp_prime.pos (hmulG1.trans hmulA.symm)).le

private def h3Swap : MulAut (TauCeti.HeisenbergGroup (ZMod 3)) where
  toFun a := ⟨a.y, a.x, a.x * a.y - a.z⟩
  invFun a := ⟨a.y, a.x, a.x * a.y - a.z⟩
  left_inv a := by ext <;> simp [mul_comm]
  right_inv a := by ext <;> simp [mul_comm]
  map_mul' a b := by
    ext
    · simp [TauCeti.HeisenbergGroup.mul_y]
    · simp [TauCeti.HeisenbergGroup.mul_x]
    · simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
        TauCeti.HeisenbergGroup.mul_z]
      ring

private def h3Trans : MulAut (TauCeti.HeisenbergGroup (ZMod 3)) where
  toFun a := ⟨a.x, a.y + a.x, a.z + 2 * a.x * (a.x - 1)⟩
  invFun a := ⟨a.x, a.y - a.x, a.z - 2 * a.x * (a.x - 1)⟩
  left_inv a := by ext <;> simp
  right_inv a := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp; ring
    · simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_z]
      have h4 : (4 : ZMod 3) = 1 := by decide
      calc a.z + b.z + a.x * b.y + 2 * (a.x + b.x) * (a.x + b.x - 1)
          = a.z + 2 * a.x * (a.x - 1) + (b.z + 2 * b.x * (b.x - 1)) +
              a.x * (b.y + b.x) + (4 - 1) * (a.x * b.x) := by ring
        _ = a.z + 2 * a.x * (a.x - 1) + (b.z + 2 * b.x * (b.x - 1)) +
              a.x * (b.y + b.x) := by rw [h4]; ring

private lemma zmod3_sq_eq_one {u : ZMod 3} (hu : u ≠ 0) : u * u = 1 := by revert u hu; decide

/-- Boundary counterexample at $n = 3, p = 3$ for **Corollary 5.1**:
`TauCeti.HeisenbergGroup (ZMod 3)` is a $CGZ$-group of order $3^3$ and exponent $3$, yet it
possesses NO characteristic subgroup of index $3$ (showing $4 \le n \le p$ is required for existence
and uniqueness). -/
theorem cgz_heisenberg_zmod_three_counterexample :
    IsCGZGroup 3 (TauCeti.HeisenbergGroup (ZMod 3)) ∧
      Nat.card (TauCeti.HeisenbergGroup (ZMod 3)) = 3 ^ 3 ∧
      Monoid.exponent (TauCeti.HeisenbergGroup (ZMod 3)) = 3 ∧
      ¬ ∃ K : Subgroup (TauCeti.HeisenbergGroup (ZMod 3)),
        K.Characteristic ∧ K.index = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard : Nat.card (TauCeti.HeisenbergGroup (ZMod 3)) = 3 ^ 3 := by
    rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]
  have hpow : ∀ g : TauCeti.HeisenbergGroup (ZMod 3), g ^ 3 = 1 := fun g ↦ by
    rw [TauCeti.HeisenbergGroup.pow_eq]
    have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
    ext <;> simp [nsmul_eq_mul, h3]
  have hnonab : ¬ IsMulCommutative (TauCeti.HeisenbergGroup (ZMod 3)) := fun h ↦ by
    have hz := congrArg TauCeti.HeisenbergGroup.z
      (@mul_comm' _ _ h (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod 3)) ⟨0, 1, 0⟩)
    simp at hz
  have hexp : Monoid.exponent (TauCeti.HeisenbergGroup (ZMod 3)) = 3 := by
    have hs1 : (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod 3)) ≠ 1 := fun h ↦
      one_ne_zero (congrArg TauCeti.HeisenbergGroup.x h)
    have hord : orderOf (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod 3)) = 3 :=
      orderOf_eq_prime (hpow _) hs1
    have hdvd := Monoid.order_dvd_exponent (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod 3))
    rw [hord] at hdvd
    exact Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one hpow) hdvd
  have hcgz : IsCGZGroup 3 (TauCeti.HeisenbergGroup (ZMod 3)) := by
    refine ⟨inferInstance, IsPGroup.of_card hcard, hnonab, fun K hK_nonab ↦ ?_⟩
    have hK_top : K = ⊤ := by
      by_contra hne
      have hcard_lt : Nat.card ↥K < 3 ^ 3 := by
        rw [← hcard]
        exact lt_of_le_of_ne ((Subgroup.card_le_of_le le_top).trans_eq Subgroup.card_top)
          fun heq ↦ hne (Subgroup.eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, heq]))
      have hK_p : IsPGroup 3 ↥K := (IsPGroup.of_card hcard).to_subgroup K
      obtain ⟨r, hr⟩ := hK_p.exists_card_eq
      have hr_le : r ≤ 2 := by
        have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (hr ▸ hcard_lt); omega
      apply hK_nonab
      interval_cases r
      · have : Subsingleton ↥K := Finite.card_le_one_iff_subsingleton.mp (by simpa using hr.le)
        infer_instance
      · have : IsCyclic ↥K := isCyclic_of_prime_card (p := 3) (by simpa using hr)
        infer_instance
      · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hr
    subst hK_top
    ext x
    simp [Subgroup.mem_center_iff, Subgroup.mem_centralizer_iff]
  have hno_char : ¬ ∃ K : Subgroup (TauCeti.HeisenbergGroup (ZMod 3)),
      K.Characteristic ∧ K.index = 3 := by
    rintro ⟨K, hK_char, hK_idx⟩
    have hK_card : Nat.card ↥K = 9 := by
      have hmul := Subgroup.card_mul_index K; rw [hK_idx, hcard] at hmul; omega
    have hZ_card : Nat.card ↥(TauCeti.HeisenbergGroup.zAxis (R := ZMod 3)) = 3 := by
      rw [← TauCeti.HeisenbergGroup.commutator_eq_zAxis]
      exact (isMaximalClassPGroup_heisenbergGroup_zmod (p := 3)).natCard_commutator hcard
    have hK_not_le_z : ¬ K ≤ TauCeti.HeisenbergGroup.zAxis := fun hle ↦ by
      have := Subgroup.card_le_of_le hle; rw [hK_card, hZ_card] at this; omega
    obtain ⟨g, hgK, hgz⟩ : ∃ g ∈ K, g ∉ TauCeti.HeisenbergGroup.zAxis := by
      by_contra hall; push Not at hall; exact hK_not_le_z hall
    rw [TauCeti.HeisenbergGroup.mem_zAxis_iff, not_and_or] at hgz
    have hfix : ∀ (φ : MulAut (TauCeti.HeisenbergGroup (ZMod 3)))
        (x : TauCeti.HeisenbergGroup (ZMod 3)), x ∈ K → φ x ∈ K := fun φ x hx ↦
      (SetLike.ext_iff.mp (hK_char.fixed φ.symm) (φ x)).mp (by simpa using hx)
    obtain ⟨a, haK, hax⟩ : ∃ a ∈ K, a.x ≠ 0 := by
      rcases hgz with hgx | hgy
      · exact ⟨g, hgK, hgx⟩
      · exact ⟨h3Swap g, hfix h3Swap g hgK, hgy⟩
    have hbK : a⁻¹ * h3Trans a ∈ K := K.mul_mem (K.inv_mem haK) (hfix h3Trans a haK)
    have hbx : (a⁻¹ * h3Trans a).x = 0 := by simp [h3Trans]
    have hby : (a⁻¹ * h3Trans a).y = a.x := by simp [h3Trans]
    have hsbK : h3Swap (a⁻¹ * h3Trans a) ∈ K := hfix h3Swap _ hbK
    have hz_in : ∀ c : ZMod 3, (⟨0, 0, c⟩ : TauCeti.HeisenbergGroup (ZMod 3)) ∈ K := fun c ↦ by
      have h1 : ⁅h3Swap (a⁻¹ * h3Trans a), a⁻¹ * h3Trans a⁆ ∈ K :=
        K.mul_mem (K.mul_mem (K.mul_mem hsbK hbK) (K.inv_mem hsbK)) (K.inv_mem hbK)
      rw [TauCeti.HeisenbergGroup.commutatorElement_eq] at h1
      simp only [h3Swap, hbx, hby, MulEquiv.coe_mk, Equiv.coe_fn_mk, zero_mul, sub_zero,
        zmod3_sq_eq_one hax] at h1
      have hpow' := K.pow_mem h1 c.val
      rw [TauCeti.HeisenbergGroup.pow_eq] at hpow'; simpa using hpow'
    have hy_in : ∀ y : ZMod 3, (⟨0, y, 0⟩ : TauCeti.HeisenbergGroup (ZMod 3)) ∈ K := fun y ↦ by
      have hmul := K.mul_mem (K.pow_mem hbK (y * a.x).val)
        (hz_in (-(((a⁻¹ * h3Trans a) ^ ((y * a.x).val)).z)))
      convert hmul using 1
      rw [TauCeti.HeisenbergGroup.pow_eq]
      ext <;> simp [hbx, hby, mul_assoc, zmod3_sq_eq_one hax]
    have hx_in : ∀ x : ZMod 3, (⟨x, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod 3)) ∈ K := fun x ↦ by
      simpa [h3Swap] using hfix h3Swap _ (hy_in x)
    have hK_top : K = ⊤ := eq_top_iff.mpr fun u _ ↦ by
      rw [show u = (⟨u.x, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod 3)) *
        ⟨0, u.y, 0⟩ * ⟨0, 0, u.z - u.x * u.y⟩ by ext <;> simp]
      exact K.mul_mem (K.mul_mem (hx_in u.x) (hy_in u.y)) (hz_in _)
    rw [hK_top, Subgroup.index_top] at hK_idx; omega
  exact ⟨hcgz, hcard, hexp, hno_char⟩

/-- Joint intended-domain non-vacuity witness for Section 5: `Group.UnipotentShiftFiveThree` is a
$CGZ$-group of order $5^4$ ($4 \le 4 \le 5$) and exponent $5$, satisfying **Proposition 5.1**,
**Proposition 5.2**, **Proposition 5.4**, **Remark 5.1**, and **Corollary 5.1**. -/
theorem isCGZGroup_unipotentShiftFiveThree :
    let U := Group.UnipotentShiftFiveThree
    IsCGZGroup 5 U ∧ Nat.card U = 5 ^ 4 ∧ Monoid.exponent U = 5 ∧
      IsMaximalClassPGroup 5 U ∧
      ∃! A : Subgroup U, A.Characteristic ∧ IsMulCommutative ↥A ∧ (∀ x ∈ A, x ^ 5 = 1) ∧
        A.index = 5 := by
  intro U
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨hcard, hexp, _, _, hindec, hmax⟩ := unipotentShiftFiveThree_exercises_witness
  have hcgz : IsCGZGroup 5 U :=
    isCGZGroup_of_natCard_eq_prime_pow_four_of_exponent_of_indecomposable hcard hexp hindec
  obtain ⟨-, huniq⟩ := existsUnique_characteristic_elementaryAbelian_index_prime_of_isCGZGroup
    (p := 5) (by decide) hcgz hcard (by decide) hexp
  exact ⟨hcgz, hcard, hexp, hmax, huniq⟩

end RemarkAndCorollaryFiveOne

end Papers.arxiv_2006_15737
