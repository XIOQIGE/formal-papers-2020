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

import Papers.arxiv_2006_15737.FundamentalSubgroup
import Papers.arxiv_2006_15737.MaximalClassSubgroups
import PaperLib.GroupTheory.PGroup.BlackburnPowerCommutator
import PaperLib.GroupTheory.PGroup.MaximalClassDegree
import PaperLib.GroupTheory.PGroup.MaximalClassPower
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases

/-!
# Commutator Subgroup Abelianness for Maximal-Class $3$-Groups

This helper module proves that in every maximal-class $3$-group $G$ (used in Section 5,
**Proposition 5.4** of Noureddine Snanou, *On p-groups of maximal class*, `arXiv:2006.15737v2`),
the commutator subgroup $[G, G]$ is abelian
(`isMulCommutative_commutator_of_isMaximalClassPGroup_three`),
by strong induction on $\log_3 |G|$ using metabelianity at order $\le 3^5$, Hall–Petrescu at
order $3^6$, and the $p = 3$ quotient degree of commutativity bound for order $\ge 3^7$.
-/

public section

namespace Papers.arxiv_2006_15737

universe u

open Subgroup
open scoped commutatorElement

section PrimeThreeCommutator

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

private lemma pow_prime_mul_blackburnSeq_inv_mem_local {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    {G : Type u} [Group G] (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : p + 1 < n) {C : ℤ}
    (hC : ∀ {H : Type u} [Group H] (s x : H) (W : ℕ → Subgroup H),
      (∀ m, 1 ≤ m → m ≤ p + 1 → (W m).Normal) →
      (∀ m, 1 ≤ m → m ≤ p → W (m + 1) ≤ W m) →
      x ∈ W 1 → W (p + 1) = ⊥ →
      (∀ m, 1 ≤ m → m ≤ p → ⁅W m, (⊤ : Subgroup H)⁆ ≤ W (m + 1)) →
      (∀ a b, 1 ≤ a → 1 ≤ b → a + b + 1 ≤ p + 1 → ⁅W a, W b⁆ ≤ W (a + b + 1)) →
      (∀ y ∈ W 2, y ^ p = 1) →
      s ^ p * x ^ p = (s * x) ^ p * Group.blackburnSeq s x (p - 1) ^ C)
    {i : ℕ} (hi1 : 1 ≤ i)
    (hcomm_ab : ∀ a b, 1 ≤ a → 1 ≤ b → a + b + 1 ≤ p + 1 →
      ⁅Group.maximalClassSeries G (i + a - 1), Group.maximalClassSeries G (i + b - 1)⁆ ≤
        Group.maximalClassSeries G (i + a + b))
    {s x : G} (hx : x ∈ Group.maximalClassSeries G i)
    (hsp_eq : s ^ p * ((s * x) ^ p)⁻¹ ∈ Group.maximalClassSeries G (i + p)) :
    x ^ p * (Group.blackburnSeq s x (p - 1) ^ C)⁻¹ ∈ Group.maximalClassSeries G (i + p) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  let N := Group.maximalClassSeries G (i + p); let π := QuotientGroup.mk' N
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective N
  let W : ℕ → Subgroup (G ⧸ N) := fun m ↦
    if m = 0 then ⊤ else (Group.maximalClassSeries G (i + m - 1)).map π
  have hWeq : ∀ {m : ℕ}, 1 ≤ m → W m = (Group.maximalClassSeries G (i + m - 1)).map π :=
    fun {m} hm ↦ ite_eq_right_iff.mpr fun h0 ↦ by omega
  have hrel := hC (π s) (π x) W
    (fun m hm _ ↦ by rw [hWeq hm]; exact (Group.maximalClassSeries_normal G _).map π hπ_surj)
    (fun m hm _ ↦ by
      rw [hWeq hm, hWeq (by omega)]
      exact Subgroup.map_mono (Group.maximalClassSeries_antitone G (by omega)))
    (by rw [hWeq le_rfl, show i + 1 - 1 = i by omega]; exact Subgroup.mem_map_of_mem π hx)
    (by rw [hWeq (by omega), show i + (p + 1) - 1 = i + p by omega, eq_bot_iff]
        rintro _ ⟨g, hg, rfl⟩; exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr hg))
    (fun m hm _ ↦ by
      rw [hWeq hm, hWeq (by omega), show (⊤ : Subgroup (G ⧸ N)) = (⊤ : Subgroup G).map π by
        rw [Subgroup.map_top, MonoidHom.range_eq_top.mpr hπ_surj], ← Subgroup.map_commutator,
        hG.commutator_maximalClassSeries_top (by omega),
        show i + m - 1 + 1 = i + (m + 1) - 1 by omega])
    (fun a b ha hb hab ↦ by
      rw [hWeq ha, hWeq hb, hWeq (by omega), ← Subgroup.map_commutator,
        show i + (a + b + 1) - 1 = i + a + b by omega]
      exact Subgroup.map_mono (hcomm_ab a b ha hb hab))
    (fun y hy ↦ by
      rw [hWeq (by decide), show i + 2 - 1 = i + 1 by omega] at hy
      obtain ⟨z, hz, rfl⟩ := hy; rw [← map_pow]
      have hzp := hG.pow_prime_mem_maximalClassSeries hp_odd hcard (by omega) (by omega) hz
      rw [show i + 1 + p - 1 = i + p by omega] at hzp; exact (QuotientGroup.eq_one_iff _).mpr hzp)
  have hsp : π (s ^ p) = π ((s * x) ^ p) := eq_of_mul_inv_eq_one <| by
    rw [← map_inv, ← map_mul]; exact (QuotientGroup.eq_one_iff _).mpr hsp_eq
  rw [← map_pow π s, ← map_mul π s x, ← map_pow π (s * x), ← hsp] at hrel
  have hq := mul_left_cancel hrel
  rw [← map_pow, ← MonoidHom.map_blackburnSeq, ← map_zpow] at hq
  refine (QuotientGroup.eq_one_iff _).mp ?_
  change π (x ^ p * (Group.blackburnSeq s x (p - 1) ^ C)⁻¹) = 1
  rw [map_mul, map_inv, hq, mul_inv_cancel]

private lemma commutator_abelian_and_deg_of_three_ge_seven {n : ℕ} (hn7 : 6 < n)
    {G : Type u} [Group G] (hG : IsMaximalClassPGroup 3 G) (hcard : Nat.card G = 3 ^ n)
    (hQ_deg : n - 1 - 4 ≤ IsMaximalClassPGroup.degreeOfCommutativity (G ⧸ Subgroup.center G)
      (n - 1))
    (hG3_ab : IsMulCommutative ↥(Group.maximalClassSeries G 3))
    (hG3_comm : ⁅Group.maximalClassSeries G 3, Group.maximalClassSeries G 3⁆ = ⊥) :
    ⁅Group.maximalClassSeries G 2, Group.maximalClassSeries G 2⁆ = ⊥ ∧
      ⁅Group.maximalClassSeries G 1, Group.maximalClassSeries G 3⁆ = ⊥ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Finite G := hG.finite
  have hp_odd : Odd 3 := by decide
  have : Group.IsNilpotent G := hG.isNilpotent
  let Z := Subgroup.center G
  have hQ_max : IsMaximalClassPGroup 3 (G ⧸ Z) := hG.quotient_center hcard (by omega)
  have hQ_card : Nat.card (G ⧸ Z) = 3 ^ (n - 1) := hG.natCard_quotient_center hcard
  let π := QuotientGroup.mk' Z
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective Z
  have hG_map : ∀ i : ℕ, (Group.maximalClassSeries G i).map π =
      Group.maximalClassSeries (G ⧸ Z) i := fun i ↦ by
    cases i with
    | zero => simp [π, Subgroup.map_top, MonoidHom.range_eq_top.mpr hπ_surj]
    | succ i =>
      cases i with
      | zero =>
        rw [Group.maximalClassSeries_one, Group.maximalClassSeries_one]
        have hq4 : 3 ^ 4 ≤ Nat.card (G ⧸ Z) := by
          rw [hQ_card]; exact Nat.pow_le_pow_right (by decide) (by omega)
        exact (firstTwoStepCentralizer_quotient_of_card_ge_pow_four hG hq4).1
      | succ k =>
        rw [Group.maximalClassSeries_add_two, Group.maximalClassSeries_add_two,
          Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective π hπ_surj]
  have hQ_comm : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      ⁅Group.maximalClassSeries G i, Group.maximalClassSeries G j⁆ ≤
        Group.maximalClassSeries G (min (i + j + (n - 5)) (n - 1)) := fun i j hi hj ↦ by
    have hQle := hQ_max.commutator_maximalClassSeries_le_of_le_degreeOfCommutativity
      hQ_card (by omega) hQ_deg hi hj
    rw [show i + j + (n - 1 - 4) = i + j + (n - 5) by omega] at hQle
    have hle_map : (⁅Group.maximalClassSeries G i, Group.maximalClassSeries G j⁆).map π ≤
        (Group.maximalClassSeries G (min (i + j + (n - 5)) (n - 1))).map π := by
      rw [Subgroup.map_commutator, hG_map i, hG_map j, hG_map]
      rcases le_or_gt (n - 1) (i + j + (n - 5)) with hmin | hmin
      · rw [min_eq_right hmin, hQ_max.maximalClassSeries_eq_bot_of_ge hQ_card le_rfl]
        exact hQle.trans (by rw [hQ_max.maximalClassSeries_eq_bot_of_ge hQ_card hmin])
      · rw [min_eq_left hmin.le]; exact hQle
    intro x hx
    have hx_mem : π x ∈ (Group.maximalClassSeries G (min _ (n - 1))).map π :=
      hle_map (Subgroup.mem_map_of_mem π hx)
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx_mem
    have hdiv : y⁻¹ * x ∈ Z := (QuotientGroup.eq_one_iff _).mp (by
      change π (y⁻¹ * x) = 1; rw [map_mul, map_inv, hyx, inv_mul_cancel])
    have hZ_le : Z ≤ Group.maximalClassSeries G (min (i + j + (n - 5)) (n - 1)) := by
      change Subgroup.center G ≤ Group.maximalClassSeries G (min (i + j + (n - 5)) (n - 1))
      rw [← hG.maximalClassSeries_pred_eq_center hcard]
      exact Group.maximalClassSeries_antitone G (Nat.min_le_right _ _)
    simpa using mul_mem hy (hZ_le hdiv)
  have h12_le : ⁅Group.maximalClassSeries G 1, Group.maximalClassSeries G 2⁆ ≤
      Group.maximalClassSeries G (n - 2) := by
    simpa [show min (1 + 2 + (n - 5)) (n - 1) = n - 2 by omega] using
      hQ_comm 1 2 le_rfl (by decide)
  have h13_le_Z : ⁅Group.maximalClassSeries G 1, Group.maximalClassSeries G 3⁆ ≤ Z := by
    simpa [show min (1 + 3 + (n - 5)) (n - 1) = n - 1 by omega,
      hG.maximalClassSeries_pred_eq_center hcard] using hQ_comm 1 3 le_rfl (by decide)
  have h23_le_Z : ⁅Group.maximalClassSeries G 2, Group.maximalClassSeries G 3⁆ ≤ Z := by
    simpa [show min (2 + 3 + (n - 5)) (n - 1) = n - 1 by omega,
      hG.maximalClassSeries_pred_eq_center hcard] using hQ_comm 2 3 (by decide) (by decide)
  have h24_bot : ⁅Group.maximalClassSeries G 2, Group.maximalClassSeries G 4⁆ = ⊥ := by
    rw [← hG.commutator_maximalClassSeries_top (by decide : 1 ≤ 3),
      Subgroup.commutator_comm (Group.maximalClassSeries G 2)]
    refine le_bot_iff.mp (Subgroup.commutator_commutator_le_of_rotate ?_ ?_)
    · rw [Subgroup.commutator_comm (⊤ : Subgroup G),
        hG.commutator_maximalClassSeries_top (by decide : 1 ≤ 2), Subgroup.commutator_comm]
      exact hG3_comm.le
    · refine Subgroup.commutator_le.mpr fun y hy g _ ↦ Subgroup.mem_bot.mpr
        (commutatorElement_eq_one_iff_mul_comm.mpr
          (Subgroup.mem_center_iff.mp (h23_le_Z hy) g).symm)
  obtain ⟨s, s₁, _, hs₁, hs₁_not, hs1, hs2, _, _⟩ :=
    hG.exists_blackburn_generators hp_odd hcard (by omega)
  have hs₁' : s₁ ∈ Group.maximalClassSeries G 1 := by
    simpa [Group.maximalClassSeries_one] using hs₁
  let φ : G → G := fun g ↦ s * g * s⁻¹
  let ψ : G → G := fun g ↦ s₁⁻¹ * g * s₁
  let v₁ : G := s₁⁻¹ * φ s₁
  let v₂ : G := v₁⁻¹ * φ v₁
  let v₃ : G := v₂⁻¹ * φ v₂
  have hv1_eq : v₁ = ⁅s₁⁻¹, s⁆ := by simp [v₁, φ, commutatorElement_def, mul_assoc]
  have hv2_eq : v₂ = ⁅v₁⁻¹, s⁆ := by simp [v₂, φ, commutatorElement_def, mul_assoc]
  have hv3_eq : v₃ = ⁅v₂⁻¹, s⁆ := by simp [v₃, φ, commutatorElement_def, mul_assoc]
  have hv1_mem : v₁ ∈ Group.maximalClassSeries G 2 := by
    rw [hv1_eq, ← hG.commutator_maximalClassSeries_top (by decide : 1 ≤ 1)]
    exact Subgroup.commutator_mem_commutator (inv_mem hs₁') (Subgroup.mem_top s)
  have hv1_not : v₁ ∉ Group.maximalClassSeries G 3 := by
    rw [hv1_eq]
    exact hG.commutator_notMem_maximalClassSeries_of_mem_notMem hp_odd hcard (by omega)
      hs1 hs2 le_rfl (by omega) (inv_mem hs₁')
      (fun h ↦ hs₁_not (by rw [Group.maximalClassSeries_two] at h; exact inv_mem_iff.mp h))
  have hv2_mem : v₂ ∈ Group.maximalClassSeries G 3 := by
    rw [hv2_eq, ← hG.commutator_maximalClassSeries_top (by decide : 1 ≤ 2)]
    exact Subgroup.commutator_mem_commutator (inv_mem hv1_mem) (Subgroup.mem_top s)
  have hv2_not : v₂ ∉ Group.maximalClassSeries G 4 := by
    rw [hv2_eq]
    exact hG.commutator_notMem_maximalClassSeries_of_mem_notMem hp_odd hcard (by omega)
      hs1 hs2 (by decide) (by omega) (inv_mem hv1_mem) (fun h ↦ hv1_not (inv_mem_iff.mp h))
  have hv3_mem : v₃ ∈ Group.maximalClassSeries G 4 := by
    rw [hv3_eq, ← hG.commutator_maximalClassSeries_top (by decide : 1 ≤ 3)]
    exact Subgroup.commutator_mem_commutator (inv_mem hv2_mem) (Subgroup.mem_top s)
  let z : G := ⁅v₂, v₁⁆
  have hz_mem : z ∈ Z := inv_mem_iff.mp <| by
    rw [commutatorElement_inv]
    exact h23_le_Z (Subgroup.commutator_mem_commutator hv1_mem hv2_mem)
  have hz_comm : ∀ g : G, z * g = g * z := fun g ↦ (Subgroup.mem_center_iff.mp hz_mem g).symm
  have hzinv_comm : ∀ g : G, z⁻¹ * g = g * z⁻¹ := fun g ↦
    (Subgroup.mem_center_iff.mp (inv_mem hz_mem) g).symm
  have hv21 : v₂ * v₁ = v₁ * v₂ * z := by
    have h1 : v₂ * v₁ = z * (v₁ * v₂) := by simp [z, commutatorElement_def, mul_assoc]
    rw [h1, hz_comm]
  have hsp_Z : s ^ 3 ∈ Z :=
    hG.pow_prime_mem_center_of_notMem_twoStepCentralizer hp_odd hcard (by omega) hs1 hs2
  have hφ3 : φ (φ (φ s₁)) = s₁ := by
    have hc := (Subgroup.mem_center_iff.mp hsp_Z s₁).symm
    calc φ (φ (φ s₁)) = s ^ 3 * s₁ * (s ^ 3)⁻¹ := by simp [φ, pow_three, mul_assoc]
      _ = s₁ := by rw [hc]; group
  have hφs1 : φ s₁ = s₁ * v₁ := by dsimp only [v₁]; group
  have hφv1 : φ v₁ = v₁ * v₂ := by dsimp only [v₂]; group
  have hφv2 : φ v₂ = v₂ * v₃ := by dsimp only [v₃]; group
  have hφ_mul : ∀ a b : G, φ (a * b) = φ a * φ b := fun a b ↦ by simp [φ, mul_assoc]
  have hrel : v₁ ^ 3 * v₂ ^ 3 * v₃ = z⁻¹ := by
    have h3 : φ (φ (φ s₁)) = s₁ * (v₁ ^ 3 * v₂ ^ 3 * v₃ * z) := by
      have hstep1 : φ s₁ = s₁ * v₁ := hφs1
      have hstep2 : φ (φ s₁) = s₁ * (v₁ * v₁) * v₂ := by
        rw [hstep1, hφ_mul, hφs1, hφv1]; group
      have hstep3 : φ (φ (φ s₁)) = (s₁ * v₁) * ((v₁ * v₂) * (v₁ * v₂)) * (v₂ * v₃) := by
        rw [hstep2, hφ_mul, hφ_mul, hφ_mul, hφs1, hφv1, hφv2]
      have hv1_3 : v₁ * (v₁ * v₁) = v₁ ^ 3 := (pow_three v₁).symm
      have hv2_3 : v₂ * (v₂ * v₂) = v₂ ^ 3 := (pow_three v₂).symm
      calc φ (φ (φ s₁))
          = (s₁ * v₁) * ((v₁ * v₂) * (v₁ * v₂)) * (v₂ * v₃) := hstep3
        _ = s₁ * v₁ * (v₁ * (v₂ * v₁) * v₂) * v₂ * v₃ := by simp only [mul_assoc]
        _ = s₁ * v₁ * (v₁ * (v₁ * v₂ * z) * v₂) * v₂ * v₃ := by rw [hv21]
        _ = s₁ * (v₁ * (v₁ * v₁)) * (v₂ * (z * v₂) * v₂) * v₃ := by simp only [mul_assoc]
        _ = s₁ * (v₁ * (v₁ * v₁)) * (v₂ * (v₂ * z) * v₂) * v₃ := by rw [hz_comm v₂]
        _ = s₁ * (v₁ * (v₁ * v₁)) * (v₂ * v₂ * (z * v₂)) * v₃ := by simp only [mul_assoc]
        _ = s₁ * (v₁ * (v₁ * v₁)) * (v₂ * v₂ * (v₂ * z)) * v₃ := by rw [hz_comm v₂]
        _ = s₁ * ((v₁ * (v₁ * v₁)) * (v₂ * (v₂ * v₂)) * (z * v₃)) := by simp only [mul_assoc]
        _ = s₁ * (v₁ ^ 3 * v₂ ^ 3 * (z * v₃)) := by rw [hv1_3, hv2_3]
        _ = s₁ * (v₁ ^ 3 * v₂ ^ 3 * v₃ * z) := by rw [hz_comm v₃, mul_assoc (v₁ ^ 3 * v₂ ^ 3)]
    have h1 : s₁ * (v₁ ^ 3 * v₂ ^ 3 * v₃ * z) = s₁ * 1 := by rw [← h3, hφ3, mul_one]
    exact eq_inv_of_mul_eq_one_left (mul_left_cancel h1)
  have h24_comm : ∀ a ∈ Group.maximalClassSeries G 2,
      ∀ b ∈ Group.maximalClassSeries G 4, a * b = b * a := fun a ha b hb ↦
    commutatorElement_eq_one_iff_mul_comm.mp
      (Subgroup.mem_bot.mp (h24_bot ▸ Subgroup.commutator_mem_commutator ha hb))
  let d₁ : G := ⁅s₁⁻¹, v₁⁆
  have hd1_mem : d₁ ∈ Group.maximalClassSeries G (n - 2) :=
    h12_le (Subgroup.commutator_mem_commutator (inv_mem hs₁') hv1_mem)
  have hd1_4 : d₁ ∈ Group.maximalClassSeries G 4 :=
    Group.maximalClassSeries_antitone G (by omega : 4 ≤ n - 2) hd1_mem
  have hd1_comm : d₁ * v₁ = v₁ * d₁ := (h24_comm v₁ hv1_mem d₁ hd1_4).symm
  have hd1_cube : d₁ ^ 3 = 1 :=
    hG.pow_prime_eq_one_of_mem_maximalClassSeries hp_odd hcard (by omega)
      (by omega : 2 ≤ n - 2) (by omega : n - 3 + 1 ≤ n - 2) hd1_mem
  have hψv1_cube : (ψ v₁) ^ 3 = v₁ ^ 3 := by
    have hψv1 : ψ v₁ = d₁ * v₁ := by simp [ψ, d₁, commutatorElement_def, mul_assoc]
    rw [hψv1, (show Commute d₁ v₁ from hd1_comm).mul_pow, hd1_cube, one_mul]
  let d₂ : G := ⁅s₁⁻¹, v₂⁆
  have hd2_Z : d₂ ∈ Z := h13_le_Z (Subgroup.commutator_mem_commutator (inv_mem hs₁') hv2_mem)
  have hd2_comm : ∀ g : G, d₂ * g = g * d₂ := fun g ↦ (Subgroup.mem_center_iff.mp hd2_Z g).symm
  have hd2_cube : d₂ ^ 3 = 1 := by
    have hdvd : orderOf (⟨d₂, hd2_Z⟩ : ↥Z) ∣ 3 := by
      rw [← hG.natCard_center]; exact orderOf_dvd_natCard _
    exact congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.mp hdvd)
  have hψv2 : ψ v₂ = d₂ * v₂ := by simp [ψ, d₂, commutatorElement_def, mul_assoc]
  have hψv2_cube : (ψ v₂) ^ 3 = v₂ ^ 3 := by
    rw [hψv2, (show Commute d₂ v₂ from hd2_comm v₂).mul_pow, hd2_cube, one_mul]
  have hψ_mul : ∀ a b : G, ψ (a * b) = ψ a * ψ b := fun a b ↦ by simp [ψ, mul_assoc]
  have hψv3_way1 : ψ v₃ = v₃ := by
    have hway1 : ψ (v₁ ^ 3 * v₂ ^ 3 * v₃) = v₁ ^ 3 * v₂ ^ 3 * ψ v₃ := by
      rw [hψ_mul, hψ_mul, show ψ (v₁ ^ 3) = (ψ v₁) ^ 3 by simp [ψ, pow_three, mul_assoc],
        show ψ (v₂ ^ 3) = (ψ v₂) ^ 3 by simp [ψ, pow_three, mul_assoc], hψv1_cube, hψv2_cube]
    have hzinv : ψ z⁻¹ = z⁻¹ := by
      calc ψ z⁻¹ = s₁⁻¹ * (z⁻¹ * s₁) := by simp [ψ, mul_assoc]
        _ = s₁⁻¹ * (s₁ * z⁻¹) := by rw [hzinv_comm s₁]
        _ = z⁻¹ := by group
    rw [hrel, hzinv, ← hrel] at hway1
    exact mul_left_cancel hway1.symm
  have hψv3_way2 : ψ v₃ = z⁻¹ * v₃ := by
    have hs1s : s₁⁻¹ * s = v₁ * s * s₁⁻¹ := by dsimp only [v₁, φ]; group
    have hss1 : s⁻¹ * s₁ = s₁ * s⁻¹ * v₁⁻¹ := by
      have hinv := congrArg Inv.inv hs1s
      simpa [mul_inv_rev, mul_assoc] using hinv
    have hψφv2 : ψ (φ v₂) = d₂ * v₂ * z⁻¹ * v₃ := by
      have hv1v2 : v₁ * v₂ * v₁⁻¹ = v₂ * z⁻¹ := by
        calc v₁ * v₂ * v₁⁻¹ = (v₁ * v₂ * z) * z⁻¹ * v₁⁻¹ := by
              rw [mul_assoc (v₁ * v₂) z z⁻¹, mul_inv_cancel, mul_one]
          _ = (v₂ * v₁) * z⁻¹ * v₁⁻¹ := by rw [← hv21]
          _ = v₂ * (z⁻¹ * v₁) * v₁⁻¹ := by rw [mul_assoc v₂ v₁ z⁻¹, ← hzinv_comm v₁, ← mul_assoc]
          _ = v₂ * z⁻¹ := by group
      calc ψ (φ v₂) = (s₁⁻¹ * s) * v₂ * (s⁻¹ * s₁) := by simp [ψ, φ, mul_assoc]
        _ = v₁ * s * (s₁⁻¹ * v₂ * s₁) * s⁻¹ * v₁⁻¹ := by rw [hs1s, hss1]; simp only [mul_assoc]
        _ = v₁ * (s * (ψ v₂) * s⁻¹) * v₁⁻¹ := by simp [ψ, mul_assoc]
        _ = v₁ * (s * (d₂ * v₂) * s⁻¹) * v₁⁻¹ := by rw [hψv2]
        _ = v₁ * (s * (v₂ * d₂) * s⁻¹) * v₁⁻¹ := by rw [hd2_comm v₂]
        _ = v₁ * ((s * v₂ * s⁻¹) * d₂) * v₁⁻¹ := by
            rw [show s * (v₂ * d₂) * s⁻¹ = (s * v₂ * s⁻¹) * (s * d₂ * s⁻¹) by group,
              show s * d₂ * s⁻¹ = d₂ by rw [← hd2_comm s]; group]
        _ = v₁ * (v₂ * v₃ * d₂) * v₁⁻¹ := by rw [show s * v₂ * s⁻¹ = φ v₂ from rfl, hφv2]
        _ = (v₁ * v₂ * v₁⁻¹) * (v₁ * v₃ * v₁⁻¹) * (v₁ * d₂ * v₁⁻¹) := by group
        _ = (v₂ * z⁻¹) * v₃ * d₂ := by
            rw [hv1v2, h24_comm v₁ hv1_mem v₃ hv3_mem, ← hd2_comm v₁]; group
        _ = d₂ * v₂ * z⁻¹ * v₃ := by rw [← hd2_comm (v₂ * z⁻¹ * v₃)]; group
    calc ψ v₃ = ψ (v₂⁻¹ * φ v₂) := by simp [v₃]
      _ = (ψ v₂)⁻¹ * ψ (φ v₂) := by simp [ψ, mul_assoc]
      _ = (v₂⁻¹ * d₂⁻¹) * (d₂ * v₂ * z⁻¹ * v₃) := by rw [hψv2, mul_inv_rev, hψφv2]
      _ = z⁻¹ * v₃ := by group
  have hz_one : z = 1 := inv_eq_one.mp (mul_right_cancel (by
    calc z⁻¹ * v₃ = ψ v₃ := hψv3_way2.symm
      _ = v₃ := hψv3_way1
      _ = 1 * v₃ := (one_mul v₃).symm))
  have hv1v2_comm : v₁ * v₂ = v₂ * v₁ := by rw [hv21, hz_one, mul_one]
  have hG2_sup : Group.maximalClassSeries G 2 =
      Group.maximalClassSeries G 3 ⊔ Subgroup.zpowers v₁ := by
    refine eq_sup_zpowers_of_prime_index_local (by decide : Nat.Prime 3)
      (Group.maximalClassSeries_antitone G (by decide : 2 ≤ 3)) hv1_mem hv1_not ?_
    rw [hG.natCard_maximalClassSeries hcard (by omega) (by omega),
      hG.natCard_maximalClassSeries hcard (by omega) (by omega),
      show n - 2 = (n - 3) + 1 by omega, pow_succ, mul_comm]
  have hG3_sup : Group.maximalClassSeries G 3 =
      Group.maximalClassSeries G 4 ⊔ Subgroup.zpowers v₂ := by
    refine eq_sup_zpowers_of_prime_index_local (by decide : Nat.Prime 3)
      (Group.maximalClassSeries_antitone G (by decide : 3 ≤ 4)) hv2_mem hv2_not ?_
    rw [hG.natCard_maximalClassSeries hcard (by omega) (by omega),
      hG.natCard_maximalClassSeries hcard (by omega) (by omega),
      show n - 3 = (n - 4) + 1 by omega, pow_succ, mul_comm]
  have hv1_cent_G3 : ∀ c ∈ Group.maximalClassSeries G 3, v₁ * c = c * v₁ := by
    intro c hc
    rw [hG3_sup, ← SetLike.mem_coe, Subgroup.normal_mul] at hc
    obtain ⟨d, hd, w, hw, rfl⟩ := Set.mem_mul.mp hc
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    have h1d : v₁ * d = d * v₁ := h24_comm v₁ hv1_mem d hd
    have h1k : v₁ * v₂ ^ k = v₂ ^ k * v₁ := (Commute.zpow_right hv1v2_comm k).eq
    calc v₁ * (d * v₂ ^ k) = (v₁ * d) * v₂ ^ k := (mul_assoc _ _ _).symm
      _ = d * (v₁ * v₂ ^ k) := by rw [h1d, mul_assoc]
      _ = d * v₂ ^ k * v₁ := by rw [h1k, ← mul_assoc]
  have hG2_bot : ⁅Group.maximalClassSeries G 2, Group.maximalClassSeries G 2⁆ = ⊥ := by
    refine le_bot_iff.mp (Subgroup.commutator_le.mpr fun a ha b hb ↦ Subgroup.mem_bot.mpr ?_)
    refine commutatorElement_eq_one_iff_mul_comm.mpr ?_
    rw [hG2_sup, ← SetLike.mem_coe, Subgroup.normal_mul] at ha hb
    obtain ⟨c₁, hc1, w₁, hw1, rfl⟩ := Set.mem_mul.mp ha
    obtain ⟨c₂, hc2, w₂, hw2, rfl⟩ := Set.mem_mul.mp hb
    obtain ⟨k₁, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw1
    obtain ⟨k₂, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw2
    have hc12 : c₁ * c₂ = c₂ * c₁ := congrArg Subtype.val
      (@mul_comm' _ _ hG3_ab ⟨c₁, hc1⟩ ⟨c₂, hc2⟩)
    have h12 : v₁ ^ k₁ * c₂ = c₂ * v₁ ^ k₁ :=
      (Commute.zpow_left (hv1_cent_G3 c₂ hc2) k₁).eq
    have h21 : c₁ * v₁ ^ k₂ = v₁ ^ k₂ * c₁ :=
      (Commute.zpow_right (hv1_cent_G3 c₁ hc1).symm k₂).eq
    have hkk : v₁ ^ k₁ * v₁ ^ k₂ = v₁ ^ k₂ * v₁ ^ k₁ := Commute.zpow_zpow_self v₁ k₁ k₂
    calc (c₁ * v₁ ^ k₁) * (c₂ * v₁ ^ k₂)
        = c₁ * (v₁ ^ k₁ * c₂) * v₁ ^ k₂ := by simp only [mul_assoc]
      _ = (c₁ * c₂) * (v₁ ^ k₁ * v₁ ^ k₂) := by rw [h12]; simp only [mul_assoc]
      _ = (c₂ * c₁) * (v₁ ^ k₂ * v₁ ^ k₁) := by rw [hc12, hkk]
      _ = c₂ * (c₁ * v₁ ^ k₂) * v₁ ^ k₁ := by simp only [mul_assoc]
      _ = (c₂ * v₁ ^ k₂) * (c₁ * v₁ ^ k₁) := by rw [h21]; simp only [mul_assoc]
  have hG14_bot : ⁅Group.maximalClassSeries G 1, Group.maximalClassSeries G 4⁆ = ⊥ := by
    rw [← hG.commutator_maximalClassSeries_top (by decide : 1 ≤ 3), Subgroup.commutator_comm]
    refine le_bot_iff.mp (Subgroup.commutator_commutator_le_of_rotate ?_ ?_)
    · rw [Subgroup.commutator_comm (⊤ : Subgroup G),
        hG.commutator_maximalClassSeries_top (by decide : 1 ≤ 1),
        show 1 + 1 = 2 by rfl]
      exact (Subgroup.commutator_mono le_rfl
        (Group.maximalClassSeries_antitone G (by decide : 2 ≤ 3))).trans hG2_bot.le
    · refine Subgroup.commutator_le.mpr fun y hy g _ ↦ Subgroup.mem_bot.mpr
        (commutatorElement_eq_one_iff_mul_comm.mpr
          (Subgroup.mem_center_iff.mp (h13_le_Z hy) g).symm)
  obtain ⟨C, hC_ndvd, hC⟩ := Group.exists_hallPetrescu_leading_term.{u} 3
  obtain ⟨t, t₁, _, ht₁, ht₁_not, ht1, ht2, htu, _⟩ :=
    hG.exists_blackburn_generators hp_odd hcard (by omega)
  let u₂ := Group.blackburnSeq t t₁ 2
  have hu2_mem : u₂ ∈ Group.maximalClassSeries G 3 := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, Group.maximalClassSeries_add_two]
    exact (htu 2 (by decide) (by omega)).1
  have hdeg := hG.degreeOfCommutativity_pos_of_gt_add_one hcard (by omega)
  have hnot_exc := (hG.degreeOfCommutativity_pos_iff_not_exceptional hcard (by omega)).mp hdeg
  have ht₁' : t₁ ∈ Group.maximalClassSeries G 1 := by
    simpa [Group.maximalClassSeries_one] using ht₁
  have hcong : t₁ ^ 3 * (u₂ ^ C)⁻¹ ∈ Group.maximalClassSeries G 4 := by
    refine pow_prime_mul_blackburnSeq_inv_mem_local hp_odd hG hcard (by omega)
      (fun s' x' W ↦ hC s' x' W) le_rfl (fun a b ha hb hab ↦ ?_) ht₁' ?_
    · rcases eq_or_lt_of_le ha with rfl | ha2
      · rcases eq_or_lt_of_le hb with rfl | hb2
        · rw [show 1 + 1 - 1 = 1 by rfl, hG.commutator_maximalClassSeries_self_eq hcard
            (by omega) 1]
          exact h12_le.trans (Group.maximalClassSeries_antitone G (by omega))
        · have hb_eq : b = 2 := by omega
          subst hb_eq
          rw [show 1 + 1 - 1 = 1 by rfl, show 1 + 2 - 1 = 2 by rfl]
          exact h12_le.trans (Group.maximalClassSeries_antitone G (by omega))
      · have ha2' : a = 2 := by omega
        have hb1 : b = 1 := by omega
        subst ha2'; subst hb1
        rw [show 1 + 2 - 1 = 2 by rfl, show 1 + 1 - 1 = 1 by rfl, Subgroup.commutator_comm]
        exact h12_le.trans (Group.maximalClassSeries_antitone G (by omega))
    · have htp_Z := hG.pow_prime_mem_center_of_notMem_twoStepCentralizer hp_odd hcard (by omega)
        ht1 ht2
      have htt1_1 : t * t₁ ∉ Group.firstTwoStepCentralizer G := fun h ↦ ht1 <| by
        simpa [mul_inv_cancel_right] using mul_mem h (inv_mem ht₁)
      have htt1_2 : t * t₁ ∉ Group.twoStepCentralizer G (n - 3) := fun h ↦ ht2 <| by
        have h2eq := (hG.not_isExceptional_iff_twoStepCentralizer_eq hcard
          (by omega)).mp hnot_exc (n - 3) (by omega) le_rfl
        rw [h2eq] at h ⊢
        simpa [mul_inv_cancel_right] using mul_mem h (inv_mem ht₁)
      have http_Z := hG.pow_prime_mem_center_of_notMem_twoStepCentralizer hp_odd hcard
        (by omega) htt1_1 htt1_2
      have hZ_le_4 : Z ≤ Group.maximalClassSeries G 4 := by
        change Subgroup.center G ≤ Group.maximalClassSeries G 4
        rw [← hG.maximalClassSeries_pred_eq_center hcard]
        exact Group.maximalClassSeries_antitone G (by omega)
      exact mul_mem (hZ_le_4 htp_Z) (inv_mem (hZ_le_4 http_Z))
  have h4_cent_t1 : Group.maximalClassSeries G 4 ≤ Subgroup.centralizer ({t₁} : Set G) :=
    fun g hg ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy]
      exact commutatorElement_eq_one_iff_mul_comm.mp <| Subgroup.mem_bot.mp <|
        hG14_bot ▸ Subgroup.commutator_mem_commutator ht₁' hg
  have hu2_C : u₂ ^ C ∈ Subgroup.centralizer ({t₁} : Set G) := by
    have ht1_inv : (t₁ ^ 3)⁻¹ ∈ Subgroup.centralizer ({t₁} : Set G) :=
      Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]; group
    simpa [mul_assoc] using inv_mem (mul_mem ht1_inv (h4_cent_t1 hcong))
  have hu2_3 : u₂ ^ 3 ∈ Subgroup.centralizer ({t₁} : Set G) := by
    have hmem := hG.pow_prime_mem_maximalClassSeries hp_odd hcard (by omega)
      (by decide : 2 ≤ 3) hu2_mem
    exact h4_cent_t1 (Group.maximalClassSeries_antitone G (by omega : 4 ≤ 3 + 3 - 1) hmem)
  have hu2_cent : u₂ ∈ Subgroup.centralizer ({t₁} : Set G) :=
    mem_of_pow_prime_mem_of_zpow_mem_local (by decide : Nat.Prime 3) hC_ndvd hu2_3 hu2_C
  have hG3_sup_u : Group.maximalClassSeries G 3 =
      Group.maximalClassSeries G 4 ⊔ Subgroup.zpowers u₂ := by
    have hu2_not : u₂ ∉ Group.maximalClassSeries G 4 := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, Group.maximalClassSeries_add_two]
      exact (htu 2 (by decide) (by omega)).2
    refine eq_sup_zpowers_of_prime_index_local (by decide : Nat.Prime 3)
      (Group.maximalClassSeries_antitone G (by decide : 3 ≤ 4)) hu2_mem hu2_not ?_
    rw [hG.natCard_maximalClassSeries hcard (by omega) (by omega),
      hG.natCard_maximalClassSeries hcard (by omega) (by omega),
      show n - 3 = (n - 4) + 1 by omega, pow_succ, mul_comm]
  have hG1_sup_t : Group.maximalClassSeries G 1 =
      Group.maximalClassSeries G 2 ⊔ Subgroup.zpowers t₁ := by
    refine eq_sup_zpowers_of_prime_index_local (by decide : Nat.Prime 3)
      (Group.maximalClassSeries_antitone G (by decide : 1 ≤ 2)) ht₁'
      (fun h ↦ ht₁_not (by rwa [← Group.maximalClassSeries_two])) ?_
    rw [hG.natCard_maximalClassSeries hcard (by omega) (by omega),
      hG.natCard_maximalClassSeries hcard (by omega) (by omega),
      show n - 1 = (n - 2) + 1 by omega, pow_succ, mul_comm]
  have hG23_bot : ⁅Group.maximalClassSeries G 2, Group.maximalClassSeries G 3⁆ = ⊥ :=
    le_bot_iff.mp ((Subgroup.commutator_mono le_rfl
      (Group.maximalClassSeries_antitone G (by decide : 2 ≤ 3))).trans hG2_bot.le)
  have ht1_cent_G3 : Group.maximalClassSeries G 3 ≤ Subgroup.centralizer ({t₁} : Set G) := by
    rw [hG3_sup_u]; exact sup_le h4_cent_t1 (Subgroup.zpowers_le.mpr hu2_cent)
  have hG13_bot : ⁅Group.maximalClassSeries G 1, Group.maximalClassSeries G 3⁆ = ⊥ := by
    refine le_bot_iff.mp (Subgroup.commutator_le.mpr fun a ha b hb ↦ Subgroup.mem_bot.mpr ?_)
    rw [hG1_sup_t, ← SetLike.mem_coe, Subgroup.normal_mul] at ha
    obtain ⟨c, hc, w, hw, rfl⟩ := Set.mem_mul.mp ha
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    have hcb : c * b = b * c := commutatorElement_eq_one_iff_mul_comm.mp
      (Subgroup.mem_bot.mp (hG23_bot ▸ Subgroup.commutator_mem_commutator hc hb))
    have htb : b * t₁ = t₁ * b := (Subgroup.mem_centralizer_iff.mp (ht1_cent_G3 hb) t₁ rfl).symm
    have htkb : t₁ ^ k * b = b * t₁ ^ k := (Commute.zpow_left htb.symm k).eq
    exact commutatorElement_eq_one_iff_mul_comm.mpr (by
      calc c * t₁ ^ k * b = c * (t₁ ^ k * b) := mul_assoc _ _ _
        _ = c * (b * t₁ ^ k) := by rw [htkb]
        _ = (c * b) * t₁ ^ k := by rw [mul_assoc]
        _ = (b * c) * t₁ ^ k := by rw [hcb]
        _ = b * (c * t₁ ^ k) := by rw [← mul_assoc])
  exact ⟨hG2_bot, hG13_bot⟩

private lemma commutator_abelian_and_deg_of_three_aux :
    ∀ (n : ℕ), 4 ≤ n → ∀ {G : Type u} [Group G],
      IsMaximalClassPGroup 3 G → Nat.card G = 3 ^ n →
      IsMulCommutative ↥(commutator G) ∧
        n - 4 ≤ IsMaximalClassPGroup.degreeOfCommutativity G n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn4 G _ hG hcard
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have : Finite G := hG.finite
    have hp_odd : Odd 3 := by decide
    rcases eq_or_lt_of_le hn4 with rfl | hn5
    · have hG1 := hG.isMulCommutative_firstTwoStepCentralizer_of_natCard_eq_pow_four hcard
      have hcomm_ab : IsMulCommutative ↥(commutator G) :=
        ⟨⟨fun a b ↦ Subtype.ext <| by
          have ha : a.1 ∈ Group.firstTwoStepCentralizer G :=
            Group.commutator_le_firstTwoStepCentralizer G a.2
          have hb : b.1 ∈ Group.firstTwoStepCentralizer G :=
            Group.commutator_le_firstTwoStepCentralizer G b.2
          simpa only [Subgroup.coe_mul] using
            congrArg Subtype.val (mul_comm' (⟨a.1, ha⟩ : ↥(Group.firstTwoStepCentralizer G))
              ⟨b.1, hb⟩)⟩⟩
      exact ⟨hcomm_ab, by simp⟩
    · rcases eq_or_lt_of_le (by omega : 5 ≤ n) with rfl | hn6
      · have hdeg := hG.degreeOfCommutativity_pos_of_gt_add_one hcard (by decide)
        have h2_bot : ⁅Group.maximalClassSeries G 2, Group.maximalClassSeries G 2⁆ = ⊥ := by
          refine le_bot_iff.mp ((hG.commutator_maximalClassSeries_le_of_le_degreeOfCommutativity
            hcard (by decide) (l := 1) (i := 2) (j := 2) hdeg (by decide) (by decide)).trans ?_)
          rw [hG.maximalClassSeries_eq_bot_of_ge hcard le_rfl]
        have hcomm_ab : IsMulCommutative ↥(commutator G) := ⟨⟨fun a b ↦ Subtype.ext <| by
          have ha2 : a.1 ∈ Group.maximalClassSeries G 2 := by
            rw [Group.maximalClassSeries_two]; exact a.2
          have hb2 : b.1 ∈ Group.maximalClassSeries G 2 := by
            rw [Group.maximalClassSeries_two]; exact b.2
          refine (commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp ?_)).symm
          rw [← h2_bot]
          exact Subgroup.commutator_mem_commutator hb2 ha2⟩⟩
        exact ⟨hcomm_ab, by omega⟩
      · have : Group.IsNilpotent G := hG.isNilpotent
        have hpart := maximalSubgroups_partition_of_prime_add_one_lt (p := 3) (by decide)
          hG hcard (by omega)
        obtain ⟨⟨M, hM_coatom, hM_max⟩⟩ :
            Nonempty {M : Subgroup G | IsCoatom M ∧ IsMaximalClassPGroup 3 M} :=
          (Nat.card_pos_iff.mp (by rw [hpart.2.2.2.2]; decide)).1
        obtain ⟨hM_norm, hM_idx⟩ :=
          hG.isPGroup.normal_and_index_eq_prime_of_isCoatom hM_coatom
        have hM_card : Nat.card ↥M = 3 ^ (n - 1) := by
          have hmul := M.card_mul_index
          rw [hcard, hM_idx, show 3 ^ n = 3 ^ (n - 1) * 3 by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at hmul
          exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3) hmul
        obtain ⟨hM_comm_ab, -⟩ := ih (n - 1) (by omega) (by omega) hM_max hM_card
        have hM_comm_norm : ((commutator ↥M).map M.subtype).Normal :=
          normal_map_characteristic_of_normal inferInstance
        have hM_comm_le : (commutator ↥M).map M.subtype ≤ commutator G := by
          rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
          exact Subgroup.commutator_mono le_top le_top
        have hM_comm_card : Nat.card ↥((commutator ↥M).map M.subtype) = 3 ^ (n - 3) := by
          rw [← Nat.card_congr
            (Subgroup.equivMapOfInjective _ _ M.subtype_injective).toEquiv,
            hM_max.natCard_commutator hM_card, show n - 1 - 2 = n - 3 by omega]
        have hG3_eq : (commutator ↥M).map M.subtype = Group.maximalClassSeries G 3 := by
          obtain ⟨i, hi2, hin, heq⟩ :=
            hG.eq_maximalClassSeries_of_normal_le_commutator hcard hM_comm_le
          have hci := hG.natCard_maximalClassSeries hcard (by omega) hin
          rw [← heq, hM_comm_card] at hci
          have hni : n - 3 = n - i := Nat.pow_right_injective (by decide : 1 < 3) hci
          have hie : i = 3 := by omega
          exact heq.trans (congrArg (Group.maximalClassSeries G) hie)
        have hG3_ab : IsMulCommutative ↥(Group.maximalClassSeries G 3) := by
          let e3 : ↥(commutator ↥M) ≃* ↥(Group.maximalClassSeries G 3) :=
            (Subgroup.equivMapOfInjective _ _ M.subtype_injective).trans
              (subgroupMulEquivOfEq hG3_eq)
          exact ⟨⟨fun a b ↦ e3.symm.injective
            (by rw [map_mul, map_mul, mul_comm' (e3.symm a) (e3.symm b)])⟩⟩
        have hG3_comm : ⁅Group.maximalClassSeries G 3, Group.maximalClassSeries G 3⁆ = ⊥ :=
          le_bot_iff.mp (Subgroup.commutator_le.mpr fun a ha b hb ↦ Subgroup.mem_bot.mpr <|
            commutatorElement_eq_one_iff_mul_comm.mpr <|
              (congrArg Subtype.val
                (mul_comm' (⟨a, ha⟩ : ↥(Group.maximalClassSeries G 3)) ⟨b, hb⟩)))
        have hcomm_bot_of_G2_bot :
            ⁅Group.maximalClassSeries G 2, Group.maximalClassSeries G 2⁆ = ⊥ →
            ⁅Group.maximalClassSeries G 1, Group.maximalClassSeries G 3⁆ = ⊥ →
            IsMulCommutative ↥(commutator G) ∧
              n - 4 ≤ IsMaximalClassPGroup.degreeOfCommutativity G n := by
          intro hG2_bot hG13_bot
          have hG12_le_Z : ⁅Group.maximalClassSeries G 1, Group.maximalClassSeries G 2⁆ ≤
              Group.maximalClassSeries G (n - 1) := by
            rw [hG.maximalClassSeries_pred_eq_center hcard]
            have hrot : ⁅⁅Group.maximalClassSeries G 1, Group.maximalClassSeries G 2⁆,
                (⊤ : Subgroup G)⁆ = ⊥ := by
              refine le_bot_iff.mp (Subgroup.commutator_commutator_le_of_rotate ?_ ?_)
              · rw [hG.commutator_maximalClassSeries_top (by decide : 1 ≤ 2),
                  Subgroup.commutator_comm]
                exact hG13_bot.le
              · rw [Subgroup.commutator_comm (⊤ : Subgroup G),
                  hG.commutator_maximalClassSeries_top (by decide : 1 ≤ 1)]
                exact hG2_bot.le
            intro x hx
            exact Subgroup.mem_center_iff.mpr fun g ↦ (commutatorElement_eq_one_iff_mul_comm.mp <|
              Subgroup.mem_bot.mp (hrot ▸
                Subgroup.commutator_mem_commutator hx (Subgroup.mem_top g))).symm
          have hcomm_ab : IsMulCommutative ↥(commutator G) := ⟨⟨fun a b ↦ Subtype.ext <| by
            have ha2 : a.1 ∈ Group.maximalClassSeries G 2 := by
              rw [Group.maximalClassSeries_two]; exact a.2
            have hb2 : b.1 ∈ Group.maximalClassSeries G 2 := by
              rw [Group.maximalClassSeries_two]; exact b.2
            refine (commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp ?_)).symm
            rw [← hG2_bot]
            exact Subgroup.commutator_mem_commutator hb2 ha2⟩⟩
          refine ⟨hcomm_ab, hG.le_degreeOfCommutativity_of_forall hcard (by omega)
            (by omega) fun i j hi hj ↦ ?_⟩
          rcases eq_or_lt_of_le hi with rfl | hi2
          · rcases eq_or_lt_of_le hj with rfl | hj2
            · rw [hG.commutator_maximalClassSeries_self_eq hcard (by omega) 1]
              exact hG12_le_Z.trans (Group.maximalClassSeries_antitone G (by omega))
            · rcases eq_or_lt_of_le (by omega : 2 ≤ j) with rfl | hj3
              · exact hG12_le_Z.trans (Group.maximalClassSeries_antitone G (by omega))
              · have hle : ⁅Group.maximalClassSeries G 1, Group.maximalClassSeries G j⁆ ≤
                    ⁅Group.maximalClassSeries G 1, Group.maximalClassSeries G 3⁆ :=
                  Subgroup.commutator_mono le_rfl (Group.maximalClassSeries_antitone G (by omega))
                rw [hG13_bot] at hle; exact hle.trans bot_le
          · rcases eq_or_lt_of_le hj with rfl | hj2
            · rcases eq_or_lt_of_le (by omega : 2 ≤ i) with rfl | hi3
              · rw [Subgroup.commutator_comm]
                exact hG12_le_Z.trans (Group.maximalClassSeries_antitone G (by omega))
              · rw [Subgroup.commutator_comm]
                have hle : ⁅Group.maximalClassSeries G 1, Group.maximalClassSeries G i⁆ ≤
                    ⁅Group.maximalClassSeries G 1, Group.maximalClassSeries G 3⁆ :=
                  Subgroup.commutator_mono le_rfl (Group.maximalClassSeries_antitone G (by omega))
                rw [hG13_bot] at hle; exact hle.trans bot_le
            · have hle : ⁅Group.maximalClassSeries G i, Group.maximalClassSeries G j⁆ ≤
                  ⁅Group.maximalClassSeries G 2, Group.maximalClassSeries G 2⁆ :=
                Subgroup.commutator_mono (Group.maximalClassSeries_antitone G hi2)
                  (Group.maximalClassSeries_antitone G hj2)
              rw [hG2_bot] at hle; exact hle.trans bot_le
        rcases eq_or_lt_of_le (by omega : 6 ≤ n) with rfl | hn7
        · have hdeg := hG.degreeOfCommutativity_pos_of_gt_add_one hcard (by decide)
          have hnot_exc := (hG.degreeOfCommutativity_pos_iff_not_exceptional hcard
            (by decide)).mp hdeg
          have h2_bot : ⁅Group.maximalClassSeries G 2, Group.maximalClassSeries G 2⁆ = ⊥ := by
            rw [hG.commutator_maximalClassSeries_self_eq hcard (by decide) 2]
            refine le_bot_iff.mp ((hG.commutator_maximalClassSeries_le_of_le_degreeOfCommutativity
              hcard (by decide) (l := 1) (i := 2) (j := 3) hdeg (by decide) (by decide)).trans ?_)
            rw [hG.maximalClassSeries_eq_bot_of_ge hcard le_rfl]
          have hG14_bot : ⁅Group.maximalClassSeries G 1, Group.maximalClassSeries G 4⁆ = ⊥ := by
            refine le_bot_iff.mp ((hG.commutator_maximalClassSeries_le_of_le_degreeOfCommutativity
              hcard (by decide) (l := 1) (i := 1) (j := 4) hdeg le_rfl (by decide)).trans ?_)
            rw [hG.maximalClassSeries_eq_bot_of_ge hcard le_rfl]
          obtain ⟨C, hC_ndvd, hC⟩ := Group.exists_hallPetrescu_leading_term.{u} 3
          obtain ⟨s, s₁, _, hs₁, hs₁_not, hs1, hs2, hu, _⟩ :=
            hG.exists_blackburn_generators hp_odd hcard (by decide)
          let u₂ := Group.blackburnSeq s s₁ 2
          have hu2_mem : u₂ ∈ Group.maximalClassSeries G 3 := by
            rw [show (3 : ℕ) = 1 + 2 by rfl, Group.maximalClassSeries_add_two]
            exact (hu 2 (by decide) (by decide)).1
          have hs₁' : s₁ ∈ Group.maximalClassSeries G 1 := by
            simpa [Group.maximalClassSeries_one] using hs₁
          have hcong : s₁ ^ 3 * (u₂ ^ C)⁻¹ ∈ Group.maximalClassSeries G 4 := by
            refine pow_prime_mul_blackburnSeq_inv_mem_local hp_odd hG hcard (by decide)
              (fun s' x' W ↦ hC s' x' W) le_rfl (fun a b ha hb hab ↦ ?_) hs₁' ?_
            · rcases eq_or_lt_of_le ha with rfl | ha2
              · rcases eq_or_lt_of_le hb with rfl | hb2
                · rw [hG.commutator_maximalClassSeries_self_eq hcard (by decide) 1]
                  exact (hG.commutator_maximalClassSeries_le_of_le_degreeOfCommutativity hcard
                    (by decide) hdeg le_rfl (by decide)).trans
                    (Group.maximalClassSeries_antitone G (by decide))
                · rw [show 1 + 1 - 1 = 1 by rfl, show 1 + b - 1 = b by omega]
                  exact (hG.commutator_maximalClassSeries_le_of_le_degreeOfCommutativity hcard
                    (by decide) hdeg le_rfl hb).trans
                    (Group.maximalClassSeries_antitone G (by omega))
              · have ha2 : a = 2 := by omega
                have hb1 : b = 1 := by omega
                subst ha2; subst hb1
                rw [show 1 + 2 - 1 = 2 by rfl, show 1 + 1 - 1 = 1 by rfl,
                  Subgroup.commutator_comm]
                exact (hG.commutator_maximalClassSeries_le_of_le_degreeOfCommutativity hcard
                  (by decide) hdeg le_rfl (by decide)).trans
                  (Group.maximalClassSeries_antitone G (by decide))
            · have hsp_Z := hG.pow_prime_mem_center_of_notMem_twoStepCentralizer hp_odd hcard
                (by decide) hs1 hs2
              have hss1_1 : s * s₁ ∉ Group.firstTwoStepCentralizer G := fun h ↦ hs1 <| by
                simpa [mul_inv_cancel_right] using mul_mem h (inv_mem hs₁)
              have hss1_2 : s * s₁ ∉ Group.twoStepCentralizer G (6 - 3) := fun h ↦ hs2 <| by
                have h2eq := (hG.not_isExceptional_iff_twoStepCentralizer_eq hcard
                  (by decide)).mp hnot_exc (6 - 3) (by decide) le_rfl
                rw [h2eq] at h ⊢
                simpa [mul_inv_cancel_right] using mul_mem h (inv_mem hs₁)
              have hssp_Z := hG.pow_prime_mem_center_of_notMem_twoStepCentralizer hp_odd hcard
                (by decide) hss1_1 hss1_2
              have hZ_le_4 : Subgroup.center G ≤ Group.maximalClassSeries G 4 := by
                rw [← hG.maximalClassSeries_pred_eq_center hcard]
                exact Group.maximalClassSeries_antitone G (by decide)
              exact mul_mem (hZ_le_4 hsp_Z) (inv_mem (hZ_le_4 hssp_Z))
          have h4_cent_s1 : Group.maximalClassSeries G 4 ≤ Subgroup.centralizer ({s₁} : Set G) :=
            fun g hg ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
              rw [Set.mem_singleton_iff.mp hy]
              exact commutatorElement_eq_one_iff_mul_comm.mp <| Subgroup.mem_bot.mp <|
                hG14_bot ▸ Subgroup.commutator_mem_commutator hs₁' hg
          have hu2_C : u₂ ^ C ∈ Subgroup.centralizer ({s₁} : Set G) := by
            have hs1_inv : (s₁ ^ 3)⁻¹ ∈ Subgroup.centralizer ({s₁} : Set G) :=
              Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
                rw [Set.mem_singleton_iff.mp hy]; group
            have hmem := mul_mem hs1_inv (h4_cent_s1 hcong)
            simpa [mul_assoc] using inv_mem hmem
          have hu2_3 : u₂ ^ 3 ∈ Subgroup.centralizer ({s₁} : Set G) := by
            have hmem := hG.pow_prime_mem_maximalClassSeries hp_odd hcard (by decide)
              (by decide : 2 ≤ 3) hu2_mem
            exact h4_cent_s1 (Group.maximalClassSeries_antitone G (by decide) hmem)
          have hu2_cent : u₂ ∈ Subgroup.centralizer ({s₁} : Set G) :=
            mem_of_pow_prime_mem_of_zpow_mem_local (by decide : Nat.Prime 3) hC_ndvd hu2_3 hu2_C
          have hG3_sup : Group.maximalClassSeries G 3 =
              Group.maximalClassSeries G 4 ⊔ Subgroup.zpowers u₂ := by
            have hu2_not : u₂ ∉ Group.maximalClassSeries G 4 := by
              rw [show (4 : ℕ) = 2 + 2 by rfl, Group.maximalClassSeries_add_two]
              exact (hu 2 (by decide) (by decide)).2
            refine eq_sup_zpowers_of_prime_index_local (by decide : Nat.Prime 3)
              (Group.maximalClassSeries_antitone G (by decide : 3 ≤ 4)) hu2_mem hu2_not ?_
            rw [hG.natCard_maximalClassSeries hcard (by decide) (by decide),
              hG.natCard_maximalClassSeries hcard (by decide) (by decide)]; decide
          have hG1_sup : Group.maximalClassSeries G 1 =
              Group.maximalClassSeries G 2 ⊔ Subgroup.zpowers s₁ := by
            refine eq_sup_zpowers_of_prime_index_local (by decide : Nat.Prime 3)
              (Group.maximalClassSeries_antitone G (by decide : 1 ≤ 2)) hs₁'
              (fun h ↦ hs₁_not (by rwa [← Group.maximalClassSeries_two])) ?_
            rw [hG.natCard_maximalClassSeries hcard (by decide) (by decide),
              hG.natCard_maximalClassSeries hcard (by decide) (by decide)]; decide
          have hG2_comm_G3 : ⁅Group.maximalClassSeries G 2, Group.maximalClassSeries G 3⁆ = ⊥ :=
            le_bot_iff.mp ((Subgroup.commutator_mono le_rfl
              (Group.maximalClassSeries_antitone G (by decide : 2 ≤ 3))).trans h2_bot.le)
          have hs1_cent_G3 : Group.maximalClassSeries G 3 ≤ Subgroup.centralizer ({s₁} : Set G) :=
          by
            rw [hG3_sup]
            exact sup_le h4_cent_s1 (Subgroup.zpowers_le.mpr hu2_cent)
          have hG13_bot : ⁅Group.maximalClassSeries G 1, Group.maximalClassSeries G 3⁆ = ⊥ := by
            refine le_bot_iff.mp
              (Subgroup.commutator_le.mpr fun a ha b hb ↦ Subgroup.mem_bot.mpr ?_)
            rw [hG1_sup, ← SetLike.mem_coe, Subgroup.normal_mul] at ha
            obtain ⟨c, hc, z, hz, rfl⟩ := Set.mem_mul.mp ha
            obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
            have hcb : c * b = b * c := commutatorElement_eq_one_iff_mul_comm.mp
              (Subgroup.mem_bot.mp (hG2_comm_G3 ▸ Subgroup.commutator_mem_commutator hc hb))
            have hsb : Commute s₁ b := Subgroup.mem_centralizer_iff.mp (hs1_cent_G3 hb) s₁ rfl
            have hskb : s₁ ^ k * b = b * s₁ ^ k := (hsb.zpow_left k).eq
            exact commutatorElement_eq_one_iff_mul_comm.mpr (by
              calc c * s₁ ^ k * b = c * (s₁ ^ k * b) := by group
                _ = c * (b * s₁ ^ k) := by rw [hskb]
                _ = (c * b) * s₁ ^ k := by group
                _ = (b * c) * s₁ ^ k := by rw [hcb]
                _ = b * (c * s₁ ^ k) := by group)
          exact hcomm_bot_of_G2_bot h2_bot hG13_bot
        · let Z := Subgroup.center G
          have hQ_max : IsMaximalClassPGroup 3 (G ⧸ Z) := hG.quotient_center hcard (by omega)
          have hQ_card : Nat.card (G ⧸ Z) = 3 ^ (n - 1) := hG.natCard_quotient_center hcard
          obtain ⟨-, hQ_deg⟩ := ih (n - 1) (by omega) (by omega) hQ_max hQ_card
          obtain ⟨hG2_bot, hG13_bot⟩ :=
            commutator_abelian_and_deg_of_three_ge_seven hn7 hG hcard hQ_deg hG3_ab hG3_comm
          exact hcomm_bot_of_G2_bot hG2_bot hG13_bot

/-- In any maximal-class $3$-group $G$, the commutator subgroup $[G, G]$ is abelian. -/
theorem isMulCommutative_commutator_of_isMaximalClassPGroup_three {G : Type u} [Group G]
    (hG : IsMaximalClassPGroup 3 G) : IsMulCommutative ↥(commutator G) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨n, hn3, hcard, -⟩ := isMaximalClassPGroup_iff.mp hG
  rcases eq_or_lt_of_le hn3 with rfl | hn4
  · have : IsCyclic ↥(commutator G) := isCyclic_of_prime_card (p := 3) <| by
      simpa using hG.natCard_commutator hcard
    infer_instance
  · exact (commutator_abelian_and_deg_of_three_aux n hn4 hG hcard).1

end PrimeThreeCommutator

end Papers.arxiv_2006_15737
