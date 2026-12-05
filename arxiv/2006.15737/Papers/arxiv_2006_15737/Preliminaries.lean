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

public import PaperLib.GroupTheory.PGroup.Frattini
public import PaperLib.GroupTheory.PGroup.MaximalClass
public import PaperLib.GroupTheory.PGroup.NormalAbelian

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FinCases

/-!
# Preliminaries on Nilpotent Groups and Finite $p$-Groups

This module formalizes Section 2 (*Preliminaries*, lines 126–207) of Noureddine Snanou, *On
p-groups of maximal class* (`arXiv:2006.15737v2`), together with supporting
automorphism-divisibility and abelian index-$p$ lemmas used throughout the paper.

## Main declarations

* `ncHom`, `ncHom_injective`, `natCard_normalizer_quotient_centralizer_dvd`,
  `quotient_center_embeds_mulAut`: the $N/C$-theorem embedding $N_G(H) / C_G(H)$ into
  $\mathrm{Aut}(H)$ and $G / Z(G)$ into $\mathrm{Aut}(G)$.
* `nilpotencyClass_eq_iff_lowerCentralSeries`, `nilpotencyClass_eq_iff_upperCentralSeries`,
  `nilpotencyClass_eq_tfae`, `isNilpotent_and_nilpotencyClass_eq_tfae`,
  `isNilpotent_and_nilpotencyClass_eq_zero_iff`, `isNilpotent_and_nilpotencyClass_eq_one_iff`,
  `central_and_derived_series_basics`: equivalence of nilpotency class $c$ with strict lower and
  upper central series of length $c$, class $0$ and $1$ characterizations, and characteristicity
  and commutator properties of the central and derived series.
* `nilpotent_pgroup_class_le`, `nilpotent_pgroup_index_upperCentralSeries_pred`,
  `nilpotent_pgroup_coatom_normal_and_index`, `nilpotent_pgroup_index_commutator`,
  `nilpotent_pgroup_properties`: Theorem 2.1 on $p$-groups of order $p^m \ge p^2$.
* `lowerCentralSeries_le_of_normal_index_eq_pow`: Corollary 2.1, showing
  $\gamma_{i-1}(G) \le N$ ($K_i(G) \le N$ in $1$-indexed notation) whenever $N \trianglelefteq G$
  has index $p^i \ge p^2$.
* `not_prime_sq_dvd_natCard_mulAut_of_card_eq_prime_sq`,
  `not_prime_pow_four_dvd_natCard_mulAut_of_card_eq_prime_cube`,
  `natCard_eq_prime_mul_commutator_mul_center_of_abelian_index_prime`: supporting lemmas for
  Section 3, Section 4, and Section 5.

## Source correspondence

* `main.tex` (`arXiv:2006.15737v2`, Section 2, lines 126–207):
  * Centralizer, normalizer, and $N/C$-theorem (Berkovich, Vol. 1, Introduction, Proposition 12,
    lines 128–149): `centralizer_normalizer_basics`, `ncHom`, `ncHom_injective`,
    `natCard_normalizer_quotient_centralizer_dvd`, `quotient_center_embeds_mulAut`.
  * Definition 2.1, central/derived series properties, and Definition 2.2 (lines 151–179):
    `central_and_derived_series_basics`, `isNilpotent_and_nilpotencyClass_eq_zero_iff`,
    `isNilpotent_and_nilpotencyClass_eq_one_iff`.
  * Lemma 2.1 (lines 181–187):
    `nilpotencyClass_eq_iff_lowerCentralSeries`, `nilpotencyClass_eq_iff_upperCentralSeries`,
    `nilpotencyClass_eq_tfae`, `isNilpotent_and_nilpotencyClass_eq_tfae`.
  * Theorem 2.1 (lines 189–197): `nilpotent_pgroup_class_le`,
    `nilpotent_pgroup_index_upperCentralSeries_pred`,
    `nilpotent_pgroup_coatom_normal_and_index`, `nilpotent_pgroup_index_commutator`,
    `nilpotent_pgroup_properties`.
  * Corollary 2.1 (lines 199–207): `lowerCentralSeries_le_of_normal_index_eq_pow`.

## Implementation notes

* `main.tex` lines 159–160 write $K_i(G) / K_{i+1}(G) \le Z(G / K_i(G))$ instead of
  $K_i(G) / K_{i+1}(G) \le Z(G / K_{i+1}(G))$; formalized with $G / K_{i+1}(G)$ in
  `central_and_derived_series_basics`. See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2006_15737

open Subgroup
open scoped commutatorElement

section NCTheorem

section WithGroup

variable {G : Type*} [Group G]

/-- Basic centralizer and normalizer inclusions: $C_G(H) = \top \iff H \le Z(G)$,
$C_G(H) \le N_G(H)$, and $H \le N_G(H)$. -/
theorem centralizer_normalizer_basics (H : Subgroup G) :
    (Subgroup.centralizer (H : Set G) = ⊤ ↔ H ≤ Subgroup.center G) ∧
      Subgroup.centralizer (H : Set G) ≤ Subgroup.normalizer (H : Set G) ∧
      H ≤ Subgroup.normalizer (H : Set G) := by
  refine ⟨⟨fun htop x hx ↦ Subgroup.mem_center_iff.mpr fun g ↦ ?_,
      fun hle ↦ eq_top_iff.mpr fun g _ ↦ Subgroup.mem_centralizer_iff.mpr fun x hx ↦
        (Subgroup.mem_center_iff.mp (hle hx) g).symm⟩,
    fun g hg ↦ Subgroup.mem_normalizer_iff.mpr fun n ↦ ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩,
    Subgroup.le_normalizer⟩
  · have hg : g ∈ Subgroup.centralizer (H : Set G) := htop.symm ▸ Subgroup.mem_top g
    exact (Subgroup.mem_centralizer_iff.mp hg x hx).symm
  · rw [← Subgroup.mem_centralizer_iff.mp hg n hn, mul_inv_cancel_right]
    exact hn
  · have hinv : g⁻¹ ∈ Subgroup.centralizer (H : Set G) := inv_mem hg
    have hc := Subgroup.mem_centralizer_iff.mp hinv (g * n * g⁻¹) hn
    have heq : n = g * n * g⁻¹ := by
      calc n = g⁻¹ * (g * n * g⁻¹) * g := by group
        _ = (g * n * g⁻¹) * g⁻¹ * g := by rw [hc]
        _ = g * n * g⁻¹ := by group
    exact heq ▸ hn

private noncomputable def ncMap (H : Subgroup G) :
    Subgroup.normalizer (H : Set G) →* MulAut H :=
  (MulAut.congr (Subgroup.subgroupOfEquivOfLe
    (Subgroup.le_normalizer (H := H)))).toMonoidHom.comp
      (MulAut.conjNormal (G := Subgroup.normalizer (H : Set G))
        (H := H.subgroupOf (Subgroup.normalizer (H : Set G))))

private lemma ker_ncMap (H : Subgroup G) :
    (ncMap H).ker =
      (Subgroup.centralizer (H : Set G)).subgroupOf (Subgroup.normalizer (H : Set G)) := by
  ext ⟨g, hg⟩
  rw [ncMap, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    map_eq_one_iff _ (MulEquiv.injective _), MulEquiv.ext_iff, Subgroup.mem_subgroupOf,
    Subgroup.mem_centralizer_iff]
  refine ⟨fun h x hx ↦ ?_, fun h ⟨⟨x, _⟩, hx⟩ ↦ ?_⟩
  · have h1 := congrArg (fun u : ↥(H.subgroupOf (Subgroup.normalizer (H : Set G))) ↦
        ((u : Subgroup.normalizer (H : Set G)) : G))
      (h ⟨⟨x, Subgroup.le_normalizer hx⟩, hx⟩)
    simp only [MulAut.conjNormal_apply, MulAut.one_apply, Subgroup.coe_mul, InvMemClass.coe_inv]
      at h1
    exact eq_mul_inv_iff_mul_eq.mp h1.symm
  · ext
    simp only [MulAut.conjNormal_apply, MulAut.one_apply, Subgroup.coe_mul, InvMemClass.coe_inv]
    exact mul_inv_eq_iff_eq_mul.mpr (h x hx).symm

/-- The canonical $N/C$-homomorphism $N_G(H) / C_G(H) \to \mathrm{Aut}(H)$ induced by conjugation
for any subgroup $H \le G$. -/
noncomputable def ncHom (H : Subgroup G) :
    Subgroup.normalizer (H : Set G) ⧸
      (Subgroup.centralizer (H : Set G)).subgroupOf (Subgroup.normalizer (H : Set G)) →*
      MulAut H :=
  QuotientGroup.lift
    ((Subgroup.centralizer (H : Set G)).subgroupOf (Subgroup.normalizer (H : Set G)))
    (ncMap H)
    (ker_ncMap H).ge

/-- The **$N/C$-theorem**: for any subgroup $H \le G$, the conjugation map
$N_G(H) / C_G(H) \to \mathrm{Aut}(H)$ is injective. -/
theorem ncHom_injective (H : Subgroup G) : Function.Injective (ncHom H) := by
  rw [ncHom, QuotientGroup.injective_lift_iff, ker_ncMap, eq_comm]

/-- Divisibility consequence of the $N/C$-theorem:
$|N_G(H) / C_G(H)|$ divides $|\mathrm{Aut}(H)|$. -/
theorem natCard_normalizer_quotient_centralizer_dvd (H : Subgroup G) :
    Nat.card (Subgroup.normalizer (H : Set G) ⧸
      (Subgroup.centralizer (H : Set G)).subgroupOf (Subgroup.normalizer (H : Set G))) ∣
      Nat.card (MulAut H) := by
  let N := Subgroup.normalizer (H : Set G)
  let e := QuotientGroup.quotientKerEquivRange (ncMap H)
  have hker := ker_ncMap H
  let e' : (N ⧸ (Subgroup.centralizer (H : Set G)).subgroupOf N) ≃* (ncMap H).range :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans e
  rw [Nat.card_congr e'.toEquiv]
  exact Subgroup.card_subgroup_dvd_card _

end WithGroup

/-- Particular case of the $N/C$-theorem: $G / Z(G)$ embeds injectively into $\mathrm{Aut}(G)$. -/
theorem quotient_center_embeds_mulAut (G : Type*) [Group G] :
    ∃ φ : (G ⧸ Subgroup.center G) →* MulAut G, Function.Injective φ := by
  refine ⟨QuotientGroup.lift (Subgroup.center G) MulAut.conj fun g hg ↦
      MonoidHom.mem_ker.mpr <| MulEquiv.ext fun x ↦ ?_, ?_⟩
  · rw [MulAut.conj_apply, MulAut.one_apply, (Subgroup.mem_center_iff.mp hg x).symm,
      mul_inv_cancel_right]
  · rw [QuotientGroup.injective_lift_iff]
    ext g
    simp [MulEquiv.ext_iff, Subgroup.mem_center_iff, eq_mul_inv_iff_mul_eq, eq_comm]

end NCTheorem

section NilpotentSeries

variable {G : Type*} [Group G]

/-- Characterization of `Group.nilpotencyClass G = c` for a nilpotent group $G$ in terms of the
lower central series (`0`-indexed `Subgroup.lowerCentralSeries`, so $K_i(G) = \gamma_{i-1}(G)$):
$\gamma_0(G) > \gamma_1(G) > \dots > \gamma_c(G) = \bot$. -/
theorem nilpotencyClass_eq_iff_lowerCentralSeries [Group.IsNilpotent G] (c : ℕ) :
    Group.nilpotencyClass G = c ↔
      (∀ k < c, lowerCentralSeries (⊤ : Subgroup G) (k + 1) <
        lowerCentralSeries (⊤ : Subgroup G) k) ∧
      lowerCentralSeries (⊤ : Subgroup G) c = ⊥ := by
  constructor
  · rintro rfl
    refine ⟨fun k hk ↦ ?_, Subgroup.lowerCentralSeries_nilpotencyClass⟩
    refine lt_of_le_of_ne (Subgroup.lowerCentralSeries_antitone ⊤ (Nat.le_succ k)) fun heq ↦ ?_
    have hstab : ∀ d : ℕ, lowerCentralSeries (⊤ : Subgroup G) (k + d) =
        lowerCentralSeries (⊤ : Subgroup G) k := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← add_assoc, Subgroup.lowerCentralSeries_succ, ih,
          ← Subgroup.lowerCentralSeries_succ, heq.symm]
    have hbot : lowerCentralSeries (⊤ : Subgroup G) k = ⊥ := by
      rw [← hstab (Group.nilpotencyClass G - k), Nat.add_sub_of_le hk.le,
        Subgroup.lowerCentralSeries_nilpotencyClass]
    have hle := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hbot
    omega
  · rintro ⟨hstrict, hbot⟩
    have hle : Group.nilpotencyClass G ≤ c :=
      Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hbot
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact heq
    · have hbot' : lowerCentralSeries (⊤ : Subgroup G) (Group.nilpotencyClass G) = ⊥ :=
        Subgroup.lowerCentralSeries_nilpotencyClass
      have hsucc_bot : lowerCentralSeries (⊤ : Subgroup G) (Group.nilpotencyClass G + 1) = ⊥ :=
        le_bot_iff.mp ((Subgroup.lowerCentralSeries_antitone ⊤
          (Nat.le_succ _)).trans_eq hbot')
      exact absurd (hbot'.trans hsucc_bot.symm) (hstrict _ hlt).ne'

/-- Characterization of `Group.nilpotencyClass G = c` for a nilpotent group $G$ in terms of the
upper central series: $Z_0(G) < Z_1(G) < \dots < Z_c(G) = \top$. -/
theorem nilpotencyClass_eq_iff_upperCentralSeries [Group.IsNilpotent G] (c : ℕ) :
    Group.nilpotencyClass G = c ↔
      (∀ k < c, upperCentralSeries G k < upperCentralSeries G (k + 1)) ∧
      upperCentralSeries G c = ⊤ := by
  constructor
  · rintro rfl
    refine ⟨fun k hk ↦ ?_, Subgroup.upperCentralSeries_nilpotencyClass⟩
    refine lt_of_le_of_ne (Subgroup.upperCentralSeries_mono G (Nat.le_succ k)) fun heq ↦ ?_
    have hstab : ∀ d : ℕ, upperCentralSeries G (k + d) = upperCentralSeries G k := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        have hstep : upperCentralSeries G (k + d + 1) = upperCentralSeries G (k + d) := by
          ext x
          rw [Subgroup.mem_upperCentralSeries_succ_iff, ih,
            ← Subgroup.mem_upperCentralSeries_succ_iff, ← heq]
        rw [← add_assoc]
        exact hstep.trans ih
    have htop : upperCentralSeries G k = ⊤ := by
      rw [← hstab (Group.nilpotencyClass G - k), Nat.add_sub_of_le hk.le,
        Subgroup.upperCentralSeries_nilpotencyClass]
    have hle := Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp htop
    omega
  · rintro ⟨hstrict, htop⟩
    have hle : Group.nilpotencyClass G ≤ c :=
      Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp htop
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact heq
    · have htop' : upperCentralSeries G (Group.nilpotencyClass G) = ⊤ :=
        Subgroup.upperCentralSeries_nilpotencyClass
      have hsucc_top : upperCentralSeries G (Group.nilpotencyClass G + 1) = ⊤ :=
        top_le_iff.mp (htop'.symm.trans_le (Subgroup.upperCentralSeries_mono G (Nat.le_succ _)))
      exact absurd (htop'.trans hsucc_top.symm) (hstrict _ hlt).ne

/-- Combined TFAE characterization of `Group.nilpotencyClass G = c` via lower and upper central
series for a nilpotent group. -/
theorem nilpotencyClass_eq_tfae [Group.IsNilpotent G] (c : ℕ) :
    List.TFAE [
      Group.nilpotencyClass G = c,
      (∀ k < c, lowerCentralSeries (⊤ : Subgroup G) (k + 1) <
        lowerCentralSeries (⊤ : Subgroup G) k) ∧
        lowerCentralSeries (⊤ : Subgroup G) c = ⊥,
      (∀ k < c, upperCentralSeries G k < upperCentralSeries G (k + 1)) ∧
        upperCentralSeries G c = ⊤
    ] := by
  tfae_have 1 ↔ 2 := nilpotencyClass_eq_iff_lowerCentralSeries c
  tfae_have 1 ↔ 3 := nilpotencyClass_eq_iff_upperCentralSeries c
  tfae_finish

/-- Unconditional TFAE characterization of "$G$ is nilpotent of class $c$" without an a priori
`[Group.IsNilpotent G]` assumption. -/
theorem isNilpotent_and_nilpotencyClass_eq_tfae (c : ℕ) :
    List.TFAE [
      Group.IsNilpotent G ∧ Group.nilpotencyClass G = c,
      (∀ k < c, lowerCentralSeries (⊤ : Subgroup G) (k + 1) <
        lowerCentralSeries (⊤ : Subgroup G) k) ∧
        lowerCentralSeries (⊤ : Subgroup G) c = ⊥,
      (∀ k < c, upperCentralSeries G k < upperCentralSeries G (k + 1)) ∧
        upperCentralSeries G c = ⊤
    ] := by
  tfae_have 1 → 2 := fun ⟨hnil, hc⟩ ↦
    (@nilpotencyClass_eq_iff_lowerCentralSeries G _ hnil c).mp hc
  tfae_have 2 → 3 := fun ⟨hstrict, hbot⟩ ↦ by
    have htop : upperCentralSeries G c = ⊤ :=
      Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mp hbot
    have hnil : Group.IsNilpotent G := ⟨c, htop⟩
    exact (@nilpotencyClass_eq_iff_upperCentralSeries G _ hnil c).mp
      ((@nilpotencyClass_eq_iff_lowerCentralSeries G _ hnil c).mpr ⟨hstrict, hbot⟩)
  tfae_have 3 → 1 := fun ⟨hstrict, htop⟩ ↦ by
    have hnil : Group.IsNilpotent G := ⟨c, htop⟩
    exact ⟨hnil, (@nilpotencyClass_eq_iff_upperCentralSeries G _ hnil c).mpr ⟨hstrict, htop⟩⟩
  tfae_finish

/-- A group is nilpotent of class $0$ if and only if it is trivial (`Subsingleton G`). -/
theorem isNilpotent_and_nilpotencyClass_eq_zero_iff :
    (Group.IsNilpotent G ∧ Group.nilpotencyClass G = 0) ↔ Subsingleton G := by
  have htfae : (Group.IsNilpotent G ∧ Group.nilpotencyClass G = 0) ↔
      ((∀ k < 0, upperCentralSeries G k < upperCentralSeries G (k + 1)) ∧
        upperCentralSeries G 0 = ⊤) :=
    (isNilpotent_and_nilpotencyClass_eq_tfae (G := G) 0).out 1 3
  rw [htfae]
  simp only [not_lt_zero, IsEmpty.forall_iff, implies_true, true_and,
    Subgroup.upperCentralSeries_zero]
  exact ⟨fun hbot ↦ ⟨fun a b ↦ by
      have ha : a = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top a)
      have hb : b = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top b)
      exact ha.trans hb.symm⟩,
    fun _ ↦ eq_top_iff.mpr fun g _ ↦ Subgroup.mem_bot.mpr (Subsingleton.elim g 1)⟩

/-- A group is nilpotent of class $1$ if and only if it is a nontrivial commutative group. -/
theorem isNilpotent_and_nilpotencyClass_eq_one_iff :
    (Group.IsNilpotent G ∧ Group.nilpotencyClass G = 1) ↔
      Nontrivial G ∧ IsMulCommutative G := by
  have htfae : (Group.IsNilpotent G ∧ Group.nilpotencyClass G = 1) ↔
      ((∀ k < 1, upperCentralSeries G k < upperCentralSeries G (k + 1)) ∧
        upperCentralSeries G 1 = ⊤) :=
    (isNilpotent_and_nilpotencyClass_eq_tfae (G := G) 1).out 1 3
  rw [htfae]
  constructor
  · rintro ⟨hstrict, htop⟩
    have hlt := hstrict 0 Nat.zero_lt_one
    rw [Subgroup.upperCentralSeries_zero, htop] at hlt
    have hnt : Nontrivial G := by
      rw [← not_subsingleton_iff_nontrivial]
      intro hsub
      exact hlt.ne (eq_top_iff.mpr fun g _ ↦ Subgroup.mem_bot.mpr (Subsingleton.elim g 1))
    have hcent : Subgroup.center G = ⊤ := by
      rwa [Subgroup.upperCentralSeries_one] at htop
    refine ⟨hnt, ⟨⟨fun a b ↦ ?_⟩⟩⟩
    exact Subgroup.mem_center_iff.mp (hcent ▸ Subgroup.mem_top b) a
  · rintro ⟨hnt, hcomm⟩
    have hcent : Subgroup.center G = ⊤ :=
      eq_top_iff.mpr fun b _ ↦ Subgroup.mem_center_iff.mpr fun a ↦ hcomm.1.1 a b
    refine ⟨fun k hk ↦ ?_, by rwa [Subgroup.upperCentralSeries_one]⟩
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    rw [Subgroup.upperCentralSeries_zero, Subgroup.upperCentralSeries_one, hcent]
    exact bot_lt_iff_ne_bot.mpr fun hbot ↦ (not_subsingleton_iff_nontrivial.mpr hnt)
      ⟨fun a b ↦ (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top a)).trans
        (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top b)).symm⟩

/-- Characteristicity and structural properties of the upper central, lower central, and derived
series of a group $G$. -/
theorem central_and_derived_series_basics (k : ℕ) (H : Subgroup G) :
    (upperCentralSeries G k).Characteristic ∧
      (lowerCentralSeries (⊤ : Subgroup G) k).Characteristic ∧
      ((lowerCentralSeries (⊤ : Subgroup G) k).map
          (QuotientGroup.mk' (lowerCentralSeries (⊤ : Subgroup G) (k + 1))) ≤
        Subgroup.center (G ⧸ lowerCentralSeries (⊤ : Subgroup G) (k + 1))) ∧
      (lowerCentralSeries (⊤ : Subgroup H) k).map H.subtype ≤
        lowerCentralSeries (⊤ : Subgroup G) k ∧
      (Subgroup.derivedSeries G k).Characteristic ∧
      IsMulCommutative (Subgroup.derivedSeries G k ⧸
        (Subgroup.derivedSeries G (k + 1)).subgroupOf (Subgroup.derivedSeries G k)) ∧
      (Group.IsSolvable G ↔ ∃ n : ℕ, Subgroup.derivedSeries G n = ⊥) := by
  have hchar_comm : ∀ {A B : Subgroup G}, A.Characteristic → B.Characteristic →
      (⁅A, B⁆).Characteristic := fun {A B} hA hB ↦ ⟨fun ϕ ↦ by
    have hsub : ∀ ψ : MulAut G, ⁅A, B⁆ ≤ (⁅A, B⁆).comap ψ.toMonoidHom := fun ψ ↦
      Subgroup.commutator_le.mpr fun a ha b hb ↦ by
        rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, map_commutatorElement]
        exact Subgroup.commutator_mem_commutator
          (Subgroup.mem_comap.mp ((hA.fixed ψ).symm.le ha))
          (Subgroup.mem_comap.mp ((hB.fixed ψ).symm.le hb))
    refine le_antisymm (fun x hx ↦ ?_) (hsub ϕ)
    have h1 := hsub ϕ.symm (Subgroup.mem_comap.mp hx)
    rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] at h1
    exact h1⟩
  have hchar_ucs : ∀ m : ℕ, (upperCentralSeries G m).Characteristic := by
    intro m
    induction m with
    | zero =>
      rw [Subgroup.upperCentralSeries_zero]
      exact Subgroup.botCharacteristic
    | succ m ih =>
      refine ⟨fun ϕ ↦ ?_⟩
      ext x
      rw [Subgroup.mem_comap, Subgroup.mem_upperCentralSeries_succ_iff,
        Subgroup.mem_upperCentralSeries_succ_iff]
      refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
      · have heq : ⁅ϕ.toMonoidHom x, ϕ y⁆ = ϕ.toMonoidHom ⁅x, y⁆ := by
          rw [MulEquiv.coe_toMonoidHom, map_commutatorElement]
        exact (ih.fixed ϕ).le (Subgroup.mem_comap.mpr (heq ▸ h (ϕ y)))
      · have h1 := Subgroup.mem_comap.mp ((ih.fixed ϕ).symm.le (h (ϕ.symm y)))
        simpa only [MulEquiv.coe_toMonoidHom, map_commutatorElement,
          MulEquiv.apply_symm_apply] using h1
  have hchar_lcs : ∀ m : ℕ, (lowerCentralSeries (⊤ : Subgroup G) m).Characteristic := by
    intro m
    induction m with
    | zero =>
      rw [Subgroup.lowerCentralSeries_zero]
      exact Subgroup.topCharacteristic
    | succ m ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      exact hchar_comm ih Subgroup.topCharacteristic
  have hchar_der : ∀ m : ℕ, (Subgroup.derivedSeries G m).Characteristic := by
    intro m
    induction m with
    | zero =>
      rw [Subgroup.derivedSeries_zero]
      exact Subgroup.topCharacteristic
    | succ m ih =>
      rw [Subgroup.derivedSeries_succ]
      exact hchar_comm ih ih
  have hlcs_mono : ∀ m : ℕ, (lowerCentralSeries (⊤ : Subgroup H) m).map H.subtype ≤
      lowerCentralSeries (⊤ : Subgroup G) m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
        Subgroup.map_commutator]
      exact Subgroup.commutator_mono ih le_top
  refine ⟨hchar_ucs k, hchar_lcs k, ?_, hlcs_mono k, hchar_der k, ?_,
    ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn⟩, fun ⟨n, hn⟩ ↦ ⟨n, hn⟩⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine Subgroup.mem_center_iff.mpr fun q ↦ ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ q
    refine (commutatorElement_eq_one_iff_mul_comm.mp ?_).symm
    rw [← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top g)
  · refine ⟨⟨fun u v ↦ ?_⟩⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ u
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ v
    refine commutatorElement_eq_one_iff_mul_comm.mp ?_
    rw [← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.mem_subgroupOf, Subgroup.derivedSeries_succ]
    change ⁅(a : G), (b : G)⁆ ∈ ⁅Subgroup.derivedSeries G k, Subgroup.derivedSeries G k⁆
    exact Subgroup.commutator_mem_commutator a.2 b.2

end NilpotentSeries

section TheoremNIL

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- A $p$-group $G$ of order $p^m \ge p^2$ is nilpotent of class at most $m - 1$. -/
theorem nilpotent_pgroup_class_le {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card G = p ^ m) :
    Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ m - 1 := by
  have hp : p.Prime := Fact.out
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero m hp.ne_zero)
  exact ⟨(IsPGroup.of_card hcard).isNilpotent,
    IsPGroup.nilpotencyClass_le_pred_of_natCard_eq_pow hm hcard⟩

/-- If a $p$-group $G$ of order $p^m \ge p^2$ has nilpotency class $c$, then
$|G : Z_{c-1}(G)| \ge p^2$. -/
theorem nilpotent_pgroup_index_upperCentralSeries_pred {m : ℕ} (hm : 2 ≤ m)
    (hcard : Nat.card G = p ^ m) :
    p ^ 2 ≤ (upperCentralSeries G (Group.nilpotencyClass G - 1)).index := by
  have hp : p.Prime := Fact.out
  have hP : IsPGroup p G := IsPGroup.of_card hcard
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero m hp.ne_zero)
  have : Group.IsNilpotent G := hP.isNilpotent
  have hnt : Nontrivial G :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; exact Nat.one_lt_pow (by omega) hp.one_lt)
  have hcl_pos : 0 < Group.nilpotencyClass G := by
    rw [Group.nilpotencyClass_eq_quotient_center_add_one]
    exact Nat.succ_pos _
  set c := Group.nilpotencyClass G
  have hcl_ge : 1 ≤ c := hcl_pos
  obtain ⟨k, hk⟩ := (hP.to_quotient (upperCentralSeries G (c - 1))).exists_card_eq
  rw [Subgroup.index_eq_card, hk]
  rcases eq_or_lt_of_le hcl_ge with hc1 | hc2
  · have hc0 : c - 1 = 0 := by omega
    rw [hc0, Subgroup.upperCentralSeries_zero,
      Nat.card_congr QuotientGroup.quotientBot.toEquiv, hcard] at hk
    have hkm : k = m := Nat.pow_right_injective hp.two_le hk.symm
    rw [hkm]
    exact Nat.pow_le_pow_right hp.pos hm
  · have hlt' := ((nilpotencyClass_eq_iff_upperCentralSeries c).mp rfl).1 (c - 1) (by omega)
    have hlt : upperCentralSeries G (c - 1) < upperCentralSeries G c := by
      rwa [Nat.sub_add_cancel hcl_ge] at hlt'
    have hne_top : upperCentralSeries G (c - 1) ≠ ⊤ := ne_top_of_lt hlt
    have hk_ne_zero : k ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hk
      have : Subsingleton (G ⧸ upperCentralSeries G (c - 1)) :=
        Finite.card_le_one_iff_subsingleton.mp hk.le
      refine hne_top (eq_top_iff.mpr fun x _ ↦ ?_)
      exact (QuotientGroup.eq_one_iff x).mp
        (Subsingleton.elim (x : G ⧸ upperCentralSeries G (c - 1)) 1)
    have hk_ne_one : k ≠ 1 := by
      rintro rfl
      rw [pow_one] at hk
      have hcyc : IsCyclic (G ⧸ upperCentralSeries G (c - 1)) := isCyclic_of_prime_card hk
      obtain ⟨y, hy⟩ := IsCyclic.exists_generator (α := G ⧸ upperCentralSeries G (c - 1))
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (upperCentralSeries G (c - 1)) y
      have hstep_eq : upperCentralSeries G (c - 1) =
          Subgroup.upperCentralSeriesStep (upperCentralSeries G (c - 2)) := by
        rw [show c - 1 = (c - 2) + 1 by omega]
        rfl
      have hrel : upperCentralSeries G (c - 1) =
          (Subgroup.center (G ⧸ upperCentralSeries G (c - 2))).comap
            (QuotientGroup.mk' (upperCentralSeries G (c - 2))) := by
        rw [hstep_eq, Subgroup.upperCentralSeriesStep_eq_comap_center]
      let q₁ := QuotientGroup.mk' (upperCentralSeries G (c - 1))
      let q₂ := QuotientGroup.mk' (upperCentralSeries G (c - 2))
      have hdecom : ∀ a : G, ∃ (z : G ⧸ upperCentralSeries G (c - 2)) (m : ℤ),
          z ∈ Subgroup.center (G ⧸ upperCentralSeries G (c - 2)) ∧
          q₂ a = z * (q₂ g) ^ m := by
        intro a
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hy (q₁ a))
        have hmem1 : g ^ m * a⁻¹ ∈ upperCentralSeries G (c - 1) := by
          rw [← QuotientGroup.eq_one_iff]
          change q₁ (g ^ m * a⁻¹) = 1
          rw [map_mul, map_inv, map_zpow, hg, hm.symm]
          exact mul_inv_cancel _
        have hmem2 : (g ^ m * a⁻¹)⁻¹ ∈ upperCentralSeries G (c - 1) := inv_mem hmem1
        have hmem_cent :
            q₂ (a * (g ^ m)⁻¹) ∈ Subgroup.center (G ⧸ upperCentralSeries G (c - 2)) := by
          rw [← Subgroup.mem_comap, ← hrel]
          simpa [mul_inv_rev, inv_inv] using hmem2
        refine ⟨q₂ (a * (g ^ m)⁻¹), m, hmem_cent, ?_⟩
        rw [map_mul, map_inv, map_zpow, inv_mul_cancel_right]
      have hcomm_prev : IsMulCommutative (G ⧸ upperCentralSeries G (c - 2)) := by
        refine ⟨⟨fun u v ↦ ?_⟩⟩
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ u
        obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ v
        obtain ⟨z₁, m₁, hz₁, ha⟩ := hdecom a
        obtain ⟨z₂, m₂, hz₂, hb⟩ := hdecom b
        rw [ha, hb]
        have h1 : (q₂ g) ^ m₁ * z₂ = z₂ * (q₂ g) ^ m₁ :=
          Subgroup.mem_center_iff.mp hz₂ ((q₂ g) ^ m₁)
        have h2 : (q₂ g) ^ m₂ * z₁ = z₁ * (q₂ g) ^ m₂ :=
          Subgroup.mem_center_iff.mp hz₁ ((q₂ g) ^ m₂)
        have h3 : z₁ * z₂ = z₂ * z₁ := (Subgroup.mem_center_iff.mp hz₁ z₂).symm
        have h4 : (q₂ g) ^ m₁ * (q₂ g) ^ m₂ = (q₂ g) ^ m₂ * (q₂ g) ^ m₁ :=
          Commute.zpow_zpow_self (q₂ g) m₁ m₂
        calc z₁ * (q₂ g) ^ m₁ * (z₂ * (q₂ g) ^ m₂)
            = (z₁ * z₂) * ((q₂ g) ^ m₁ * (q₂ g) ^ m₂) := by
                rw [mul_assoc z₁, ← mul_assoc ((q₂ g) ^ m₁) z₂, h1]; simp only [mul_assoc]
          _ = (z₂ * z₁) * ((q₂ g) ^ m₂ * (q₂ g) ^ m₁) := by rw [h3, h4]
          _ = z₂ * (q₂ g) ^ m₂ * (z₁ * (q₂ g) ^ m₁) := by
                rw [mul_assoc z₂ z₁, ← mul_assoc z₁, ← h2]; simp only [mul_assoc]
      have htop_prev : upperCentralSeries G (c - 1) = ⊤ := by
        rw [hrel]
        refine eq_top_iff.mpr fun x _ ↦ Subgroup.mem_comap.mpr ?_
        exact Subgroup.mem_center_iff.mpr fun w ↦ hcomm_prev.1.1 w (q₂ x)
      exact hne_top htop_prev
    exact Nat.pow_le_pow_right hp.pos (by omega)

/-- In a $p$-group $G$ of order $p^m$, every maximal subgroup is normal and of index $p$. -/
theorem nilpotent_pgroup_coatom_normal_and_index {m : ℕ} (hcard : Nat.card G = p ^ m)
    {M : Subgroup G} (hM : IsCoatom M) : M.Normal ∧ M.index = p := by
  have hp : p.Prime := Fact.out
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero m hp.ne_zero)
  have hP : IsPGroup p G := IsPGroup.of_card hcard
  have : Group.IsNilpotent G := hP.isNilpotent
  exact hP.normal_and_index_eq_prime_of_isCoatom hM

/-- In a $p$-group $G$ of order $p^m \ge p^2$, $|G : [G, G]| \ge p^2$. -/
theorem nilpotent_pgroup_index_commutator {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card G = p ^ m) :
    p ^ 2 ≤ (commutator G).index := by
  have hp : p.Prime := Fact.out
  have hP : IsPGroup p G := IsPGroup.of_card hcard
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero m hp.ne_zero)
  by_cases hcomm : IsMulCommutative G
  · have hbot : commutator G = ⊥ :=
      le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id G))
    rw [hbot, Subgroup.index_bot, hcard]
    exact Nat.pow_le_pow_right hp.pos hm
  · obtain ⟨k, hk⟩ := (hP.to_quotient (commutator G)).exists_card_eq
    rw [Subgroup.index_eq_card, hk]
    have hnot_cyc : ¬ IsCyclic G := fun hcyc ↦ hcomm hcyc.isMulCommutative
    have hfrat_gt : p < (frattini G).index := by
      have := mt hP.isCyclic_iff_index_frattini_le.mpr hnot_cyc
      omega
    have hdiv : (frattini G).index ∣ (commutator G).index :=
      Subgroup.index_dvd_of_le hP.commutator_le_frattini
    rw [Subgroup.index_eq_card (commutator G), hk] at hdiv
    have hge : p < p ^ k := lt_of_lt_of_le hfrat_gt (Nat.le_of_dvd (pow_pos hp.pos k) hdiv)
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k ≤ 1 := by omega
      have hpow : p ^ k ≤ p := by
        calc p ^ k ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos hk1
          _ = p := pow_one p
      omega
    exact Nat.pow_le_pow_right hp.pos hk2

/-- For a $p$-group $G$ of order $p^m \ge p^2$, $G$ is nilpotent of class $\le m - 1$,
$|G : Z_{c-1}(G)| \ge p^2$, every maximal subgroup is normal of index $p$, and
$|G : [G, G]| \ge p^2$. -/
theorem nilpotent_pgroup_properties {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card G = p ^ m) :
    Group.IsNilpotent G ∧
      Group.nilpotencyClass G ≤ m - 1 ∧
      p ^ 2 ≤ (upperCentralSeries G (Group.nilpotencyClass G - 1)).index ∧
      (∀ M : Subgroup G, IsCoatom M → M.Normal ∧ M.index = p) ∧
      p ^ 2 ≤ (commutator G).index :=
  ⟨(nilpotent_pgroup_class_le hm hcard).1,
    (nilpotent_pgroup_class_le hm hcard).2,
    nilpotent_pgroup_index_upperCentralSeries_pred hm hcard,
    fun _ hM ↦ nilpotent_pgroup_coatom_normal_and_index hcard hM,
    nilpotent_pgroup_index_commutator hm hcard⟩

/-- If $N \trianglelefteq G$ is a normal subgroup of index $p^i \ge p^2$, then
$\gamma_{i-1}(G) \le N$. -/
theorem lowerCentralSeries_le_of_normal_index_eq_pow {N : Subgroup G} [N.Normal] {i : ℕ}
    (hi : 2 ≤ i) (hidx : N.index = p ^ i) :
    lowerCentralSeries (⊤ : Subgroup G) (i - 1) ≤ N := by
  have hqcard : Nat.card (G ⧸ N) = p ^ i := N.index_eq_card.symm.trans hidx
  obtain ⟨_, hcl⟩ := nilpotent_pgroup_class_le (p := p) (G := G ⧸ N) hi hqcard
  have hbot : lowerCentralSeries (⊤ : Subgroup (G ⧸ N)) (i - 1) = ⊥ :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hcl
  let q := QuotientGroup.mk' N
  have hmap : (lowerCentralSeries (⊤ : Subgroup G) (i - 1)).map q = ⊥ := by
    rw [Subgroup.map_lowerCentralSeries,
      Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective N), hbot]
  rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hmap

end TheoremNIL

section AutomorphismAndIndexHelpers

variable {p : ℕ} [Fact p.Prime]

/-- For any group $A$ of order $p^2$ ($p$ prime), $p^2 \nmid |\mathrm{Aut}(A)|$. -/
theorem not_prime_sq_dvd_natCard_mulAut_of_card_eq_prime_sq {A : Type*} [Group A]
    (hcard : Nat.card A = p ^ 2) : ¬ p ^ 2 ∣ Nat.card (MulAut A) := by
  have hp : p.Prime := Fact.out
  have hP : IsPGroup p A := IsPGroup.of_card hcard
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 2 hp.ne_zero)
  have : IsMulCommutative A := IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard
  have hdvd := hP.natCard_mulAut_dvd
  have hrank_le : Group.rank A ≤ 2 := by
    have hpow : p ^ Group.rank A ≤ p ^ 2 := by
      calc p ^ Group.rank A = (frattini A).index := hP.index_frattini_eq_pow_rank.symm
        _ ≤ Nat.card A := Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card (frattini A))
        _ = p ^ 2 := hcard
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow
  have hrank_pos : 0 < Group.rank A := by
    have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp
      (by rw [hcard]; exact Nat.one_lt_pow (by decide) hp.one_lt)
    exact Group.rank_pos A
  interval_cases hr : Group.rank A
  · have hfrat_card : Nat.card (frattini A) = p := by
      have hmul := (frattini A).card_mul_index
      rw [hP.index_frattini_eq_pow_rank, hr, pow_one, hcard,
        show p ^ 2 = p * p by ring] at hmul
      exact Nat.eq_of_mul_eq_mul_right hp.pos hmul
    rw [hfrat_card, pow_one, Matrix.card_GL_field,
      show (∏ i : Fin 1, (Fintype.card (ZMod p) ^ 1 - Fintype.card (ZMod p) ^ (i : ℕ))) =
        p - 1 by simp] at hdvd
    intro h2
    have hdvd' : p ^ 2 ∣ p * (p - 1) := dvd_trans h2 hdvd
    rw [sq] at hdvd'
    have hp_dvd : p ∣ p - 1 := (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd'
    have hp_le : p ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hp_dvd
    have hp_gt : 1 < p := hp.one_lt
    omega
  · have hfrat_card : Nat.card (frattini A) = 1 := by
      have hmul := (frattini A).card_mul_index
      rw [hP.index_frattini_eq_pow_rank, hr, hcard] at hmul
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (hmul.trans (one_mul _).symm)
    rw [hfrat_card, one_pow, one_mul, Matrix.card_GL_field,
      show (∏ i : Fin 2, (Fintype.card (ZMod p) ^ 2 - Fintype.card (ZMod p) ^ (i : ℕ))) =
        (p ^ 2 - 1) * (p ^ 2 - p) by simp [Fin.prod_univ_two]] at hdvd
    intro h2
    have hdvd' : p ^ 2 ∣ (p ^ 2 - 1) * (p ^ 2 - p) := dvd_trans h2 hdvd
    have hcop : Nat.Coprime (p ^ 2) (p ^ 2 - 1) := by
      refine (Nat.coprime_self_sub_right (Nat.one_le_pow 2 p hp.pos)).mpr ?_
      exact Nat.coprime_one_right _
    have hp2_dvd : p ^ 2 ∣ p ^ 2 - p := hcop.dvd_of_dvd_mul_left hdvd'
    have hsub : p ^ 2 - p = p * (p - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, sq]
    rw [hsub, sq] at hp2_dvd
    have hp_dvd : p ∣ p - 1 := (mul_dvd_mul_iff_left hp.ne_zero).mp hp2_dvd
    have hp_le : p ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hp_dvd
    have hp_gt : 1 < p := hp.one_lt
    omega

/-- For any nonabelian group $B$ of order $p^3$ ($p$ prime), $p^4 \nmid |\mathrm{Aut}(B)|$. -/
theorem not_prime_pow_four_dvd_natCard_mulAut_of_card_eq_prime_cube {B : Type*} [Group B]
    (hcard : Nat.card B = p ^ 3) (hnonab : ¬ IsMulCommutative B) :
    ¬ p ^ 4 ∣ Nat.card (MulAut B) := by
  have hp : p.Prime := Fact.out
  have hmax : IsMaximalClassPGroup p B :=
    (isMaximalClassPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube hcard).mpr hnonab
  have : Finite B := hmax.finite
  have hP : IsPGroup p B := hmax.isPGroup
  have hdvd := hP.natCard_mulAut_dvd
  rw [hmax.rank_eq_two', hmax.frattini_eq_commutator, hmax.natCard_commutator hcard,
    show 3 - 2 = 1 by rfl, pow_one, Matrix.card_GL_field,
    show (∏ i : Fin 2, (Fintype.card (ZMod p) ^ 2 - Fintype.card (ZMod p) ^ (i : ℕ))) =
      (p ^ 2 - 1) * (p ^ 2 - p) by simp [Fin.prod_univ_two]] at hdvd
  intro h4
  have hdvd' : p ^ 4 ∣ p ^ 2 * ((p ^ 2 - 1) * (p ^ 2 - p)) := dvd_trans h4 hdvd
  rw [show p ^ 4 = p ^ 2 * p ^ 2 by ring] at hdvd'
  have hp2_dvd : p ^ 2 ∣ (p ^ 2 - 1) * (p ^ 2 - p) :=
    (mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)).mp hdvd'
  have hcop : Nat.Coprime (p ^ 2) (p ^ 2 - 1) := by
    refine (Nat.coprime_self_sub_right (Nat.one_le_pow 2 p hp.pos)).mpr ?_
    exact Nat.coprime_one_right _
  have hp2_dvd2 : p ^ 2 ∣ p ^ 2 - p := hcop.dvd_of_dvd_mul_left hp2_dvd
  have hsub : p ^ 2 - p = p * (p - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, sq]
  rw [hsub, sq] at hp2_dvd2
  have hp_dvd : p ∣ p - 1 := (mul_dvd_mul_iff_left hp.ne_zero).mp hp2_dvd2
  have hp_le : p ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hp_dvd
  have hp_gt : 1 < p := hp.one_lt
  omega

/-- **Berkovich Lemma 1.1**: if a nonabelian finite $p$-group $G$ has an abelian subgroup $A$ of
index $p$, then $|G| = p \cdot |G'| \cdot |Z(G)|$. -/
theorem natCard_eq_prime_mul_commutator_mul_center_of_abelian_index_prime {G : Type*} [Group G]
    [Finite G] (hP : IsPGroup p G) (hnonab : ¬ IsMulCommutative G) {A : Subgroup G}
    (hA_ab : IsMulCommutative A) (hA_idx : A.index = p) :
    Nat.card G = p * Nat.card (commutator G) * Nat.card (Subgroup.center G) := by
  classical
  have hp : p.Prime := Fact.out
  have : Group.IsNilpotent G := hP.isNilpotent
  have hA_coatom : IsCoatom A := Subgroup.isCoatom_of_index_prime (hA_idx ▸ hp)
  have hA_norm : A.Normal := (hP.normal_and_index_eq_prime_of_isCoatom hA_coatom).1
  have hA_ne_top : A ≠ ⊤ := hA_coatom.ne_top
  obtain ⟨x, hx_not⟩ : ∃ x : G, x ∉ A := by
    by_contra! hall
    exact hA_ne_top (eq_top_iff.mpr fun g _ ↦ hall g)
  have hA_sup_x : A ⊔ Subgroup.zpowers x = ⊤ := by
    refine hA_coatom.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦ ?_)
    exact hx_not (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
  have hZ_le_A : Subgroup.center G ≤ A := by
    by_contra hnot
    obtain ⟨z, hz_mem, hz_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    have hsup : A ⊔ Subgroup.zpowers z = ⊤ :=
      hA_coatom.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦
        hz_not (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers z)))
    refine hnonab ⟨⟨fun g₁ g₂ ↦ ?_⟩⟩
    have hg1 : g₁ ∈ A ⊔ Subgroup.zpowers z := hsup.symm ▸ Subgroup.mem_top g₁
    have hg2 : g₂ ∈ A ⊔ Subgroup.zpowers z := hsup.symm ▸ Subgroup.mem_top g₂
    rw [← SetLike.mem_coe, Subgroup.normal_mul] at hg1 hg2
    obtain ⟨a₁, ha₁, z₁, hz₁, rfl⟩ := Set.mem_mul.mp hg1
    obtain ⟨a₂, ha₂, z₂, hz₂, rfl⟩ := Set.mem_mul.mp hg2
    have hz1_cent : z₁ ∈ Subgroup.center G := Subgroup.zpowers_le.mpr hz_mem hz₁
    have hz2_cent : z₂ ∈ Subgroup.center G := Subgroup.zpowers_le.mpr hz_mem hz₂
    have ha12 : a₁ * a₂ = a₂ * a₁ := by
      simpa only [Subgroup.coe_mul] using congrArg Subtype.val
        (mul_comm' (⟨a₁, ha₁⟩ : A) (⟨a₂, ha₂⟩ : A))
    calc a₁ * z₁ * (a₂ * z₂) = a₁ * (z₁ * a₂) * z₂ := by group
      _ = a₁ * (a₂ * z₁) * z₂ := by rw [Subgroup.mem_center_iff.mp hz1_cent a₂]
      _ = (a₁ * a₂) * (z₁ * z₂) := by group
      _ = (a₂ * a₁) * (z₂ * z₁) := by rw [ha12, Subgroup.mem_center_iff.mp hz1_cent z₂]
      _ = a₂ * (a₁ * z₂) * z₁ := by group
      _ = a₂ * (z₂ * a₁) * z₁ := by rw [Subgroup.mem_center_iff.mp hz2_cent a₁]
      _ = a₂ * z₂ * (a₁ * z₁) := by group
  have hcomm_conj_mem : ∀ a ∈ A, ⁅a, x⁆ ∈ A := fun a ha ↦ by
    have heq : ⁅a, x⁆ = a * (x * a⁻¹ * x⁻¹) := by simp [commutatorElement_def, mul_assoc]
    rw [heq]
    exact mul_mem ha (hA_norm.conj_mem _ (inv_mem ha) x)
  let φ : A →* G :=
    { toFun := fun a ↦ ⁅(a : G), x⁆
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have hbx_mem : ⁅(b : G), x⁆ ∈ A := hcomm_conj_mem b b.2
        have hcomm_a_bx : (a : G) * ⁅(b : G), x⁆ = ⁅(b : G), x⁆ * (a : G) := by
          simpa only [Subgroup.coe_mul] using congrArg Subtype.val
            (mul_comm' a (⟨⁅(b : G), x⁆, hbx_mem⟩ : A))
        rw [Subgroup.coe_mul, commutatorElement_mul_left_eq_conj_mul]
        calc (a : G) * ⁅(b : G), x⁆ * (a : G)⁻¹ * ⁅(a : G), x⁆
            = (⁅(b : G), x⁆ * (a : G)) * (a : G)⁻¹ * ⁅(a : G), x⁆ := by rw [hcomm_a_bx]
          _ = ⁅(b : G), x⁆ * ⁅(a : G), x⁆ := by group
          _ = ⁅(a : G), x⁆ * ⁅(b : G), x⁆ := by
              have hax_mem : ⁅(a : G), x⁆ ∈ A := hcomm_conj_mem a a.2
              simpa only [Subgroup.coe_mul] using congrArg Subtype.val
                (mul_comm' (⟨⁅(b : G), x⁆, hbx_mem⟩ : A) (⟨⁅(a : G), x⁆, hax_mem⟩ : A)) }
  have hker : φ.ker = (Subgroup.center G).subgroupOf A := by
    ext a
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_center_iff]
    refine ⟨fun hax g ↦ ?_, fun hz ↦ ?_⟩
    · have hg : g ∈ A ⊔ Subgroup.zpowers x := hA_sup_x.symm ▸ Subgroup.mem_top g
      rw [← SetLike.mem_coe, Subgroup.normal_mul] at hg
      obtain ⟨b, hb, y, hy, rfl⟩ := Set.mem_mul.mp hg
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      have hcomm_a_b : b * (a : G) = (a : G) * b := by
        simpa only [Subgroup.coe_mul] using congrArg Subtype.val
          (mul_comm' (⟨b, hb⟩ : A) a)
      have hcomm_a_x : x * (a : G) = (a : G) * x :=
        (commutatorElement_eq_one_iff_mul_comm.mp hax).symm
      have hcomm_a_xk : x ^ k * (a : G) = (a : G) * x ^ k :=
        (Commute.zpow_left hcomm_a_x k)
      calc b * x ^ k * (a : G) = b * (x ^ k * (a : G)) := mul_assoc _ _ _
        _ = b * ((a : G) * x ^ k) := by rw [hcomm_a_xk]
        _ = (b * (a : G)) * x ^ k := (mul_assoc _ _ _).symm
        _ = ((a : G) * b) * x ^ k := by rw [hcomm_a_b]
        _ = (a : G) * (b * x ^ k) := mul_assoc _ _ _
    · exact commutatorElement_eq_one_iff_mul_comm.mpr (hz x).symm
  have hrange : φ.range = commutator G := by
    have hconj_comm : ∀ (k : ℤ) (a : A),
        x ^ k * ⁅(a : G), x⁆ * (x ^ k)⁻¹ =
          φ ⟨x ^ k * (a : G) * (x ^ k)⁻¹, hA_norm.conj_mem _ a.2 (x ^ k)⟩ := fun k a ↦ by
      have hmap := map_commutatorElement (MulAut.conj (x ^ k)) (a : G) x
      have hx_fix : MulAut.conj (x ^ k) x = x := by
        rw [MulAut.conj_apply, (Commute.self_zpow x k).symm.eq, mul_inv_cancel_right]
      rw [hx_fix, MulAut.conj_apply] at hmap
      exact hmap
    have hcomm_A_xk : ∀ (a : A) (k : ℤ), ⁅(a : G), x ^ k⁆ ∈ φ.range := fun a k ↦ by
      induction k using Int.induction_on with
      | zero => simp
      | succ m ih =>
        have hstep : ⁅(a : G), x ^ ((m : ℤ) + 1)⁆ =
            ⁅(a : G), x ^ (m : ℤ)⁆ * (x ^ (m : ℤ) * ⁅(a : G), x⁆ * (x ^ (m : ℤ))⁻¹) := by
          rw [zpow_add_one, commutatorElement_mul_right_eq_mul_conj]
          group
        rw [hstep, hconj_comm (m : ℤ) a]
        exact mul_mem ih ⟨_, rfl⟩
      | pred m ih =>
        have hstep : ⁅(a : G), x ^ (-(m : ℤ) - 1)⁆ =
            ⁅(a : G), x ^ (-(m : ℤ))⁆ *
              (x ^ (-(m : ℤ) - 1) * ⁅(a : G), x⁆ * (x ^ (-(m : ℤ) - 1))⁻¹)⁻¹ := by
          have heq := commutatorElement_mul_right_eq_mul_conj (a : G) (x ^ (-(m : ℤ) - 1)) x
          have hadd : x ^ (-(m : ℤ) - 1) * x = x ^ (-(m : ℤ)) := by
            rw [← zpow_add_one, sub_add_cancel]
          rw [hadd] at heq
          have heq' : ⁅(a : G), x ^ (-(m : ℤ))⁆ =
              ⁅(a : G), x ^ (-(m : ℤ) - 1)⁆ *
                (x ^ (-(m : ℤ) - 1) * ⁅(a : G), x⁆ * (x ^ (-(m : ℤ) - 1))⁻¹) := by
            rw [heq]; group
          exact eq_mul_inv_of_mul_eq heq'.symm
        rw [hstep, hconj_comm (-(m : ℤ) - 1) a]
        exact mul_mem ih (inv_mem ⟨_, rfl⟩)
    have hφ_le_A : ∀ a : A, φ a ∈ A := fun a ↦ hcomm_conj_mem a a.2
    have hφ_norm : φ.range.Normal := by
      refine ⟨fun y hy g ↦ ?_⟩
      obtain ⟨a, rfl⟩ := hy
      have hg : g ∈ A ⊔ Subgroup.zpowers x := hA_sup_x.symm ▸ Subgroup.mem_top g
      rw [← SetLike.mem_coe, Subgroup.normal_mul] at hg
      obtain ⟨b, hb, z, hz, rfl⟩ := Set.mem_mul.mp hg
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      have h1 : x ^ k * φ a * (x ^ k)⁻¹ ∈ φ.range := by
        change x ^ k * ⁅(a : G), x⁆ * (x ^ k)⁻¹ ∈ φ.range
        rw [hconj_comm k a]
        exact ⟨_, rfl⟩
      obtain ⟨c, hc⟩ := h1
      have hcomm_bφc : b * φ c * b⁻¹ = φ c := by
        have hbc : b * φ c = φ c * b := by
          simpa only [Subgroup.coe_mul] using congrArg Subtype.val
            (mul_comm' (⟨b, hb⟩ : A) ⟨φ c, hφ_le_A c⟩)
        rw [hbc, mul_inv_cancel_right]
      have heq : b * x ^ k * φ a * (b * x ^ k)⁻¹ = φ c := by
        calc b * x ^ k * φ a * (b * x ^ k)⁻¹
            = b * (x ^ k * φ a * (x ^ k)⁻¹) * b⁻¹ := by group
          _ = b * φ c * b⁻¹ := by rw [hc]
          _ = φ c := hcomm_bφc
      exact heq ▸ ⟨c, rfl⟩
    have : φ.range.Normal := hφ_norm
    refine le_antisymm ?_ ?_
    · rintro _ ⟨a, rfl⟩
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top (a : G)) (Subgroup.mem_top x)
    · rw [_root_.commutator_def, Subgroup.commutator_le]
      intro g₁ _ g₂ _
      have hg1 : g₁ ∈ A ⊔ Subgroup.zpowers x := hA_sup_x.symm ▸ Subgroup.mem_top g₁
      have hg2 : g₂ ∈ A ⊔ Subgroup.zpowers x := hA_sup_x.symm ▸ Subgroup.mem_top g₂
      rw [← SetLike.mem_coe, Subgroup.normal_mul] at hg1 hg2
      obtain ⟨a₁, ha₁, y₁, hy₁, rfl⟩ := Set.mem_mul.mp hg1
      obtain ⟨a₂, ha₂, y₂, hy₂, rfl⟩ := Set.mem_mul.mp hg2
      obtain ⟨k₁, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy₁
      obtain ⟨k₂, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy₂
      have hcomm_a12 : a₁ * a₂ = a₂ * a₁ := by
        simpa only [Subgroup.coe_mul] using congrArg Subtype.val
          (mul_comm' (⟨a₁, ha₁⟩ : A) (⟨a₂, ha₂⟩ : A))
      have hcomm_x12 : x ^ k₁ * x ^ k₂ = x ^ k₂ * x ^ k₁ := Commute.zpow_zpow_self x k₁ k₂
      let q := QuotientGroup.mk' φ.range
      have hq_comm_ax : ∀ (a : A) (k : ℤ), q ((a : G) * x ^ k) = q (x ^ k * (a : G)) :=
        fun a k ↦ by
          change QuotientGroup.mk _ = QuotientGroup.mk _
          rw [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv, mul_inv_rev, ← mul_assoc,
            ← commutatorElement_def]
          exact hcomm_A_xk a k
      have hax12 : q (x ^ k₁) * q a₂ = q a₂ * q (x ^ k₁) := by
        rw [← map_mul q, ← map_mul q]
        exact (hq_comm_ax ⟨a₂, ha₂⟩ k₁).symm
      have hax21 : q (x ^ k₂) * q a₁ = q a₁ * q (x ^ k₂) := by
        rw [← map_mul q, ← map_mul q]
        exact (hq_comm_ax ⟨a₁, ha₁⟩ k₂).symm
      have hq_a12 : q a₁ * q a₂ = q a₂ * q a₁ := by rw [← map_mul q, hcomm_a12, map_mul q]
      have hq_x12 : q (x ^ k₁) * q (x ^ k₂) = q (x ^ k₂) * q (x ^ k₁) := by
        rw [← map_mul q, hcomm_x12, map_mul q]
      have hq_comm : q (a₁ * x ^ k₁) * q (a₂ * x ^ k₂) = q (a₂ * x ^ k₂) * q (a₁ * x ^ k₁) := by
        rw [map_mul q a₁, map_mul q a₂]
        calc q a₁ * q (x ^ k₁) * (q a₂ * q (x ^ k₂))
            = q a₁ * (q (x ^ k₁) * q a₂) * q (x ^ k₂) := by group
          _ = (q a₁ * q a₂) * (q (x ^ k₁) * q (x ^ k₂)) := by rw [hax12]; group
          _ = (q a₂ * q a₁) * (q (x ^ k₂) * q (x ^ k₁)) := by rw [hq_a12, hq_x12]
          _ = q a₂ * (q a₁ * q (x ^ k₂)) * q (x ^ k₁) := by group
          _ = q a₂ * q (x ^ k₂) * (q a₁ * q (x ^ k₁)) := by rw [← hax21]; group
      rw [← QuotientGroup.eq_one_iff]
      change q ⁅a₁ * x ^ k₁, a₂ * x ^ k₂⁆ = 1
      rw [commutatorElement_def, map_mul q, map_mul q, map_mul q, map_inv q, map_inv q, hq_comm]
      group
  have hcard_range : Nat.card φ.range = Nat.card (commutator G) := by rw [hrange]
  have hcard_ker : Nat.card φ.ker = Nat.card (Subgroup.center G) := by
    rw [hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ_le_A).toEquiv]
  have hmul_A := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  have hquot_range := QuotientGroup.quotientKerEquivRange φ
  rw [Nat.card_congr hquot_range.toEquiv, hcard_range, hcard_ker] at hmul_A
  have hmul_G := A.card_mul_index
  rw [hA_idx, hmul_A] at hmul_G
  calc Nat.card G = Nat.card (commutator G) * Nat.card (Subgroup.center G) * p := hmul_G.symm
    _ = p * Nat.card (commutator G) * Nat.card (Subgroup.center G) := by ring

end AutomorphismAndIndexHelpers

end Papers.arxiv_2006_15737

end
