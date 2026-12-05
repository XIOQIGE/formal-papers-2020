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

import PaperLib.GroupTheory.PGroup.BlackburnPowerCommutator

/-!
# Fundamental Subgroup of a $p$-Group of Maximal Class

Formalizes Section 4 (*Fundamental subgroup of a $p$-group of maximal class*, lines 410–500) of
Noureddine Snanou, *On p-groups of maximal class* (`arXiv:2006.15737v2`): maximality of
$M_i = C_G(K_i(G) / K_{i+2}(G))$, quotient-centralizer characterization of $G_1$, isomorphism
invariance (Proposition 4.1) and characteristicity (Corollary 4.1), fundamental series $G_i$,
quotient and maximal-subgroup compatibility (Remark 4.1), maximal-subgroup partition (Lemma 4.2),
subgroup maximal-class dichotomy (Propositions 4.2–4.3), and exponent/element-order properties of
`Group.firstTwoStepCentralizer` (Proposition 4.4).

## Main declarations

* `firstTwoStepCentralizer_eq_comap_centralizer_quotient`,
  `map_firstTwoStepCentralizer_quotient_eq_centralizer`,
  `twoStepCentralizer_section_and_coatom`.
* `map_firstTwoStepCentralizer_le_of_mulEquiv`,
  `map_firstTwoStepCentralizer_eq_of_mulEquiv`,
  `firstTwoStepCentralizer_characteristic_of_maximalClass`,
  `not_isMaximalClassPGroup_firstTwoStepCentralizer`.
* `fundamentalSeries`, `fundamentalSeries_elementaryAbelian_and_indices`,
  `eq_fundamentalSeries_of_normal_index_eq_pow`, `fundamentalSeries_unique_normal_of_two_le`,
  `fundamentalSeries_eq_upperCentralSeries`.
* `firstTwoStepCentralizer_quotient_of_card_ge_pow_four`,
  `firstTwoStepCentralizer_coatom_eq_frattini_and_inf`, `CyclotomicThreeFive`,
  `counterexample_unguarded_coatom_dihedral_sixteen`,
  `counterexample_unguarded_coatom_cyclotomicThreeFive`.
* `maximalSubgroups_partition_of_prime_add_one_lt`,
  `le_firstTwoStepCentralizer_or_isMaximalClassPGroup_of_prime_sq_lt`,
  `isMaximalClassPGroup_of_pow_prime_lt_of_not_le_firstTwoStepCentralizer`,
  `isMaximalClassPGroup_of_pow_prime_lt_odd_inductive`.
* `mem_firstTwoStepCentralizer_of_prime_cube_le_orderOf`,
  `exponent_firstTwoStepCentralizer_eq_exponent`,
  `cyclotomicThreeFive_section_four_witness`, `dihedral_sixteen_exercise_witness`.

## Source correspondence

* `main.tex` (`arXiv:2006.15737v2`, Section 4, lines 410–500):
  * Lemma 4.1, definition of $G_1$, and main properties (1)–(3) of $G_i$ (lines 412–430):
    `twoStepCentralizer_section_and_coatom`,
    `firstTwoStepCentralizer_eq_comap_centralizer_quotient`,
    `map_firstTwoStepCentralizer_quotient_eq_centralizer`, `fundamentalSeries`,
    `fundamentalSeries_elementaryAbelian_and_indices`,
    `eq_fundamentalSeries_of_normal_index_eq_pow`, `fundamentalSeries_unique_normal_of_two_le`,
    `fundamentalSeries_eq_upperCentralSeries`.
  * Proposition 4.1 (lines 432–439): `map_firstTwoStepCentralizer_le_of_mulEquiv`,
    `map_firstTwoStepCentralizer_eq_of_mulEquiv`.
  * Corollary 4.1 (lines 441–446): `firstTwoStepCentralizer_characteristic_of_maximalClass`
    (with `not_isMaximalClassPGroup_firstTwoStepCentralizer` also proved here).
  * Remark 4.1(1)–(2) (lines 448–456):
    `firstTwoStepCentralizer_quotient_of_card_ge_pow_four`,
    `firstTwoStepCentralizer_coatom_eq_frattini_and_inf`, and sharpness witnesses at $M = G_1$.
  * Lemma 4.2 (Berkovich, Vol. 1, Theorem 9.6(e), lines 458–464):
    `maximalSubgroups_partition_of_prime_add_one_lt`.
  * Propositions 4.2–4.3 (lines 466–491):
    `isMaximalClassPGroup_of_pow_prime_lt_of_not_le_firstTwoStepCentralizer`,
    `isMaximalClassPGroup_of_pow_prime_lt_odd_inductive`,
    `le_firstTwoStepCentralizer_or_isMaximalClassPGroup_of_prime_sq_lt`.
  * Proposition 4.4 (Berkovich, Vol. 1, Exercise 9.28, lines 493–500):
    `exponent_firstTwoStepCentralizer_eq_exponent`,
    `mem_firstTwoStepCentralizer_of_prime_cube_le_orderOf`.

## Implementation notes

* **Remark 4.1(2) (`main.tex` lines 452–455)**: Requires $M$ to have maximal class
  (`IsMaximalClassPGroup p M`, matching lines 413 and 474–476); at $M = G_1$ when $G_1$ is
  abelian, $M_1 = M$ has index $p \ne p^2$ and $M_1 \ne \Phi(G)$
  (`counterexample_unguarded_coatom_dihedral_sixteen`,
  `counterexample_unguarded_coatom_cyclotomicThreeFive`).
  See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2006_15737

open Subgroup
open scoped commutatorElement

private def subgroupMulEquivOfEq {G : Type*} [Group G] {H K : Subgroup G}
    (h : H = K) : ↥H ≃* ↥K where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  map_mul' _ _ := rfl

/-- Preimage characterization of `Group.firstTwoStepCentralizer G` as the pullback of
$C_{G / \gamma_3(G)}(\gamma_1(G) / \gamma_3(G))$ along $G \twoheadrightarrow G / \gamma_3(G)$. -/
theorem firstTwoStepCentralizer_eq_comap_centralizer_quotient (G : Type*) [Group G] :
    Group.firstTwoStepCentralizer G =
      (Subgroup.centralizer (((⊤ : Subgroup G).lowerCentralSeries 1).map
        (QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries 3)) :
        Set (G ⧸ (⊤ : Subgroup G).lowerCentralSeries 3))).comap
        (QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries 3)) := by
  rw [Group.firstTwoStepCentralizer_def, ← Group.lcsTwoStepCentralizer_eq_twoStepCentralizer,
    Group.lcsTwoStepCentralizer_def, Subgroup.centralizerMod_def]

/-- Quotient characterization $G_1/\gamma_3(G) = C_{G/\gamma_3(G)}(\gamma_1(G)/\gamma_3(G))$. -/
theorem map_firstTwoStepCentralizer_quotient_eq_centralizer (G : Type*) [Group G] :
    (Group.firstTwoStepCentralizer G).map
        (QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries 3)) =
      Subgroup.centralizer (((⊤ : Subgroup G).lowerCentralSeries 1).map
        (QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries 3)) :
        Set (G ⧸ (⊤ : Subgroup G).lowerCentralSeries 3)) := by
  rw [firstTwoStepCentralizer_eq_comap_centralizer_quotient]
  exact Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) _

/-- In a maximal-class $p$-group $G$ of order $p^m$ ($m > 3$), for $2 \le i \le m - 2$ the section
$A = \gamma_{i-1}(G) / \gamma_{i+1}(G)$ in $G / \gamma_{i+1}(G)$ is normal, noncentral, and of
order $p^2$ ($p^2 \nmid |\mathrm{Aut}(A)|$), $G / M_i$ embeds into $\mathrm{Aut}(A)$, and
$M_i = \mathrm{twoStepCentralizer}(G, i - 1)$ is a maximal subgroup of index $p$. -/
theorem twoStepCentralizer_section_and_coatom {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsMaximalClassPGroup p G) {m : ℕ} (hcard : Nat.card G = p ^ m) (hm : 3 < m)
    {i : ℕ} (hi2 : 2 ≤ i) (him : i ≤ m - 2) :
    let K_i := (⊤ : Subgroup G).lowerCentralSeries (i - 1)
    let K_i2 := (⊤ : Subgroup G).lowerCentralSeries (i + 1)
    let A := K_i.map (QuotientGroup.mk' K_i2)
    let M_i := Group.twoStepCentralizer G (i - 1)
    A.Normal ∧ Nat.card ↥A = p ^ 2 ∧ ¬ A ≤ Subgroup.center (G ⧸ K_i2) ∧
      (∃ φ : (G ⧸ M_i) →* MulAut ↥A, Function.Injective φ) ∧ ¬ p ^ 2 ∣ Nat.card (MulAut ↥A) ∧
      IsCoatom M_i ∧ M_i.index = p := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  let K_i := (⊤ : Subgroup G).lowerCentralSeries (i - 1)
  let K_i2 := (⊤ : Subgroup G).lowerCentralSeries (i + 1)
  let π := QuotientGroup.mk' K_i2
  let A := K_i.map π
  have hA_norm : A.Normal := Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective _)
  have hle : K_i2 ≤ K_i := (⊤ : Subgroup G).lowerCentralSeries_antitone (by omega)
  have hA_card : Nat.card ↥A = p ^ 2 := by
    let φ := π.comp K_i.subtype
    have hker : φ.ker = K_i2.subgroupOf K_i := by ext ⟨x, _⟩; exact QuotientGroup.eq_one_iff x
    have hquo := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [show φ.range = A by ext q; simp [φ, A, π], hker] at hquo
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (K_i2.subgroupOf K_i)
    rw [hquo, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv,
      hG.natCard_lowerCentralSeries hcard (k := i - 1) (by omega) (by omega),
      hG.natCard_lowerCentralSeries hcard (k := i + 1) (by omega) (by omega),
      show m - 1 - (i - 1) = 2 + (m - 1 - (i + 1)) by omega, pow_add] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hmul.symm
  have hA_noncent : ¬ A ≤ Subgroup.center (G ⧸ K_i2) := fun hcent ↦
    hG.twoStepCentralizer_ne_top hcard (by omega) (k := i - 1) (by omega) (by omega) <|
      eq_top_iff.mpr fun g _ ↦ Group.mem_twoStepCentralizer_iff.mpr fun x hx ↦ by
        rw [show i - 1 + 2 = i + 1 by omega, ← QuotientGroup.eq_one_iff]
        change π ⁅x, g⁆ = 1; rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact (Subgroup.mem_center_iff.mp (hcent (Subgroup.mem_map_of_mem π hx)) (π g)).symm
  let ψ : G →* MulAut ↥A := (MulAut.conjNormal (G := G ⧸ K_i2) (H := A)).comp π
  have hkerψ : ψ.ker = Group.twoStepCentralizer G (i - 1) := by
    ext g; rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.ext_iff,
      ← Group.lcsTwoStepCentralizer_eq_twoStepCentralizer, Group.lcsTwoStepCentralizer_def,
      show i - 1 + 2 = i + 1 by omega, Subgroup.centralizerMod_def, Subgroup.mem_comap,
      Subgroup.mem_centralizer_iff]
    refine ⟨fun h a ha ↦ ?_, fun h ⟨a, ha⟩ ↦ Subtype.ext ?_⟩
    · have h1 := congrArg (fun u : ↥A ↦ (u : G ⧸ K_i2)) (h ⟨a, ha⟩)
      simp only [MulAut.conjNormal_apply, MulAut.one_apply] at h1
      exact eq_mul_inv_iff_mul_eq.mp h1.symm
    · simp only [MulAut.conjNormal_apply, MulAut.one_apply]
      exact mul_inv_eq_iff_eq_mul.mpr (h a ha).symm
  have hMi_idx := hG.index_twoStepCentralizer hcard (by omega) (k := i - 1) (by omega) (by omega)
  refine ⟨hA_norm, hA_card, hA_noncent, ⟨QuotientGroup.lift _ ψ hkerψ.symm.le, ?_⟩,
    not_prime_sq_dvd_natCard_mulAut_of_card_eq_prime_sq hA_card,
    Subgroup.isCoatom_of_index_prime (by rw [hMi_idx]; exact hp), hMi_idx⟩
  rw [QuotientGroup.injective_lift_iff, hkerψ]

/-- **Proposition 4.1**: any group isomorphism $\varphi : H \simeq^* K$ maps the fundamental
subgroup of $H$ into the fundamental subgroup of $K$: $\varphi(H_1) \le K_1$. -/
theorem map_firstTwoStepCentralizer_le_of_mulEquiv {H K : Type*} [Group H] [Group K]
    (φ : H ≃* K) :
    (Group.firstTwoStepCentralizer H).map φ.toMonoidHom ≤ Group.firstTwoStepCentralizer K := by
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, Group.mem_firstTwoStepCentralizer_iff] at hx
  rw [Group.mem_firstTwoStepCentralizer_iff]
  intro y hy
  have hy' : φ.symm y ∈ (⊤ : Subgroup H).lowerCentralSeries 1 := by
    rw [← Subgroup.map_top_of_surjective φ.symm.toMonoidHom φ.symm.surjective,
      ← Subgroup.map_lowerCentralSeries]
    exact Subgroup.mem_map_of_mem φ.symm.toMonoidHom hy
  have hmem : φ ⁅φ.symm y, x⁆ ∈
      ((⊤ : Subgroup H).lowerCentralSeries 3).map φ.toMonoidHom :=
    Subgroup.mem_map_of_mem φ.toMonoidHom (hx (φ.symm y) hy')
  rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _ φ.surjective] at hmem
  simpa [map_commutatorElement] using hmem

/-- Strengthened equality form of **Proposition 4.1**: any group isomorphism
$\varphi : H \simeq^* K$ satisfies $\varphi(H_1) = K_1$. -/
theorem map_firstTwoStepCentralizer_eq_of_mulEquiv {H K : Type*} [Group H] [Group K]
    (φ : H ≃* K) :
    (Group.firstTwoStepCentralizer H).map φ.toMonoidHom = Group.firstTwoStepCentralizer K := by
  refine le_antisymm (map_firstTwoStepCentralizer_le_of_mulEquiv φ) fun k hk ↦ ?_
  have hmem := map_firstTwoStepCentralizer_le_of_mulEquiv φ.symm
    (Subgroup.mem_map_of_mem φ.symm.toMonoidHom hk)
  exact ⟨φ.symm k, hmem, φ.apply_symm_apply k⟩

/-- **Corollary 4.1**: for any maximal-class $p$-group $G$, `Group.firstTwoStepCentralizer G` is
characteristic. -/
theorem firstTwoStepCentralizer_characteristic_of_maximalClass {p : ℕ} {G : Type*} [Group G]
    (hG : IsMaximalClassPGroup p G) : (Group.firstTwoStepCentralizer G).Characteristic := by
  let _ := hG
  refine ⟨fun φ ↦ ?_⟩
  ext x
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
  have heq := map_firstTwoStepCentralizer_eq_of_mulEquiv φ
  constructor
  · intro hx
    have hmem : φ x ∈ (Group.firstTwoStepCentralizer G).map φ.toMonoidHom := by
      rw [heq]; exact hx
    obtain ⟨y, hy, hyx⟩ := hmem
    exact φ.injective hyx ▸ hy
  · intro hx
    rw [← heq]
    exact Subgroup.mem_map_of_mem φ.toMonoidHom hx

/-- In any maximal-class $p$-group $G$ of order $p^n$ ($n \ge 4$),
`Group.firstTwoStepCentralizer G` is not of maximal class. -/
theorem not_isMaximalClassPGroup_firstTwoStepCentralizer {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] (hG : IsMaximalClassPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) :
    ¬ IsMaximalClassPGroup p (Group.firstTwoStepCentralizer G) := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  let G₁ := Group.firstTwoStepCentralizer G
  let G₂ := (⊤ : Subgroup G).lowerCentralSeries 1
  let K₃ := (⊤ : Subgroup G).lowerCentralSeries 3
  have hG2_le_G1 : G₂ ≤ G₁ := by
    change (⊤ : Subgroup G).lowerCentralSeries 1 ≤ G₁
    rw [Subgroup.top_lowerCentralSeries_one]; exact Group.commutator_le_firstTwoStepCentralizer G
  let N : Subgroup ↥G₁ := K₃.subgroupOf G₁
  let H₂ : Subgroup ↥G₁ := G₂.subgroupOf G₁
  have hG1_card : Nat.card ↥G₁ = p ^ (n - 1) := hG.natCard_firstTwoStepCentralizer hcard hn
  have hH2_idx : H₂.index = p := by
    have hmul := H₂.card_mul_index
    have hG2_eq : G₂ = commutator G := Subgroup.top_lowerCentralSeries_one
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hG2_le_G1).toEquiv, hG2_eq,
      hG.natCard_commutator hcard, hG1_card,
      show p ^ (n - 1) = p ^ (n - 2) * p by rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]]
      at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hmul
  have hmap_cent : H₂.map (QuotientGroup.mk' N) ≤ Subgroup.center (↥G₁ ⧸ N) := by
    rintro _ ⟨y, hy, rfl⟩; refine Subgroup.mem_center_iff.mpr fun w ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N w
    have hq1 : QuotientGroup.mk' N ⁅x, y⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr <|
      Group.le_firstTwoStepCentralizer_iff.mp le_rfl (Subgroup.commutator_mem_commutator x.2 hy)
    rwa [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at hq1
  have hZ_idx_dvd : (Subgroup.center (↥G₁ ⧸ N)).index ∣ p := by
    have hK3_le : K₃ ≤ G₂ := (⊤ : Subgroup G).lowerCentralSeries_antitone (by decide)
    have hcomap : (H₂.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = H₂ := by
      rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr (Subgroup.subgroupOf_mono G₁ hK3_le)]
    have hmap_idx : (H₂.map (QuotientGroup.mk' N)).index = p := by
      rw [← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N), hcomap,
        hH2_idx]
    exact hmap_idx ▸ Subgroup.index_dvd_of_le hmap_cent
  have : IsMulCommutative (↥G₁ ⧸ N) := by
    have : IsCyclic ((↥G₁ ⧸ N) ⧸ Subgroup.center (↥G₁ ⧸ N)) := by
      rw [Subgroup.index_eq_card] at hZ_idx_dvd
      rcases hp.eq_one_or_self_of_dvd _ hZ_idx_dvd with h1 | hp'
      · have := Finite.card_le_one_iff_subsingleton.mp h1.le; infer_instance
      · exact isCyclic_of_prime_card hp'
    exact isMulCommutative_of_isCyclic_quotient_center_self (↥G₁ ⧸ N)
  have hcomm_le : (commutator ↥G₁).map G₁.subtype ≤ K₃ := by
    have hker : commutator ↥G₁ ≤ N := by
      simpa [QuotientGroup.ker_mk'] using Group.Abelianization.commutator_le_ker (QuotientGroup.mk'
        N)
    rintro _ ⟨u, hu, rfl⟩; exact hker hu
  intro hG1_max
  have hcard_le := Subgroup.card_le_of_le hcomm_le
  have heq_map := Subgroup.equivMapOfInjective (commutator ↥G₁) G₁.subtype G₁.subtype_injective
  rw [Nat.card_congr heq_map.toEquiv.symm, hG1_max.natCard_commutator hG1_card,
    hG.natCard_lowerCentralSeries hcard (by decide) (by omega)] at hcard_le
  exact (Nat.pow_lt_pow_right hp.one_lt (by omega : n - 1 - 3 < n - 1 - 2)).not_ge hcard_le

/-- The $1$-indexed fundamental lower-central series of $G$: $G_0 = \top$,
$G_1 = \mathrm{firstTwoStepCentralizer}(G)$, and $G_{i+2} = \gamma_{i+1}(G)$. -/
def fundamentalSeries (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | 1 => Group.firstTwoStepCentralizer G
  | i + 2 => (⊤ : Subgroup G).lowerCentralSeries (i + 1)

/-- Definitional case split for `fundamentalSeries`. -/
theorem fundamentalSeries_def (G : Type*) [Group G] (i : ℕ) :
    fundamentalSeries G i = match i with
      | 0 => ⊤ | 1 => Group.firstTwoStepCentralizer G
      | k + 2 => (⊤ : Subgroup G).lowerCentralSeries (k + 1) := by
  rcases i with _ | _ | i <;> rw [fundamentalSeries]

/-- Initial term `fundamentalSeries G 0 = ⊤`. -/
@[simp] theorem fundamentalSeries_zero (G : Type*) [Group G] : fundamentalSeries G 0 = ⊤ := by
  rw [fundamentalSeries]

/-- First term `fundamentalSeries G 1 = Group.firstTwoStepCentralizer G`. -/
@[simp] theorem fundamentalSeries_one (G : Type*) [Group G] :
    fundamentalSeries G 1 = Group.firstTwoStepCentralizer G := by rw [fundamentalSeries]

/-- Higher terms `fundamentalSeries G (i + 2) = (⊤ : Subgroup G).lowerCentralSeries (i + 1)`. -/
@[simp] theorem fundamentalSeries_add_two (G : Type*) [Group G] (i : ℕ) :
    fundamentalSeries G (i + 2) = (⊤ : Subgroup G).lowerCentralSeries (i + 1) := by
  rw [fundamentalSeries]

/-- For $i \ge 2$, `fundamentalSeries G i = (⊤ : Subgroup G).lowerCentralSeries (i - 1)`. -/
theorem fundamentalSeries_of_two_le (G : Type*) [Group G] {i : ℕ} (hi : 2 ≤ i) :
    fundamentalSeries G i = (⊤ : Subgroup G).lowerCentralSeries (i - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; simp

private lemma fundamentalSeries_two (G : Type*) [Group G] :
    fundamentalSeries G 2 = commutator G := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, fundamentalSeries_add_two,
    Subgroup.top_lowerCentralSeries_one]

/-- Every term of `fundamentalSeries G` is normal in $G$. -/
instance instNormalFundamentalSeries (G : Type*) [Group G] (i : ℕ) :
    (fundamentalSeries G i).Normal := by
  rcases i with _ | _ | i
  · rw [fundamentalSeries_zero]; infer_instance
  · rw [fundamentalSeries_one]; infer_instance
  · rw [fundamentalSeries_add_two]; infer_instance

private lemma fundamentalSeries_antitone (G : Type*) [Group G] : Antitone (fundamentalSeries G) :=
  antitone_nat_of_succ_le fun i ↦ by
    rcases i with _ | _ | i
    · simp
    · rw [fundamentalSeries_two, fundamentalSeries_one]
      exact Group.commutator_le_firstTwoStepCentralizer G
    · simp only [fundamentalSeries_add_two]
      exact (⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ _)

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($n > 3$), $G / G_2$ is elementary abelian of
order $p^2$, $[G_i : G_{i+1}] = p$ for $1 \le i \le n - 1$, and $[G : G_i] = p^i$ for
$1 \le i \le n$. -/
theorem fundamentalSeries_elementaryAbelian_and_indices {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] (hG : IsMaximalClassPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : 3 < n) :
    (IsMulCommutative (G ⧸ fundamentalSeries G 2) ∧
        (∀ q : G ⧸ fundamentalSeries G 2, q ^ p = 1) ∧
        Nat.card (G ⧸ fundamentalSeries G 2) = p ^ 2) ∧
      (∀ i, 1 ≤ i → i ≤ n - 1 →
        fundamentalSeries G (i + 1) ≤ fundamentalSeries G i ∧
          (fundamentalSeries G (i + 1)).relIndex (fundamentalSeries G i) = p) ∧
      (∀ i, 1 ≤ i → i ≤ n → (fundamentalSeries G i).index = p ^ i) := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  obtain ⟨hcomm, hpow⟩ := (hG.isPGroup.frattini_le_iff (N := fundamentalSeries G 2)).mp
    (by rw [hG.frattini_eq_commutator, fundamentalSeries_two])
  have hidx : ∀ i, 1 ≤ i → i ≤ n → (fundamentalSeries G i).index = p ^ i := fun i hi1 hin ↦ by
    rcases eq_or_lt_of_le hi1 with rfl | hi2
    · simpa using hG.index_firstTwoStepCentralizer hcard (by omega)
    · rw [fundamentalSeries_of_two_le G hi2]
      rcases eq_or_lt_of_le hin with rfl | hilt
      · have : Group.IsNilpotent G := hG.isNilpotent
        rw [← hG.nilpotencyClass_eq_of_natCard_eq_pow hcard,
          Subgroup.lowerCentralSeries_nilpotencyClass, Subgroup.index_bot, hcard]
      · have hmul := ((⊤ : Subgroup G).lowerCentralSeries (i - 1)).card_mul_index
        rw [hG.natCard_lowerCentralSeries hcard (by omega) (by omega), hcard,
          show p ^ n = p ^ (n - 1 - (i - 1)) * p ^ i by
            rw [← pow_add, show n - 1 - (i - 1) + i = n by omega]] at hmul
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hmul
  refine ⟨⟨hcomm, hpow, fundamentalSeries_two G ▸ hG.natCard_quotient_commutator⟩,
    fun i hi1 hin ↦ ?_, hidx⟩
  have hle := fundamentalSeries_antitone G (Nat.le_succ i)
  have hrel := Subgroup.relIndex_mul_index hle
  rw [hidx i hi1 (by omega), hidx (i + 1) (by omega) (by omega), pow_succ'] at hrel
  exact ⟨hle, Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos i) hrel⟩

/-- In a maximal-class $p$-group $G$ of order $p^n$, any normal subgroup $N \trianglelefteq G$ of
index $p^i$ ($i \ge 2$) equals `fundamentalSeries G i`. -/
theorem eq_fundamentalSeries_of_normal_index_eq_pow {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsMaximalClassPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n) {N : Subgroup G}
    [N.Normal] {i : ℕ} (hi : 2 ≤ i) (hidx : N.index = p ^ i) : N = fundamentalSeries G i := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  have hin : i ≤ n := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    (hidx ▸ hcard ▸ Subgroup.index_dvd_card N)
  exact (hG.eq_lowerCentralSeries_of_normal_index_eq_pow hcard hi hin hidx).trans
    (fundamentalSeries_of_two_le G hi).symm

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($n > 3$), for $2 \le i \le n$,
`fundamentalSeries G i` is the unique normal subgroup of $G$ of index $p^i$. -/
theorem fundamentalSeries_unique_normal_of_two_le {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsMaximalClassPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : 3 < n)
    {i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) :
    (∃! N : Subgroup G, N.Normal ∧ N.index = p ^ i) ∧
      ∀ N : Subgroup G, (N.Normal ∧ N.index = p ^ i) ↔ N = fundamentalSeries G i := by
  have hidx := (fundamentalSeries_elementaryAbelian_and_indices hG hcard hn).2.2 i (by omega) hin
  have hiff (N : Subgroup G) : (N.Normal ∧ N.index = p ^ i) ↔ N = fundamentalSeries G i :=
    ⟨fun ⟨hN, hNidx⟩ ↦ @eq_fundamentalSeries_of_normal_index_eq_pow p _ G _ hG n hcard N hN i hi
      hNidx, fun hEq ↦ hEq ▸ ⟨inferInstance, hidx⟩⟩
  exact ⟨⟨fundamentalSeries G i, (hiff _).mpr rfl, fun N hN ↦ (hiff N).mp hN⟩, hiff⟩

/-- In a maximal-class $p$-group $G$ of order $p^n$,
`fundamentalSeries G i = upperCentralSeries G (n - i)` for all $2 \le i \le n$. -/
theorem fundamentalSeries_eq_upperCentralSeries {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsMaximalClassPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n)
    {i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) :
    fundamentalSeries G i = upperCentralSeries G (n - i) := by
  rw [fundamentalSeries_of_two_le G hi,
    hG.upperCentralSeries_eq_lowerCentralSeries hcard (by omega : n - i ≤ n - 2),
    show n - 1 - (n - i) = i - 1 by omega]

private lemma normal_map_characteristic_of_normal {G : Type*} [Group G] {H : Subgroup G}
    [H.Normal] {K : Subgroup H} (hK : K.Characteristic) : (K.map H.subtype).Normal :=
  ⟨fun _ hy g ↦ by
    obtain ⟨m, hm, rfl⟩ := Subgroup.mem_map.mp hy
    exact Subgroup.mem_map.mpr ⟨MulAut.conjNormal g m,
      (SetLike.ext_iff.mp (hK.fixed (MulAut.conjNormal g)) m).mpr hm, rfl⟩⟩

/-- For a maximal-class $p$-group $G$ and $N \trianglelefteq G$ with $|G / N| \ge p^4$, quotient
projection and pullback intertwine `Group.firstTwoStepCentralizer` on $G$ and $G / N$. -/
theorem firstTwoStepCentralizer_quotient_of_card_ge_pow_four {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] (hG : IsMaximalClassPGroup p G) {N : Subgroup G} [N.Normal]
    (hquot : p ^ 4 ≤ Nat.card (G ⧸ N)) :
    (Group.firstTwoStepCentralizer G).map (QuotientGroup.mk' N) =
        Group.firstTwoStepCentralizer (G ⧸ N) ∧
      (Group.firstTwoStepCentralizer (G ⧸ N)).comap (QuotientGroup.mk' N) =
        Group.firstTwoStepCentralizer G := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  obtain ⟨n, -, hcard, -⟩ := isMaximalClassPGroup_iff.mp hG
  obtain ⟨k, hk⟩ := (hG.isPGroup.to_quotient N).exists_card_eq
  have hk4 : 4 ≤ k := (Nat.pow_le_pow_iff_right hp.one_lt).mp (hk ▸ hquot)
  have hN_idx : N.index = p ^ k := N.index_eq_card.trans hk
  have hkn : k ≤ n := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    (hN_idx ▸ hcard ▸ Subgroup.index_dvd_card N)
  have hN_le : N ≤ (⊤ : Subgroup G).lowerCentralSeries 3 :=
    (hG.eq_lowerCentralSeries_of_normal_index_eq_pow hcard (by omega) hkn hN_idx).trans_le
      ((⊤ : Subgroup G).lowerCentralSeries_antitone (by omega))
  exact ⟨Group.map_firstTwoStepCentralizer_mk' hN_le,
    Group.comap_firstTwoStepCentralizer_mk' hN_le⟩

/-- In a maximal-class $p$-group $G$ with $|G| > p^4$, for any maximal subgroup $M < G$ of maximal
class, $M_1 = \mathrm{map}\;M.\mathrm{subtype}\;(\mathrm{firstTwoStepCentralizer}\;M)$ has index
$p^2$, is normal in $G$, equals $\Phi(G) < G_1$, and satisfies $M_1 = G_1 \cap M$. -/
theorem firstTwoStepCentralizer_coatom_eq_frattini_and_inf {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] (hG : IsMaximalClassPGroup p G) (hcard_gt : p ^ 4 < Nat.card G) {M : Subgroup G}
    (hM_coatom : IsCoatom M) (hM_max : IsMaximalClassPGroup p M) :
    let M₁ := (Group.firstTwoStepCentralizer M).map M.subtype
    M₁.index = p ^ 2 ∧ M₁.Normal ∧ M₁ = frattini G ∧
      frattini G < Group.firstTwoStepCentralizer G ∧
      M₁ = Group.firstTwoStepCentralizer G ⊓ M := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  have : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨m, -, hcard, -⟩ := isMaximalClassPGroup_iff.mp hG
  have hm5 : 5 ≤ m := by have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hcard ▸ hcard_gt); omega
  obtain ⟨hM_norm, hM_idx⟩ := hG.isPGroup.normal_and_index_eq_prime_of_isCoatom hM_coatom
  have hM_card : Nat.card ↥M = p ^ (m - 1) := by
    have hmul := M.card_mul_index
    rw [hcard, hM_idx, show p ^ m = p ^ (m - 1) * p by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.pos hmul
  let M₁ := (Group.firstTwoStepCentralizer M).map M.subtype
  have hM1_card : Nat.card ↥M₁ = p ^ (m - 2) := by
    rw [Nat.card_congr (Subgroup.equivMapOfInjective (Group.firstTwoStepCentralizer M) M.subtype
        M.subtype_injective).toEquiv.symm,
      hM_max.natCard_firstTwoStepCentralizer hM_card (by omega), show m - 1 - 1 = m - 2 by omega]
  have hM1_idx : M₁.index = p ^ 2 := by
    have hmul := M₁.card_mul_index
    rw [hM1_card, hcard, show p ^ m = p ^ (m - 2) * p ^ 2 by
      rw [← pow_add, show m - 2 + 2 = m by omega]] at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hmul
  have hM1_norm : M₁.Normal :=
    normal_map_characteristic_of_normal (Group.firstTwoStepCentralizer_characteristic M)
  have hM1_frat : M₁ = frattini G := by
    rw [hG.eq_lowerCentralSeries_of_normal_index_eq_pow hcard le_rfl (by omega) hM1_idx,
      Subgroup.top_lowerCentralSeries_one, hG.frattini_eq_commutator]
  have hfrat_lt_G1 : frattini G < Group.firstTwoStepCentralizer G := by
    rw [hG.frattini_eq_commutator]
    refine lt_of_le_of_ne (Group.commutator_le_firstTwoStepCentralizer G) fun heq ↦ ?_
    have hidx := hG.index_firstTwoStepCentralizer hcard (by omega)
    rw [← heq, hG.index_commutator, sq] at hidx; nlinarith [hp.one_lt]
  have hM_ne_G1 : M ≠ Group.firstTwoStepCentralizer G := fun heq ↦
    not_isMaximalClassPGroup_firstTwoStepCentralizer hG hcard (by omega)
      (hM_max.of_mulEquiv (subgroupMulEquivOfEq heq))
  have hM1_le_inf : M₁ ≤ Group.firstTwoStepCentralizer G ⊓ M :=
    le_inf (hM1_frat ▸ hfrat_lt_G1.le) (hM1_frat ▸ frattini_le_coatom hM_coatom)
  have hinf_lt_M : Group.firstTwoStepCentralizer G ⊓ M < M :=
    lt_of_le_of_ne inf_le_right fun heq ↦
      hG.firstTwoStepCentralizer_ne_top hcard (by omega)
        (hM_coatom.2 _ (lt_of_le_of_ne (heq ▸ inf_le_left) hM_ne_G1))
  obtain ⟨r, hr⟩ := (hG.isPGroup.to_subgroup (Group.firstTwoStepCentralizer G ⊓ M)).exists_card_eq
  have hlt_card : Nat.card ↥(Group.firstTwoStepCentralizer G ⊓ M) < Nat.card ↥M :=
    lt_of_le_of_ne (Subgroup.card_le_of_le hinf_lt_M.le) fun heq ↦
      hinf_lt_M.ne (Subgroup.eq_of_le_of_card_ge hinf_lt_M.le heq.symm.le)
  have hr_le : r ≤ m - 2 := by
    have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hr ▸ hM_card ▸ hlt_card); omega
  refine ⟨hM1_idx, hM1_norm, hM1_frat, hfrat_lt_G1, Subgroup.eq_of_le_of_card_ge hM1_le_inf ?_⟩
  rw [hr, hM1_card]; exact Nat.pow_le_pow_right hp.pos hr_le

private def cyclotomicStep : MulAut (Multiplicative (ZMod 9 × ZMod 9)) where
  toFun v := Multiplicative.ofAdd (-v.toAdd.2, v.toAdd.1 - v.toAdd.2)
  invFun v := Multiplicative.ofAdd (v.toAdd.2 - v.toAdd.1, -v.toAdd.1)
  left_inv v := by apply Multiplicative.toAdd.injective; ext <;> simp
  right_inv v := by apply Multiplicative.toAdd.injective; ext <;> simp
  map_mul' u v := by apply Multiplicative.toAdd.injective; ext <;> simp [toAdd_mul] <;> ring

private lemma cyclotomicStep_pow_mod_three (n : ℕ) :
    cyclotomicStep ^ (n % 3) = cyclotomicStep ^ n := by
  have hp3 : cyclotomicStep ^ 3 = 1 := MulEquiv.ext fun v ↦ Multiplicative.toAdd.injective <| by
    have h3 : (cyclotomicStep ^ 3) v = cyclotomicStep (cyclotomicStep (cyclotomicStep v)) := rfl
    have hs (w : Multiplicative (ZMod 9 × ZMod 9)) :
        cyclotomicStep w = Multiplicative.ofAdd (-w.toAdd.2, w.toAdd.1 - w.toAdd.2) := rfl
    rw [h3, MulAut.one_apply, hs, hs, hs]; ext <;> simp; ring
  conv_rhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hp3, one_pow, one_mul]

/-- Order-$3$ automorphism action of $\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$ on
$\mathrm{Multiplicative}(\mathbb{Z}/9\mathbb{Z} \times \mathbb{Z}/9\mathbb{Z})$ generated by
$(x, y) \mapsto (-y, x - y)$. -/
def cyclotomicThreeFiveHom :
    Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 9 × ZMod 9)) where
  toFun t := cyclotomicStep ^ t.toAdd.val
  map_one' := by simp [toAdd_one]
  map_mul' a b := by simp only [toAdd_mul, ZMod.val_add, cyclotomicStep_pow_mod_three, pow_add]

/-- Concrete maximal-class $3$-group
$(\mathbb{Z}/9\mathbb{Z} \times \mathbb{Z}/9\mathbb{Z}) \rtimes (\mathbb{Z}/3\mathbb{Z})$ of order
$3^5 = 243$. -/
abbrev CyclotomicThreeFive : Type :=
  Multiplicative (ZMod 9 × ZMod 9) ⋊[cyclotomicThreeFiveHom] Multiplicative (ZMod 3)

/-- `CyclotomicThreeFive` has cardinality $3^5 = 243$. -/
theorem natCard_cyclotomicThreeFive : Nat.card CyclotomicThreeFive = 3 ^ 5 := by
  let e : CyclotomicThreeFive ≃ Multiplicative (ZMod 9 × ZMod 9) × Multiplicative (ZMod 3) :=
    ⟨fun x ↦ (x.left, x.right), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]; decide

private lemma cyclotomic_comm_inl_inr_one (v : ZMod 9 × ZMod 9) :
    ⁅(SemidirectProduct.inl (Multiplicative.ofAdd v) : CyclotomicThreeFive),
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 3)) : CyclotomicThreeFive)⁆ =
      SemidirectProduct.inl (Multiplicative.ofAdd (v.1 + v.2, 2 * v.2 - v.1)) := by
  change ⁅(⟨Multiplicative.ofAdd v, 1⟩ : CyclotomicThreeFive),
      (⟨1, Multiplicative.ofAdd (1 : ZMod 3)⟩ : CyclotomicThreeFive)⁆ =
    ⟨Multiplicative.ofAdd (v.1 + v.2, 2 * v.2 - v.1), 1⟩
  rw [commutatorElement_def]; refine SemidirectProduct.ext ?_ (by simp [mul_assoc])
  have h1 : cyclotomicThreeFiveHom (Multiplicative.ofAdd (1 : ZMod 3)) = cyclotomicStep := rfl
  have hs (w : Multiplicative (ZMod 9 × ZMod 9)) :
      cyclotomicStep w = Multiplicative.ofAdd (-w.toAdd.2, w.toAdd.1 - w.toAdd.2) := rfl
  dsimp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    SemidirectProduct.inv_left, SemidirectProduct.inv_right]
  simp only [map_one, MulAut.one_apply, mul_one, one_mul, inv_one, h1, ← ofAdd_neg, hs,
    toAdd_ofAdd, ← ofAdd_add]
  congr 1; ext <;> dsimp <;> ring

/-- `CyclotomicThreeFive` is a $3$-group of maximal nilpotency class (order $3^5$, class $4$). -/
theorem isMaximalClassPGroup_three_cyclotomicThreeFive :
    IsMaximalClassPGroup 3 CyclotomicThreeFive := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨hnil, hle⟩ :=
    nilpotent_pgroup_class_le (p := 3) (by decide : 2 ≤ 5) natCard_cyclotomicThreeFive
  refine isMaximalClassPGroup_iff.mpr ⟨5, by decide, natCard_cyclotomicThreeFive, ?_⟩
  have hne_bot : (⊤ : Subgroup CyclotomicThreeFive).lowerCentralSeries 3 ≠ ⊥ := by
    let s : CyclotomicThreeFive := SemidirectProduct.inr (Multiplicative.ofAdd 1)
    let s₁ : CyclotomicThreeFive := SemidirectProduct.inl (Multiplicative.ofAdd (1, 0))
    have hmem := Group.blackburnSeq_mem_lowerCentralSeries s s₁ 3
    have heval : Group.blackburnSeq s s₁ 3 =
        SemidirectProduct.inl (Multiplicative.ofAdd ((6, 3) : ZMod 9 × ZMod 9)) := by
      rw [Group.blackburnSeq_succ, Group.blackburnSeq_succ, Group.blackburnSeq_succ,
        Group.blackburnSeq_zero, cyclotomic_comm_inl_inr_one, cyclotomic_comm_inl_inr_one,
        cyclotomic_comm_inl_inr_one]; congr 2
    intro hbot; rw [heval, hbot, Subgroup.mem_bot] at hmem
    exact (by decide : Multiplicative.ofAdd ((6, 3) : ZMod 9 × ZMod 9) ≠ 1)
      (congrArg SemidirectProduct.left hmem)
  have hnle : ¬ Group.nilpotencyClass CyclotomicThreeFive ≤ 3 := by
    rw [← @Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le _ _ hnil]; exact hne_bot
  omega

private lemma isMulCommutative_range_inl_cyclotomic :
    IsMulCommutative ↥(SemidirectProduct.inl :
      Multiplicative (ZMod 9 × ZMod 9) →* CyclotomicThreeFive).range :=
  ⟨⟨fun a b ↦ Subtype.ext <| by
    obtain ⟨u, hu⟩ := a.2; obtain ⟨v, hv⟩ := b.2
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hu, ← hv, ← map_mul, ← map_mul, mul_comm']⟩⟩

/-- The fundamental subgroup of `CyclotomicThreeFive` equals `SemidirectProduct.inl.range`. -/
theorem firstTwoStepCentralizer_cyclotomicThreeFive_eq_range_inl :
    Group.firstTwoStepCentralizer CyclotomicThreeFive =
      (SemidirectProduct.inl :
        Multiplicative (ZMod 9 × ZMod 9) →* CyclotomicThreeFive).range := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Finite CyclotomicThreeFive := isMaximalClassPGroup_three_cyclotomicThreeFive.finite
  let V := (SemidirectProduct.inl :
    Multiplicative (ZMod 9 × ZMod 9) →* CyclotomicThreeFive).range
  have hcomm_le_V : commutator CyclotomicThreeFive ≤ V := by
    rw [show V = SemidirectProduct.rightHom.ker from SemidirectProduct.range_inl_eq_ker_rightHom]
    exact Group.Abelianization.commutator_le_ker SemidirectProduct.rightHom
  have hV_ab := isMulCommutative_range_inl_cyclotomic
  have hV_le_G1 : V ≤ Group.firstTwoStepCentralizer CyclotomicThreeFive := by
    rw [Group.le_firstTwoStepCentralizer_iff, Subgroup.top_lowerCentralSeries_one,
      Subgroup.commutator_le]; intro v hv c hc
    have hvc : v * c = c * v := by
      simpa only [Subgroup.coe_mul] using
        congrArg Subtype.val (mul_comm' (⟨v, hv⟩ : ↥V) ⟨c, hcomm_le_V hc⟩)
    rw [commutatorElement_eq_one_iff_mul_comm.mpr hvc]; exact one_mem _
  have hV_card : Nat.card ↥V = 3 ^ 4 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective
      (SemidirectProduct.inl_injective (N := Multiplicative (ZMod 9 × ZMod 9))
        (G := Multiplicative (ZMod 3)) (φ := cyclotomicThreeFiveHom))).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]; decide
  have hG1_card := isMaximalClassPGroup_three_cyclotomicThreeFive.natCard_firstTwoStepCentralizer
    natCard_cyclotomicThreeFive (by decide)
  exact (Subgroup.eq_of_le_of_card_ge hV_le_G1 (by rw [hV_card, hG1_card])).symm

private lemma unguarded_coatom_counterexample_of_abelian {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] (hG : IsMaximalClassPGroup p G) {m : ℕ} (hcard : Nat.card G = p ^ m) (hm : 5 ≤ m)
    [IsMulCommutative ↥(Group.firstTwoStepCentralizer G)] :
    let M := Group.firstTwoStepCentralizer G
    let M₁ := (Group.firstTwoStepCentralizer M).map M.subtype
    IsMaximalClassPGroup p G ∧ p ^ 4 < Nat.card G ∧ IsCoatom M ∧ ¬ IsMaximalClassPGroup p M ∧
      M₁ = M ∧ M₁.index = p ∧ M₁.index ≠ p ^ 2 ∧ M₁ ≠ frattini G := by
  have hp : p.Prime := Fact.out
  let M := Group.firstTwoStepCentralizer G
  have hM_idx : M.index = p := hG.index_firstTwoStepCentralizer hcard (by omega)
  let M₁ := (Group.firstTwoStepCentralizer M).map M.subtype
  have hM1_eq : M₁ = M := by
    change (Group.firstTwoStepCentralizer M).map M.subtype = M
    rw [Group.firstTwoStepCentralizer_eq_top_of_isMulCommutative]; ext x; simp
  have hM1_idx : M₁.index = p := hM1_eq ▸ hM_idx
  have hidx_ne : M₁.index ≠ p ^ 2 := by rw [hM1_idx, sq]; intro h; nlinarith [hp.one_lt]
  have hne_frat : M₁ ≠ frattini G := fun heq ↦ hidx_ne <| by
    rw [heq, hG.frattini_eq_commutator, hG.index_commutator]
  exact ⟨hG, hcard ▸ Nat.pow_lt_pow_right hp.one_lt (by omega),
    Subgroup.isCoatom_of_index_prime (by rw [hM_idx]; exact hp),
    not_isMaximalClassPGroup_firstTwoStepCentralizer hG hcard (by omega),
    hM1_eq, hM1_idx, hidx_ne, hne_frat⟩

/-- Even-prime sharpness witness ($p = 2$, `DihedralGroup 16`, $|G| = 2^5 > 2^4$): at $M = G_1$,
$M$ is cyclic and $M_1 = M$ has index $2 \ne 2^2$ with $M_1 \ne \Phi(G)$. -/
theorem counterexample_unguarded_coatom_dihedral_sixteen :
    let G := DihedralGroup 16
    let M := Group.firstTwoStepCentralizer G
    let M₁ := (Group.firstTwoStepCentralizer M).map M.subtype
    IsMaximalClassPGroup 2 G ∧ 2 ^ 4 < Nat.card G ∧ IsCoatom M ∧ ¬ IsMaximalClassPGroup 2 M ∧
      M₁ = M ∧ M₁.index = 2 ∧ M₁.index ≠ 2 ^ 2 ∧ M₁ ≠ frattini G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG : IsMaximalClassPGroup 2 (DihedralGroup 16) := by
    simpa using isMaximalClassPGroup_two_dihedralGroup_two_pow (m := 4) (by decide)
  have hcard : Nat.card (DihedralGroup 16) = 2 ^ 5 := by rw [DihedralGroup.nat_card]; decide
  have := hG.isMulCommutative_firstTwoStepCentralizer_of_two hcard (by decide)
  exact unguarded_coatom_counterexample_of_abelian hG hcard (by decide)

/-- Odd-prime sharpness witness ($p = 3$, `CyclotomicThreeFive`, $|G| = 3^5 > 3^4$): at $M = G_1$,
$M$ is abelian and $M_1 = M$ has index $3 \ne 3^2$ with $M_1 \ne \Phi(G)$. -/
theorem counterexample_unguarded_coatom_cyclotomicThreeFive :
    let G := CyclotomicThreeFive
    let M := Group.firstTwoStepCentralizer G
    let M₁ := (Group.firstTwoStepCentralizer M).map M.subtype
    IsMaximalClassPGroup 3 G ∧ 3 ^ 4 < Nat.card G ∧ IsCoatom M ∧ ¬ IsMaximalClassPGroup 3 M ∧
      M₁ = M ∧ M₁.index = 3 ∧ M₁.index ≠ 3 ^ 2 ∧ M₁ ≠ frattini G := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : IsMulCommutative ↥(Group.firstTwoStepCentralizer CyclotomicThreeFive) := by
    rw [firstTwoStepCentralizer_cyclotomicThreeFive_eq_range_inl]
    exact isMulCommutative_range_inl_cyclotomic
  exact unguarded_coatom_counterexample_of_abelian isMaximalClassPGroup_three_cyclotomicThreeFive
    natCard_cyclotomicThreeFive (by decide)

/-- Partition of maximal subgroups of a maximal-class $p$-group $G$ of order $p^m > p^{p+1}$
($p > 2$): $G$ has $p + 1$ maximal subgroups, namely `Group.firstTwoStepCentralizer G` (not of
maximal class) and $p$ maximal subgroups of maximal class. -/
theorem maximalSubgroups_partition_of_prime_add_one_lt {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {G : Type*} [Group G] (hG : IsMaximalClassPGroup p G) {m : ℕ} (hcard : Nat.card G = p ^ m)
    (hm : p + 1 < m) :
    IsCoatom (Group.firstTwoStepCentralizer G) ∧
      ¬ IsMaximalClassPGroup p (Group.firstTwoStepCentralizer G) ∧
      Nat.card {M : Subgroup G | IsCoatom M} = p + 1 ∧
      (∀ M : Subgroup G,
        IsCoatom M → M ≠ Group.firstTwoStepCentralizer G → IsMaximalClassPGroup p M) ∧
      Nat.card {M : Subgroup G | IsCoatom M ∧ IsMaximalClassPGroup p M} = p := by
  classical
  have hp_prime : p.Prime := Fact.out
  have : Finite G := hG.finite
  let G₁ := Group.firstTwoStepCentralizer G
  have hG1_idx : G₁.index = p := hG.index_firstTwoStepCentralizer hcard (by omega)
  have hG1_coatom := Subgroup.isCoatom_of_index_prime (by rw [hG1_idx]; exact hp_prime)
  have hG1_not_max := not_isMaximalClassPGroup_firstTwoStepCentralizer hG hcard (by omega)
  have hcount : Nat.card {M : Subgroup G | IsCoatom M} = p + 1 := by
    have hid := hG.isPGroup.pred_prime_mul_natCard_isCoatom_add_one
    rw [hG.rank_eq_two'] at hid
    have hsq : (p - 1) * (p + 1) + 1 = p ^ 2 := by zify [show 1 ≤ p by omega]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) (Nat.add_right_cancel (hsq ▸ hid))
  have hall_other (M : Subgroup G) (hM : IsCoatom M) (hne : M ≠ G₁) : IsMaximalClassPGroup p M :=
    hG.isMaximalClassPGroup_of_isCoatom_ne_firstTwoStepCentralizer hp hcard hm hM hne
  let _ := Fintype.ofFinite (Subgroup G)
  let g₁Pt : {M : Subgroup G | IsCoatom M} := ⟨G₁, hG1_coatom⟩
  let e : {M : Subgroup G | IsCoatom M ∧ IsMaximalClassPGroup p M} ≃
      {x : {M : Subgroup G | IsCoatom M} // x ≠ g₁Pt} :=
    ⟨fun ⟨M, hM, hMmax⟩ ↦ ⟨⟨M, hM⟩, fun heq ↦ hG1_not_max
        (hMmax.of_mulEquiv (subgroupMulEquivOfEq (congrArg Subtype.val heq)))⟩,
      fun ⟨⟨M, hM⟩, hne⟩ ↦ ⟨M, hM, hall_other M hM (fun hEq ↦ hne (Subtype.ext hEq))⟩,
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  have hopt : Nat.card {x : {M : Subgroup G | IsCoatom M} // x ≠ g₁Pt} + 1 =
      Nat.card {M : Subgroup G | IsCoatom M} := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_option] using
      Fintype.card_congr (Equiv.optionSubtypeNe g₁Pt)
  exact ⟨hG1_coatom, hG1_not_max, hcount, hall_other, by rw [Nat.card_congr e]; omega⟩

/-- Proper-subgroup dichotomy for any maximal-class $p$-group $G$ of order $|G| > p^{p+1}$: if
$H < G$ has order $|H| > p^2$, then $H \le \mathrm{firstTwoStepCentralizer}(G)$ or $H$ is of
maximal class. -/
theorem le_firstTwoStepCentralizer_or_isMaximalClassPGroup_of_prime_sq_lt {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hG : IsMaximalClassPGroup p G) (hcard_gt : p ^ (p + 1) < Nat.card G)
    {H : Subgroup G} (hH_lt : H < ⊤) (hH_card : p ^ 2 < Nat.card ↥H) :
    H ≤ Group.firstTwoStepCentralizer G ∨ IsMaximalClassPGroup p H := by
  by_cases hle : H ≤ Group.firstTwoStepCentralizer G
  · exact Or.inl hle
  · refine Or.inr ?_
    have hp : p.Prime := Fact.out
    have : Finite G := hG.finite
    obtain ⟨m, -, hcard, -⟩ := isMaximalClassPGroup_iff.mp hG
    have hm : p + 1 < m := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hcard ▸ hcard_gt)
    obtain ⟨x, hxH, hxG1⟩ := IsConcreteLE.not_le_iff_exists.mp hle
    have hCx := hG.natCard_centralizer_eq_prime_sq_of_notMem_firstTwoStepCentralizer hcard hm hxG1
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp
      (hcard ▸ Subgroup.card_top (G := G) ▸ Subgroup.card_dvd_of_le hH_lt.le)
    have hPH : IsPGroup p H := IsPGroup.of_card hk
    have hk3 : 3 ≤ k := by have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hk ▸ hH_card); omega
    let y : ↥H := ⟨x, hxH⟩
    let CH := Subgroup.centralizer ({y} : Set ↥H)
    have hCH_eq_sub : CH = (Subgroup.centralizer ({x} : Set G)).subgroupOf H := by
      ext ⟨u, hu⟩
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
      exact ⟨fun h w hw ↦ Set.mem_singleton_iff.mp hw ▸ congrArg Subtype.val (h y rfl),
        fun h w hw ↦ Subtype.ext (Set.mem_singleton_iff.mp hw ▸ h x rfl)⟩
    have hCH_le : Nat.card ↥CH ≤ p ^ 2 := by
      rw [hCH_eq_sub, ← hCx, show (Subgroup.centralizer ({x} : Set G)).subgroupOf H =
          (H ⊓ Subgroup.centralizer ({x} : Set G)).subgroupOf H by ext ⟨w, _⟩; simp,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv]
      exact Subgroup.card_le_of_le inf_le_right
    have hy_not_Z : y ∉ Subgroup.center ↥H := fun hyZ ↦ by
      have hCH_top : CH = ⊤ := eq_top_iff.mpr fun u _ ↦ Subgroup.mem_centralizer_iff.mpr
        fun z hz ↦ Set.mem_singleton_iff.mp hz ▸ (Subgroup.mem_center_iff.mp hyZ u).symm
      rw [hCH_top, Subgroup.card_top] at hCH_le; omega
    have hZ_lt_CH : Subgroup.center ↥H < CH := lt_of_le_of_ne
      (fun z hz ↦ Subgroup.mem_centralizer_iff.mpr fun w hw ↦
        Set.mem_singleton_iff.mp hw ▸ Subgroup.mem_center_iff.mp hz y)
      (fun heq ↦ hy_not_Z (heq.symm ▸ Subgroup.mem_centralizer_iff.mpr fun w hw ↦ by
        rw [Set.mem_singleton_iff.mp hw]))
    have : Nontrivial ↥H := Finite.one_lt_card_iff_nontrivial.mp
      (lt_trans (Nat.one_lt_pow (by decide) hp.one_lt) hH_card)
    obtain ⟨a, ha⟩ := (hPH.to_subgroup (Subgroup.center ↥H)).exists_card_eq
    obtain ⟨b, hb⟩ := (hPH.to_subgroup CH).exists_card_eq
    have ha_pos : 0 < a := by
      by_contra ha0; rw [show a = 0 by omega, pow_zero] at ha
      exact (Finite.one_lt_card_iff_nontrivial.mpr hPH.center_nontrivial).ne' ha
    have hab : a < b := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (ha ▸ hb ▸
      lt_of_le_of_ne (Subgroup.card_le_of_le hZ_lt_CH.le) fun heq ↦
        hZ_lt_CH.ne (Subgroup.eq_of_le_of_card_ge hZ_lt_CH.le heq.symm.le))
    have hb2 : b = 2 := by have := (Nat.pow_le_pow_iff_right hp.one_lt).mp (hb ▸ hCH_le); omega
    exact hPH.isMaximalClassPGroup_of_natCard_centralizer_eq_prime_sq
      (hk ▸ Nat.pow_le_pow_right hp.pos hk3) (hb2 ▸ hb)

/-- All-subgroup form: in any maximal-class $p$-group $G$ of order $p^m$ ($p + 1 < m$), every
subgroup $H \le G$ with $|H| > p^2$ satisfies $H \le G_1$ or `IsMaximalClassPGroup p H`. -/
theorem le_firstTwoStepCentralizer_or_isMaximalClassPGroup_of_prime_sq_lt' {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hG : IsMaximalClassPGroup p G) {m : ℕ} (hcard : Nat.card G = p ^ m)
    (hm : p + 1 < m) {H : Subgroup G} (hH_card : p ^ 2 < Nat.card ↥H) :
    H ≤ Group.firstTwoStepCentralizer G ∨ IsMaximalClassPGroup p H := by
  rcases eq_or_lt_of_le (le_top : H ≤ ⊤) with rfl | hH_lt
  · exact Or.inr (hG.of_mulEquiv Subgroup.topEquiv.symm)
  · exact le_firstTwoStepCentralizer_or_isMaximalClassPGroup_of_prime_sq_lt hG
      (hcard ▸ Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hm) hH_lt hH_card

/-- If $G$ is a maximal-class $p$-group of order $|G| > p^{p+1}$ and $H < G$ has $|H| > p^p$ with
$H \nleq \mathrm{firstTwoStepCentralizer}(G)$, then $H$ is of maximal class. -/
theorem isMaximalClassPGroup_of_pow_prime_lt_of_not_le_firstTwoStepCentralizer {p : ℕ}
    [Fact p.Prime] {G : Type*} [Group G] (hG : IsMaximalClassPGroup p G)
    (hcard_gt : p ^ (p + 1) < Nat.card G) {H : Subgroup G} (hH_lt : H < ⊤)
    (hH_card : p ^ p < Nat.card ↥H) (hnot_le : ¬ H ≤ Group.firstTwoStepCentralizer G) :
    IsMaximalClassPGroup p H := by
  have hp : p.Prime := Fact.out
  exact (le_firstTwoStepCentralizer_or_isMaximalClassPGroup_of_prime_sq_lt hG hcard_gt hH_lt
    (lt_of_le_of_lt (Nat.pow_le_pow_right hp.pos hp.two_le) hH_card)).resolve_left hnot_le

/-- If $G$ is a maximal-class $p$-group of order $p^m$ ($p + 1 < m$) and $H < G$ has $|H| > p^p$
with $H \nleq \mathrm{firstTwoStepCentralizer}(G)$, then $H$ is of maximal class. -/
theorem isMaximalClassPGroup_of_pow_prime_lt_of_not_le_firstTwoStepCentralizer' {p : ℕ}
    [Fact p.Prime] {G : Type*} [Group G] (hG : IsMaximalClassPGroup p G) {m : ℕ}
    (hcard : Nat.card G = p ^ m) (hm : p + 1 < m) {H : Subgroup G} (hH_lt : H < ⊤)
    (hH_card : p ^ p < Nat.card ↥H) (hnot_le : ¬ H ≤ Group.firstTwoStepCentralizer G) :
    IsMaximalClassPGroup p H :=
  isMaximalClassPGroup_of_pow_prime_lt_of_not_le_firstTwoStepCentralizer hG
    (hcard ▸ Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hm) hH_lt hH_card hnot_le

private lemma odd_inductive_aux.{u} {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    ∀ (d : ℕ) {G : Type u} [Group G], IsMaximalClassPGroup p G →
      Nat.card G = p ^ (p + 2 + d) → ∀ {H : Subgroup G}, H < ⊤ → p ^ p < Nat.card ↥H →
        ¬ H ≤ Group.firstTwoStepCentralizer G → IsMaximalClassPGroup p H
  | 0, G, _, hG, hcard, H, hH_lt, hH_card, hnot_le => by
    have hp_prime : p.Prime := Fact.out
    have : Finite G := hG.finite
    obtain ⟨r, hr⟩ := (hG.isPGroup.to_subgroup H).exists_card_eq
    have hlt_top : Nat.card ↥H < Nat.card G :=
      lt_of_le_of_ne ((Subgroup.card_le_of_le hH_lt.le).trans_eq Subgroup.card_top) fun heq ↦
        hH_lt.ne (Subgroup.eq_of_le_of_card_ge hH_lt.le (by rw [Subgroup.card_top, heq]))
    have hr_gt : p < r := (Nat.pow_lt_pow_iff_right hp_prime.one_lt).mp (hr ▸ hH_card)
    have hr_lt : r < p + 2 :=
      (Nat.pow_lt_pow_iff_right hp_prime.one_lt).mp (by simpa [hr, hcard] using hlt_top)
    have hH_idx : H.index = p := by
      have hmul := H.card_mul_index
      rw [hr, show r = p + 1 by omega, hcard, Nat.add_zero,
        show p ^ (p + 2) = p ^ (p + 1) * p by rw [← pow_succ]] at hmul
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp_prime.pos _) hmul
    have hH_coatom := Subgroup.isCoatom_of_index_prime (by rw [hH_idx]; exact hp_prime)
    exact (maximalSubgroups_partition_of_prime_add_one_lt hp hG hcard (by omega)).2.2.2.1 H
      hH_coatom (fun heq ↦ hnot_le heq.le)
  | d + 1, G, _, hG, hcard, H, hH_lt, hH_card, hnot_le => by
    have hp_prime : p.Prime := Fact.out
    have : Finite G := hG.finite
    have : Group.IsNilpotent G := hG.isNilpotent
    obtain ⟨M, hM_coatom, hHM⟩ := (IsCoatomic.eq_top_or_exists_le_coatom H).resolve_left hH_lt.ne
    have hM_max : IsMaximalClassPGroup p M :=
      (maximalSubgroups_partition_of_prime_add_one_lt hp hG hcard (by omega)).2.2.2.1 M
        hM_coatom (fun heq ↦ hnot_le (heq ▸ hHM))
    rcases eq_or_lt_of_le hHM with rfl | hH_lt_M
    · exact hM_max
    · have hcard_gt : p ^ 4 < Nat.card G :=
        hcard ▸ Nat.pow_lt_pow_right hp_prime.one_lt (by omega)
      have hM1_eq :=
        (firstTwoStepCentralizer_coatom_eq_frattini_and_inf hG hcard_gt hM_coatom hM_max).2.2.2.2
      obtain ⟨_, hM_idx⟩ := hG.isPGroup.normal_and_index_eq_prime_of_isCoatom hM_coatom
      have hM_card : Nat.card ↥M = p ^ (p + 2 + d) := by
        have hmul := M.card_mul_index
        rw [hcard, hM_idx, show p + 2 + (d + 1) = (p + 2 + d) + 1 by omega, pow_succ] at hmul
        exact Nat.eq_of_mul_eq_mul_right hp_prime.pos hmul
      let H' : Subgroup ↥M := H.subgroupOf M
      have hH'_lt : H' < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hH_lt_M.ne <|
        le_antisymm hHM fun x hxM ↦ (by
          change (⟨x, hxM⟩ : ↥M) ∈ H'; exact htop.symm ▸ Subgroup.mem_top _)
      have hH'_card : p ^ p < Nat.card ↥H' := by
        rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHM).toEquiv]
      have hH'_not_le : ¬ H' ≤ Group.firstTwoStepCentralizer ↥M := fun hle ↦
        hnot_le fun x hxH ↦ by
          have hx_map : x ∈ (Group.firstTwoStepCentralizer ↥M).map M.subtype :=
            Subgroup.mem_map.mpr ⟨⟨x, hHM hxH⟩, hle hxH, rfl⟩
          rw [hM1_eq] at hx_map; exact hx_map.1
      exact (odd_inductive_aux hp d hM_max hM_card hH'_lt hH'_card hH'_not_le).of_mulEquiv
        (Subgroup.subgroupOfEquivOfLe hHM)

/-- Inductive proof over maximal subgroups for odd primes $p > 2$: if $G$ is a maximal-class
$p$-group of order $p^m > p^{p+1}$ and $H < G$ satisfies $|H| > p^p$ and
$H \nleq \mathrm{firstTwoStepCentralizer}(G)$, then $H$ is of maximal class. -/
theorem isMaximalClassPGroup_of_pow_prime_lt_odd_inductive.{u} {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {m : ℕ} (hm : p + 1 < m) {G : Type u} [Group G] (hG : IsMaximalClassPGroup p G)
    (hcard : Nat.card G = p ^ m) {H : Subgroup G} (hH_lt : H < ⊤)
    (hH_card : p ^ p < Nat.card ↥H) (hnot_le : ¬ H ≤ Group.firstTwoStepCentralizer G) :
    IsMaximalClassPGroup p H :=
  odd_inductive_aux hp (m - (p + 2)) hG
    (by rwa [show p + 2 + (m - (p + 2)) = m by omega]) hH_lt hH_card hnot_le

private lemma exists_orderOf_eq_exponent_of_isPGroup {p : ℕ} [Fact p.Prime] {P : Type*} [Group P]
    [Finite P] (hP : IsPGroup p P) : ∃ x : P, orderOf x = Monoid.exponent P := by
  have hp : p.Prime := Fact.out
  let _ := Fintype.ofFinite P
  obtain ⟨x, -, hx_max⟩ := Finset.exists_max_image (Finset.univ : Finset P)
    (fun z : P ↦ orderOf z) ⟨(1 : P), Finset.mem_univ (1 : P)⟩
  obtain ⟨r, hr⟩ := hP x
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hr)
  refine ⟨x, Nat.dvd_antisymm (Monoid.order_dvd_exponent x) ?_⟩
  refine Monoid.exponent_dvd_of_forall_pow_eq_one fun y ↦ ?_
  obtain ⟨s, hs⟩ := hP y
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hs)
  have hab := (Nat.pow_le_pow_iff_right hp.one_lt).mp (ha ▸ hb ▸ hx_max y (Finset.mem_univ y))
  exact orderOf_dvd_iff_pow_eq_one.mp (ha ▸ hb ▸ Nat.pow_dvd_pow p hab)

/-- In a maximal-class $p$-group $G$ of order $p^m$ ($p + 1 < m$), every $x \in G$ of order
$\ge p^3$ belongs to `Group.firstTwoStepCentralizer G`. -/
theorem mem_firstTwoStepCentralizer_of_prime_cube_le_orderOf' {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] (hG : IsMaximalClassPGroup p G) {m : ℕ} (hcard : Nat.card G = p ^ m)
    (hm : p + 1 < m) {x : G} (hx : p ^ 3 ≤ orderOf x) : x ∈ Group.firstTwoStepCentralizer G := by
  have hp : p.Prime := Fact.out
  let H := Subgroup.zpowers x
  have hH_card : p ^ 2 < Nat.card ↥H :=
    Nat.card_zpowers x ▸ lt_of_lt_of_le (Nat.pow_lt_pow_right hp.one_lt (by decide)) hx
  have hH_ab : IsMulCommutative ↥H := ⟨⟨(IsCyclic.commGroup (α := ↥H)).mul_comm⟩⟩
  exact ((le_firstTwoStepCentralizer_or_isMaximalClassPGroup_of_prime_sq_lt' hG hcard hm
    hH_card).resolve_right fun hmax ↦ hmax.not_isMulCommutative hH_ab) (Subgroup.mem_zpowers x)

/-- In a maximal-class $p$-group $G$ of order $|G| > p^{p+1}$, every $x \in G$ of order $\ge p^3$
belongs to `Group.firstTwoStepCentralizer G`. -/
theorem mem_firstTwoStepCentralizer_of_prime_cube_le_orderOf {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] (hG : IsMaximalClassPGroup p G) (hcard_gt : p ^ (p + 1) < Nat.card G) {x : G}
    (hx : p ^ 3 ≤ orderOf x) : x ∈ Group.firstTwoStepCentralizer G := by
  obtain ⟨m, -, hcard, -⟩ := isMaximalClassPGroup_iff.mp hG
  exact mem_firstTwoStepCentralizer_of_prime_cube_le_orderOf' hG hcard
    ((Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp (hcard ▸ hcard_gt)) hx

/-- In a maximal-class $p$-group $G$ of order $p^m$ ($p + 1 < m$),
`Monoid.exponent (Group.firstTwoStepCentralizer G) = Monoid.exponent G`. -/
theorem exponent_firstTwoStepCentralizer_eq_exponent' {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsMaximalClassPGroup p G) {m : ℕ} (hcard : Nat.card G = p ^ m) (hm : p + 1 < m) :
    Monoid.exponent (Group.firstTwoStepCentralizer G) = Monoid.exponent G := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  let G₁ := Group.firstTwoStepCentralizer G
  have hdvd1 : Monoid.exponent G₁ ∣ Monoid.exponent G :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun u ↦
      Subtype.ext (by simpa using Monoid.pow_exponent_eq_one (u : G))
  obtain ⟨x, hx_exp⟩ := exists_orderOf_eq_exponent_of_isPGroup hG.isPGroup
  refine Nat.dvd_antisymm hdvd1 ?_
  by_cases hge : p ^ 3 ≤ orderOf x
  · let y : ↥G₁ := ⟨x, mem_firstTwoStepCentralizer_of_prime_cube_le_orderOf' hG hcard hm hge⟩
    have hy_ord : orderOf y = orderOf x :=
      (orderOf_injective G₁.subtype G₁.subtype_injective y).symm
    rw [← hx_exp, ← hy_ord]; exact Monoid.order_dvd_exponent y
  · obtain ⟨r, hr⟩ := hG.isPGroup x
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hr)
    have hk_le : k ≤ 2 := by
      by_contra hk3; exact hge (hk ▸ Nat.pow_le_pow_right hp.pos (by omega : 3 ≤ k))
    have hexp_dvd_p2 : Monoid.exponent G ∣ p ^ 2 := hx_exp ▸ hk ▸ Nat.pow_dvd_pow p hk_le
    rcases eq_or_lt_of_le hp.two_le with rfl | hp2
    · exfalso
      have : IsCyclic ↥G₁ := hG.isCyclic_firstTwoStepCentralizer_of_two hcard (by omega)
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := ↥G₁)
      have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun u _ ↦ hg u
      have hg_ord : orderOf (g : G) = 2 ^ (m - 1) := by
        refine (orderOf_injective G₁.subtype G₁.subtype_injective g).trans ?_
        rw [← Nat.card_zpowers, htop, Subgroup.card_top,
          hG.natCard_firstTwoStepCentralizer hcard (by omega)]
      have hdvd_x : orderOf (g : G) ∣ orderOf x := hx_exp ▸ Monoid.order_dvd_exponent (g : G)
      exact hge ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m - 1)).trans
        (hg_ord ▸ Nat.le_of_dvd (orderOf_pos x) hdvd_x))
    · exact dvd_trans hexp_dvd_p2 (hG.prime_sq_dvd_exponent_firstTwoStepCentralizer hp2 hcard hm)

/-- In a maximal-class $p$-group $G$ of order $|G| > p^{p+1}$,
`Monoid.exponent (Group.firstTwoStepCentralizer G) = Monoid.exponent G`. -/
theorem exponent_firstTwoStepCentralizer_eq_exponent {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsMaximalClassPGroup p G) (hcard_gt : p ^ (p + 1) < Nat.card G) :
    Monoid.exponent (Group.firstTwoStepCentralizer G) = Monoid.exponent G := by
  obtain ⟨m, -, hcard, -⟩ := isMaximalClassPGroup_iff.mp hG
  exact exponent_firstTwoStepCentralizer_eq_exponent' hG hcard
    ((Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp (hcard ▸ hcard_gt))

/-- Joint intended-domain witness on `CyclotomicThreeFive` ($p = 3 > 2$, $|G| = 3^5 > 3^{3+1}$):
instantiates maximal-subgroup partition into $G_1$ and $3$ maximal-class maximal subgroups, a
proper subgroup $M < G$ of order $3^4 > 3^3 > 3^2$ outside $G_1$ with
$M_1 = \Phi(G) = G_1 \cap M$, and $\exp(G_1) = \exp(G)$. -/
theorem cyclotomicThreeFive_section_four_witness :
    let G := CyclotomicThreeFive
    IsMaximalClassPGroup 3 G ∧ Nat.card G = 3 ^ 5 ∧ 3 ^ (3 + 1) < Nat.card G ∧
      Nat.card {M : Subgroup G | IsCoatom M} = 4 ∧
      Nat.card {M : Subgroup G | IsCoatom M ∧ IsMaximalClassPGroup 3 M} = 3 ∧
      (∃ M : Subgroup G, M < ⊤ ∧ 3 ^ 3 < Nat.card ↥M ∧ 3 ^ 2 < Nat.card ↥M ∧
          ¬ M ≤ Group.firstTwoStepCentralizer G ∧ IsMaximalClassPGroup 3 M ∧
          (Group.firstTwoStepCentralizer M).map M.subtype = frattini G ∧
          (Group.firstTwoStepCentralizer M).map M.subtype =
            Group.firstTwoStepCentralizer G ⊓ M) ∧
      Monoid.exponent (Group.firstTwoStepCentralizer G) = Monoid.exponent G ∧
      (∀ x : G, 3 ^ 3 ≤ orderOf x → x ∈ Group.firstTwoStepCentralizer G) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let G := CyclotomicThreeFive
  have hG := isMaximalClassPGroup_three_cyclotomicThreeFive
  have hcard := natCard_cyclotomicThreeFive
  have hcard_gt : 3 ^ (3 + 1) < Nat.card G := by rw [hcard]; decide
  obtain ⟨-, hG1_not_max, hcnt_all, -, hcnt_max⟩ :=
    maximalSubgroups_partition_of_prime_add_one_lt (by decide : 2 < 3) hG hcard (by decide)
  obtain ⟨⟨M, hM_coatom, hM_max⟩⟩ :
      Nonempty {M : Subgroup G | IsCoatom M ∧ IsMaximalClassPGroup 3 M} :=
    (Nat.card_pos_iff.mp (by rw [hcnt_max]; decide)).1
  have : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨_, hM_idx⟩ := hG.isPGroup.normal_and_index_eq_prime_of_isCoatom hM_coatom
  have hM_card : Nat.card ↥M = 3 ^ 4 := by
    have hmul := M.card_mul_index; rw [hcard, hM_idx] at hmul; omega
  have hM_not_le : ¬ M ≤ Group.firstTwoStepCentralizer G := fun hle ↦ by
    have hM_ne : M ≠ Group.firstTwoStepCentralizer G := fun heq ↦
      hG1_not_max (hM_max.of_mulEquiv (subgroupMulEquivOfEq heq))
    exact hG.firstTwoStepCentralizer_ne_top hcard (by decide)
      (hM_coatom.2 _ (lt_of_le_of_ne hle hM_ne))
  have hcompat := firstTwoStepCentralizer_coatom_eq_frattini_and_inf hG
    (by rw [hcard]; decide) hM_coatom hM_max
  exact ⟨hG, hcard, hcard_gt, hcnt_all, hcnt_max,
    ⟨M, lt_top_iff_ne_top.mpr hM_coatom.1, by rw [hM_card]; decide, by rw [hM_card]; decide,
      hM_not_le, hM_max, hcompat.2.2.1, hcompat.2.2.2.2⟩,
    exponent_firstTwoStepCentralizer_eq_exponent hG hcard_gt,
    fun _ hx ↦ mem_firstTwoStepCentralizer_of_prime_cube_le_orderOf hG hcard_gt hx⟩

/-- Even-prime element-order witness on `DihedralGroup 16` ($p = 2$, $|G| = 2^5 > 2^{2+1}$):
`DihedralGroup.r 1` has order $16 \ge 2^3$, witnessing `2 ^ 3 ≤ orderOf x` inside
`Group.firstTwoStepCentralizer G` together with $\exp(G_1) = \exp(G)$. -/
theorem dihedral_sixteen_exercise_witness :
    let G := DihedralGroup 16
    IsMaximalClassPGroup 2 G ∧ 2 ^ (2 + 1) < Nat.card G ∧
      2 ^ 3 ≤ orderOf (DihedralGroup.r 1 : G) ∧
      (DihedralGroup.r 1 : G) ∈ Group.firstTwoStepCentralizer G ∧
      Monoid.exponent (Group.firstTwoStepCentralizer G) = Monoid.exponent G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let G := DihedralGroup 16
  have hG : IsMaximalClassPGroup 2 G := by
    simpa using isMaximalClassPGroup_two_dihedralGroup_two_pow (m := 4) (by decide)
  have hcard_gt : 2 ^ (2 + 1) < Nat.card G := by rw [DihedralGroup.nat_card]; decide
  have hord : 2 ^ 3 ≤ orderOf (DihedralGroup.r 1 : G) := by
    rw [DihedralGroup.orderOf_r_one]; decide
  exact ⟨hG, hcard_gt, hord,
    mem_firstTwoStepCentralizer_of_prime_cube_le_orderOf hG hcard_gt hord,
    exponent_firstTwoStepCentralizer_eq_exponent hG hcard_gt⟩

end Papers.arxiv_2006_15737

end
