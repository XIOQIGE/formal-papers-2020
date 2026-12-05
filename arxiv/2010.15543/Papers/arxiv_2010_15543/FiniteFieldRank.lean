module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Sala, Daniele Taufer, "The
   group structure of elliptic curves over Z/NZ", arXiv:2010.15543,
   https://arxiv.org/abs/2010.15543, DOI: https://doi.org/10.1515/jmc-2023-0025. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Fintype.Option
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.RootsOfUnity

/-!
# Finite Abelian Group Rank, Hasse Intervals, and Finite-Field Elliptic Curves

This module develops the finite-field and abelian-group prerequisites for Section 4 of
*The group structure of elliptic curves over $\mathbb{Z}/N\mathbb{Z}$* (`arXiv:2010.15543`,
Massimiliano Sala and Daniele Taufer), proved entirely under standard Lean axioms.

## Main declarations

* `addGroupRank`, `addGroupRank_def`, `exists_closure_range_eq_top_of_finite`,
  `addGroupRank_le_of_closure_eq_top`, `addGroupRank_congr`, `addGroupRank_eq_zero_iff`,
  `addGroupRank_le_one_iff_isAddCyclic`, `addGroupRank_eq_one_iff`, `addGroupRank_prod_le`,
  `addGroupRank_pi_le`: minimum generating rank of finite additive abelian groups.
* `natCard_torsionBy_prime_le_pow_addGroupRank`,
  `addGroupRank_le_of_forall_prime_natCard_torsionBy_le`,
  `natCard_torsionBy_eq_pow_addGroupRank_of_isPGroup`, `addGroupRank_prod_of_isPGroup`,
  `addGroupRank_pi_of_isPGroup`, `addGroupRank_zmod_primePow`, `addGroupRank_zmod_prime`,
  `addGroupRank_prod_zmod_prime`, `addGroupRank_pi_zmod_prime`: prime-torsion bounds and exact
  additivity on finite abelian $p$-groups.
* `hassePrimeSet`, `hassePrimeSet_def`, `hassePrimeCount`, `hassePrimeCount_def`,
  `mem_hassePrimeSet_natCast_iff`, `hassePrimeCount_natCast_eq_card_filter`,
  `prime_self_mem_hassePrimeSet`, `one_le_hassePrimeCount`, `hasse_interval_symm`,
  `natCast_mem_hassePrimeSet_of_card_point_eq`: Definition 20 ($\mathcal{H}_p$) and Hasse-interval
  symmetry.
* `card_point_zmod_pos`, `hasse_bound_zmod`, `prime_dvd_card_point_zmod_iff`,
  `prime_dvd_card_point_zmod_iff_eq_of_seven_le`, `coprime_card_point_zmod_iff_ne_of_seven_le`:
  prime divisibility analysis of $\#E(\mathbb{F}_p)$.
* `natCard_torsionBy_prime_point_zmod_le_sq`, `addGroupRank_point_zmod_le_two`,
  `point_zmod_trichotomy_of_nsmul_eq_zero`, `eq_three_of_subsingleton_point_zmod`,
  `not_subsingleton_point_zmod_of_five_le`, `washington_prop_4_16_candidates`,
  `washington_prop_4_16`, `not_prime_sub_and_prime_add_of_five_le`,
  `eq_of_nonempty_addEquiv_prod_zmod_prime`: finite-field elliptic curve rank bound, exponent-$p$
  trichotomy, and Washington's Proposition 4.16.
* `hassePrimeSet_five`, `hassePrimeCount_five`, `hassePrimeSet_eleven`, `hassePrimeCount_eleven`,
  `hassePrimeSet_thirteen`, `hassePrimeCount_thirteen`, `not_prime_111_and_not_prime_133`,
  `prime_157`, `e_0_15_f157_addEquiv`, `prime_31`, `e_0_11_f31_addEquiv`: concrete witnesses for
  $p = 5, 11, 13$.

## Source correspondence

* Section 4, Definition 20 ($\mathcal{H}_p$, `main.tex` lines
  835–841): `hassePrimeSet`, `hassePrimeCount`.
* Section 4, finite-field elliptic curve rank bound, exponent-$p$ trichotomy, and Washington
  Proposition 4.16 (`main.tex` lines 832, 911–926): `addGroupRank_point_zmod_le_two`,
  `point_zmod_trichotomy_of_nsmul_eq_zero`, `washington_prop_4_16_candidates`,
  `washington_prop_4_16`, `not_prime_sub_and_prime_add_of_five_le`,
  `eq_of_nonempty_addEquiv_prod_zmod_prime`.
* Section 4, Examples 22 and 23 (`main.tex` lines 933–957): `hassePrimeCount_eleven`,
  `not_prime_111_and_not_prime_133`, `hassePrimeCount_thirteen`, `prime_157`,
  `e_0_15_f157_addEquiv` (along with the $p = 5$ witness `hassePrimeCount_five`, `prime_31`,
  `e_0_11_f31_addEquiv`).
-/

public section

namespace Papers.arxiv_2010_15543

open scoped DirectSum

/-! ### 1. Rank of a finite additive abelian group -/

/-- The minimum number of generators (rank) of an additive abelian group `G`. -/
noncomputable def addGroupRank (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {k : ℕ | ∃ g : Fin k → G, AddSubgroup.closure (Set.range g) = ⊤}

/-- Definitional unfolding of `addGroupRank`. -/
theorem addGroupRank_def (G : Type*) [AddCommGroup G] :
    addGroupRank G = sInf {k : ℕ | ∃ g : Fin k → G, AddSubgroup.closure (Set.range g) = ⊤} := by
  rfl

/-- Every finite additive abelian group is generated by `addGroupRank G` elements. -/
theorem exists_closure_range_eq_top_of_finite (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ g : Fin (addGroupRank G) → G, AddSubgroup.closure (Set.range g) = ⊤ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hne : {k : ℕ | ∃ g : Fin k → G, AddSubgroup.closure (Set.range g) = ⊤}.Nonempty := by
    refine ⟨Fintype.card G, (Fintype.equivFin G).symm, ?_⟩
    rw [(Fintype.equivFin G).symm.surjective.range_eq]
    exact AddSubgroup.closure_univ
  exact Nat.sInf_mem hne

/-- Any generating family of length `k` bounds `addGroupRank G` above by `k`. -/
theorem addGroupRank_le_of_closure_eq_top {G : Type*} [AddCommGroup G] {k : ℕ}
    (g : Fin k → G) (hg : AddSubgroup.closure (Set.range g) = ⊤) :
    addGroupRank G ≤ k :=
  Nat.sInf_le ⟨g, hg⟩

/-- Isomorphic additive abelian groups have the same rank. -/
theorem addGroupRank_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    addGroupRank G = addGroupRank H := by
  rw [addGroupRank_def, addGroupRank_def]
  congr 1; ext k
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨e ∘ g, ?_⟩
    rw [Set.range_comp]
    change AddSubgroup.closure (e.toAddMonoidHom '' Set.range g) = ⊤
    rw [← AddMonoidHom.map_closure e.toAddMonoidHom, hg]
    exact AddSubgroup.map_top_of_surjective e.toAddMonoidHom e.surjective
  · rintro ⟨g, hg⟩
    refine ⟨e.symm ∘ g, ?_⟩
    rw [Set.range_comp]
    change AddSubgroup.closure (e.symm.toAddMonoidHom '' Set.range g) = ⊤
    rw [← AddMonoidHom.map_closure e.symm.toAddMonoidHom, hg]
    exact AddSubgroup.map_top_of_surjective e.symm.toAddMonoidHom e.symm.surjective

/-- A finite additive abelian group has rank `0` if and only if it is trivial (`Subsingleton`). -/
@[simp]
theorem addGroupRank_eq_zero_iff {G : Type*} [AddCommGroup G] [Finite G] :
    addGroupRank G = 0 ↔ Subsingleton G := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := exists_closure_range_eq_top_of_finite G
    have hrange : Set.range g = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i, _⟩ ↦
      Fin.elim0 (h ▸ i)
    rw [hrange, AddSubgroup.closure_empty] at hg
    refine ⟨fun a b ↦ ?_⟩
    have ha : a = 0 := AddSubgroup.mem_bot.mp (hg ▸ AddSubgroup.mem_top a)
    have hb : b = 0 := AddSubgroup.mem_bot.mp (hg ▸ AddSubgroup.mem_top b)
    exact ha.trans hb.symm
  · intro h
    refine Nat.eq_zero_of_le_zero (addGroupRank_le_of_closure_eq_top Fin.elim0 ?_)
    ext x; simp only [AddSubgroup.mem_top, iff_true]
    rw [Subsingleton.elim x 0]; exact zero_mem _

/-- A finite additive abelian group has rank at most `1` if and only if it is cyclic. -/
theorem addGroupRank_le_one_iff_isAddCyclic {G : Type*} [AddCommGroup G] [Finite G] :
    addGroupRank G ≤ 1 ↔ IsAddCyclic G := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := exists_closure_range_eq_top_of_finite G
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
    · have _ : Subsingleton G := addGroupRank_eq_zero_iff.mp h0
      exact ⟨0, fun x ↦ ⟨0, by simp [Subsingleton.elim x 0]⟩⟩
    · refine ⟨g ⟨0, by omega⟩, fun x ↦ ?_⟩
      have hrange : Set.range g = {g ⟨0, by omega⟩} := by
        ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ congrArg g (Fin.ext (by omega)),
          fun hy ↦ ⟨⟨0, by omega⟩, hy.symm⟩⟩
      rw [hrange, ← AddSubgroup.zmultiples_eq_closure] at hg
      have hx : x ∈ AddSubgroup.zmultiples (g ⟨0, by omega⟩) := hg ▸ AddSubgroup.mem_top x
      exact hx
  · rintro ⟨a, ha⟩
    refine addGroupRank_le_of_closure_eq_top (fun _ : Fin 1 ↦ a) ?_
    ext x; simp only [AddSubgroup.mem_top, iff_true]
    obtain ⟨n, rfl⟩ := ha x
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨0, rfl⟩)) n

/-- A finite additive abelian group has rank `1` if and only if it is nontrivial and cyclic. -/
theorem addGroupRank_eq_one_iff {G : Type*} [AddCommGroup G] [Finite G] :
    addGroupRank G = 1 ↔ IsAddCyclic G ∧ Nontrivial G := by
  rw [← addGroupRank_le_one_iff_isAddCyclic, ← not_subsingleton_iff_nontrivial,
    ← addGroupRank_eq_zero_iff]
  omega

/-- The rank of a product of finite additive abelian groups is at most the sum of their ranks. -/
theorem addGroupRank_prod_le {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Finite G] [Finite H] :
    addGroupRank (G × H) ≤ addGroupRank G + addGroupRank H := by
  obtain ⟨g₁, hg₁⟩ := exists_closure_range_eq_top_of_finite G
  obtain ⟨g₂, hg₂⟩ := exists_closure_range_eq_top_of_finite H
  let g : Fin (addGroupRank G + addGroupRank H) → G × H :=
    Fin.append (fun i ↦ (g₁ i, 0)) (fun j ↦ (0, g₂ j))
  refine addGroupRank_le_of_closure_eq_top g ?_
  ext ⟨x, y⟩; simp only [AddSubgroup.mem_top, iff_true]
  have hx : (x, (0 : H)) ∈ AddSubgroup.closure (Set.range g) := by
    have hle : AddSubgroup.closure (Set.range g₁) ≤
        (AddSubgroup.closure (Set.range g)).comap (AddMonoidHom.inl G H) := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact AddSubgroup.subset_closure ⟨Fin.castAdd _ i, by simp [g, Fin.append_left]⟩
    exact hle (hg₁ ▸ AddSubgroup.mem_top x)
  have hy : ((0 : G), y) ∈ AddSubgroup.closure (Set.range g) := by
    have hle : AddSubgroup.closure (Set.range g₂) ≤
        (AddSubgroup.closure (Set.range g)).comap (AddMonoidHom.inr G H) := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      exact AddSubgroup.subset_closure ⟨Fin.natAdd _ j, by simp [g, Fin.append_right]⟩
    exact hle (hg₂ ▸ AddSubgroup.mem_top y)
  simpa using add_mem hx hy

private def piFinSuccAddEquiv {n : ℕ} (G : Fin (n + 1) → Type*) [∀ i, AddCommGroup (G i)] :
    (∀ i : Fin (n + 1), G i) ≃+ G 0 × (∀ i : Fin n, G i.succ) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := funext (Fin.cases rfl fun _ ↦ rfl)
  right_inv p := by ext <;> simp
  map_add' _ _ := rfl

private def piReindexAddEquiv {ι κ : Type*} (e : ι ≃ κ) (G : ι → Type*)
    [∀ i, AddCommGroup (G i)] :
    (∀ i, G i) ≃+ (∀ j, G (e.symm j)) where
  toFun f j := f (e.symm j)
  invFun f i := cast (congrArg G (e.symm_apply_apply i)) (f (e i))
  left_inv f := funext fun i ↦
    eq_of_heq ((cast_heq _ _).trans (congr_arg_heq f (e.symm_apply_apply i)))
  right_inv f := funext fun j ↦
    eq_of_heq ((cast_heq _ _).trans (congr_arg_heq f (e.apply_symm_apply j)))
  map_add' _ _ := rfl

private lemma addGroupRank_pi_fin_le :
    ∀ (n : ℕ) (G : Fin n → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)],
      addGroupRank (∀ i, G i) ≤ ∑ i, addGroupRank (G i)
  | 0, G, _, _ => by
      have : Subsingleton (∀ i : Fin 0, G i) := ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
      simp [addGroupRank_eq_zero_iff.mpr this]
  | n + 1, G, _, _ => by
      rw [addGroupRank_congr (piFinSuccAddEquiv G), Fin.sum_univ_succ]
      exact addGroupRank_prod_le.trans
        (Nat.add_le_add_left (addGroupRank_pi_fin_le n (fun i ↦ G i.succ)) _)

/-- The rank of a finite product of finite additive abelian groups is at most the sum of their
ranks. -/
theorem addGroupRank_pi_le {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)] :
    addGroupRank (∀ i, G i) ≤ ∑ i, addGroupRank (G i) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [addGroupRank_congr (piReindexAddEquiv e G)]
  exact (addGroupRank_pi_fin_le _ _).trans_eq (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl)

private lemma val_add_nsmul_eq {G : Type*} [AddCommGroup G] {p : ℕ} [NeZero p]
    {P : G} (hP : p • P = 0) (a b : ZMod p) :
    (a + b).val • P = a.val • P + b.val • P := by
  rw [ZMod.val_add, ← add_nsmul]
  have hdiv := Nat.div_add_mod (a.val + b.val) p
  have h0 : (p * ((a.val + b.val) / p)) • P = 0 := by rw [mul_nsmul, hP, smul_zero]
  have h1 : (a.val + b.val) • P = ((a.val + b.val) % p) • P := by
    conv_lhs => rw [← hdiv, add_nsmul, h0, zero_add]
  exact h1.symm

private lemma val_mul_nsmul_eq {G : Type*} [AddCommGroup G] {p : ℕ}
    {P : G} (hP : p • P = 0) (a b : ZMod p) :
    (a * b).val • P = a.val • (b.val • P) := by
  rw [ZMod.val_mul, mul_comm a.val b.val, ← mul_nsmul]
  have hdiv := Nat.div_add_mod (b.val * a.val) p
  have h0 : (p * ((b.val * a.val) / p)) • P = 0 := by rw [mul_nsmul, hP, smul_zero]
  have h1 : (b.val * a.val) • P = ((b.val * a.val) % p) • P := by
    conv_lhs => rw [← hdiv, add_nsmul, h0, zero_add]
  exact h1.symm

private lemma natCard_quotient_eq_natCard_ker {G : Type*} [AddCommGroup G] [Finite G]
    (μ : G →+ G) :
    Nat.card (G ⧸ μ.range) = Nat.card μ.ker := by
  have h1 : Nat.card μ.ker * Nat.card (G ⧸ μ.ker) = Nat.card G := by
    simpa [AddSubgroup.index] using AddSubgroup.card_mul_index μ.ker
  have h2 : Nat.card μ.range * Nat.card (G ⧸ μ.range) = Nat.card G := by
    simpa [AddSubgroup.index] using AddSubgroup.card_mul_index μ.range
  have h3 : Nat.card (G ⧸ μ.ker) = Nat.card μ.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange μ).toEquiv
  have hpos : 0 < Nat.card μ.range := Nat.card_pos
  rw [h3] at h1
  nlinarith

/-- For any prime `p` and finite additive abelian group `G`, the `p`-torsion subgroup has
cardinality at most `p ^ addGroupRank G`. -/
theorem natCard_torsionBy_prime_le_pow_addGroupRank {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) :
    Nat.card (AddSubgroup.torsionBy G (p : ℤ)) ≤ p ^ addGroupRank G := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  let μ : G →+ G := nsmulAddMonoidHom p
  have hker : AddSubgroup.torsionBy G (p : ℤ) = μ.ker := by ext x; simp [μ]
  rw [hker, ← natCard_quotient_eq_natCard_ker μ]
  let _ : Module (ZMod p) (G ⧸ μ.range) :=
    QuotientAddGroup.zmodModule (H := μ.range) fun x ↦ ⟨x, rfl⟩
  obtain ⟨g, hg⟩ := exists_closure_range_eq_top_of_finite G
  let L : (Fin (addGroupRank G) → ZMod p) →+ (G ⧸ μ.range) :=
    { toFun := fun v ↦ ∑ i, v i • (QuotientAddGroup.mk (g i) : G ⧸ μ.range)
      map_zero' := by simp
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib] }
  have hsurj : Function.Surjective L := fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hle : AddSubgroup.closure (Set.range g) ≤
        L.range.comap (QuotientAddGroup.mk' μ.range) := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, by simp [L]⟩
    exact hle (hg ▸ AddSubgroup.mem_top x)
  simpa [Nat.card_fun, Nat.card_zmod, Nat.card_fin] using Nat.card_le_card_of_surjective L hsurj

private lemma isAddCyclic_pi_zmod_of_pairwise_coprime {α : Type*} [Finite α]
    (m : α → ℕ) (hcop : Pairwise fun a b ↦ (m a).Coprime (m b)) :
    IsAddCyclic (∀ a : α, ZMod (m a)) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  suffices ∀ (s : Finset α),
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → (m a).Coprime (m b)) →
      Nonempty ((∀ a : ↥s, ZMod (m a.1)) ≃+ ZMod (∏ a ∈ s, m a)) by
    obtain ⟨e⟩ := this Finset.univ fun a _ b _ hab ↦ hcop hab
    let e0 : (∀ a : α, ZMod (m a)) ≃+ (∀ a : ↥(Finset.univ : Finset α), ZMod (m a.1)) :=
      { toFun := fun f a ↦ f a.1, invFun := fun f a ↦ f ⟨a, Finset.mem_univ a⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    obtain ⟨g, hg⟩ := (inferInstance : IsAddCyclic (ZMod (∏ a : α, m a)))
    refine ⟨(e0.trans e).symm g, fun x ↦ ?_⟩
    obtain ⟨n, hn⟩ := hg ((e0.trans e) x)
    exact ⟨n, by dsimp only at hn ⊢; rw [← map_zsmul, hn, AddEquiv.symm_apply_apply]⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro _
      have hsub : Subsingleton (ZMod (∏ a ∈ (∅ : Finset α), m a)) := by
        rw [Finset.prod_empty]; infer_instance
      exact ⟨{
        toFun := fun _ ↦ 0, invFun := fun _ a ↦ absurd a.2 (Finset.notMem_empty _),
        left_inv := fun _ ↦ funext fun a ↦ absurd a.2 (Finset.notMem_empty _),
        right_inv := fun _ ↦ @Subsingleton.elim _ hsub _ _,
        map_add' := fun _ _ ↦ (add_zero 0).symm }⟩
  | @insert a s ha ih =>
      intro hpair
      obtain ⟨es⟩ := ih fun x hx y hy hxy ↦
        hpair x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
      have hcop_a : (m a).Coprime (∏ b ∈ s, m b) :=
        Nat.Coprime.prod_right fun b hb ↦
          hpair a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
            fun h ↦ ha (h ▸ hb)
      let esplit : (∀ x : ↥(insert a s), ZMod (m x.1)) ≃+
          ZMod (m a) × (∀ x : ↥s, ZMod (m x.1)) :=
        { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a s⟩,
            fun x ↦ f ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
          invFun := fun p x ↦ if h : x.1 = a then cast (congrArg (fun t ↦ ZMod (m t)) h.symm) p.1
            else p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
          left_inv := fun f ↦ by
            ext ⟨x, hx⟩; by_cases h : x = a
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨_, _⟩ ↦ by
            ext
            · simp
            · rename_i y; have hy : y.1 ≠ a := fun h ↦ ha (h ▸ y.2); simp [hy]
          map_add' := fun _ _ ↦ rfl }
      rw [Finset.prod_insert ha]
      exact ⟨(esplit.trans (AddEquiv.prodCongr (AddEquiv.refl _) es)).trans
        (ZMod.chineseRemainder hcop_a).toAddEquiv.symm⟩

private lemma prime_pow_card_filter_le_torsionBy {ι : Type*} [Fintype ι]
    (p e : ι → ℕ) (hp : ∀ i, (p i).Prime) (he : ∀ i, 1 ≤ e i) (l : ℕ) (hl : l.Prime) :
    l ^ (Finset.univ.filter fun i : ι ↦ p i = l).card ≤
      Nat.card (AddSubgroup.torsionBy (∀ i : ι, ZMod (p i ^ e i)) (l : ℤ)) := by
  classical
  have _ : Fact l.Prime := ⟨hl⟩
  have _ : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let S := Finset.univ.filter fun i : ι ↦ p i = l
  let φ : (S → ZMod l) → AddSubgroup.torsionBy (∀ i : ι, ZMod (p i ^ e i)) (l : ℤ) :=
    fun f ↦ ⟨fun i ↦ if hi : p i = l then
        (((f ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).val *
          l ^ (e i - 1) : ℕ) : ZMod (p i ^ e i))
      else 0, by
      rw [AddSubgroup.torsionBy.nsmul_iff]; ext i
      simp only [Pi.smul_apply, Pi.zero_apply]
      by_cases hi : p i = l
      · simp only [dite_eq_left hi, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        let a := (f ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).val
        change p i ^ e i ∣ l * (a * l ^ (e i - 1))
        rw [hi]
        exact ⟨a, by
          calc l * (a * l ^ (e i - 1)) = (l ^ (e i - 1) * l) * a := by ring
            _ = l ^ e i * a := by rw [← pow_succ, Nat.sub_add_cancel (he i)]⟩
      · simp [dite_eq_right hi]⟩
  have hinj : Function.Injective φ := fun f g hfg ↦ by
    ext ⟨i, hi⟩
    have hpi : p i = l := (Finset.mem_filter.mp hi).2
    have hval := congrFun (congrArg Subtype.val hfg) i
    simp only [φ, dite_eq_left hpi] at hval
    have hmod : (f ⟨i, hi⟩).val * l ^ (e i - 1) ≡ (g ⟨i, hi⟩).val * l ^ (e i - 1) [MOD l ^ e i] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (hpi ▸ hval)
    rw [show l ^ e i = l * l ^ (e i - 1) by rw [← pow_succ', Nat.sub_add_cancel (he i)],
      Nat.modEq_iff_dvd] at hmod
    have hdvd : (l : ℤ) ∣ ((g ⟨i, hi⟩).val : ℤ) - ((f ⟨i, hi⟩).val : ℤ) :=
      (mul_dvd_mul_iff_right (Nat.cast_ne_zero.mpr (pow_ne_zero _ hl.ne_zero))).mp
        (by simpa [sub_mul] using hmod)
    have hltf : (f ⟨i, hi⟩).val < l := ZMod.val_lt _
    have hltg : (g ⟨i, hi⟩).val < l := ZMod.val_lt _
    obtain ⟨c, hc⟩ := hdvd
    have hc0 : c = 0 := by nlinarith
    subst hc0
    exact ZMod.val_injective l (by omega)
  have hcardS : Nat.card (S → ZMod l) = l ^ S.card := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact hcardS ▸ Nat.card_le_card_of_injective φ hinj

private lemma natCard_torsionBy_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (n : ℕ) :
    Nat.card (AddSubgroup.torsionBy G (n : ℤ)) = Nat.card (AddSubgroup.torsionBy H (n : ℤ)) :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨e x.1, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero]⟩
      invFun := fun x ↦ ⟨e.symm x.1, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply _) }

/-- If every prime-torsion subgroup `G[l]` of a finite additive abelian group `G` has order at
most `l ^ r`, then `addGroupRank G ≤ r`. -/
theorem addGroupRank_le_of_forall_prime_natCard_torsionBy_le {G : Type*} [AddCommGroup G]
    [Finite G] {r : ℕ}
    (h : ∀ l : ℕ, l.Prime → Nat.card (AddSubgroup.torsionBy G (l : ℤ)) ≤ l ^ r) :
    addGroupRank G ≤ r := by
  classical
  obtain ⟨ι, _, p, hp, e, ⟨eG⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (G := G)
  let ι' := {i : ι // 1 ≤ e i}
  have _ : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let eDF := DirectSum.linearEquivFunOnFintype ℤ ι (fun i ↦ ZMod (p i ^ e i))
  let ePi : (⨁ i : ι, ZMod (p i ^ e i)) ≃+ (∀ i : ι', ZMod (p i.1 ^ e i.1)) :=
    { toFun := fun f i ↦ f i.1
      invFun := fun f ↦ eDF.symm fun i ↦ if hi : 1 ≤ e i then f ⟨i, hi⟩ else 0
      left_inv := fun f ↦ by
        ext i
        change (eDF (eDF.symm fun j ↦ if 1 ≤ e j then f j else 0)) i = f i
        rw [eDF.apply_symm_apply]
        by_cases hi : 1 ≤ e i
        · simp [hi]
        · have he0 : e i = 0 := by omega
          have hsub : Subsingleton (ZMod (p i ^ e i)) := by rw [he0, pow_zero]; infer_instance
          exact @Subsingleton.elim _ hsub _ _
      right_inv := fun f ↦ by
        ext ⟨i, hi⟩
        change (eDF (eDF.symm fun j ↦ if hj : 1 ≤ e j then f ⟨j, hj⟩ else 0)) i = f ⟨i, hi⟩
        rw [eDF.apply_symm_apply]
        simp [hi]
      map_add' := fun _ _ ↦ rfl }
  let eFull : G ≃+ (∀ i : ι', ZMod (p i.1 ^ e i.1)) := eG.trans ePi
  let S : ℕ → Finset ι' := fun q ↦ Finset.univ.filter fun j : ι' ↦ p j.1 = q
  have hcard_le : ∀ l : ℕ, l.Prime → Fintype.card (S l) ≤ r := fun l hl ↦ by
    have h1 := prime_pow_card_filter_le_torsionBy (fun i : ι' ↦ p i.1) (fun i : ι' ↦ e i.1)
      (fun i ↦ hp i.1) (fun i ↦ i.2) l hl
    have hle : (S l).card ≤ r :=
      (Nat.pow_le_pow_iff_right hl.one_lt).mp
        (h1.trans ((natCard_torsionBy_congr eFull l) ▸ h l hl))
    rwa [Fintype.card_coe]
  let slot : ι' → Fin r := fun i ↦
    Fin.castLE (hcard_le (p i.1) (hp i.1))
      (Fintype.equivFin (S (p i.1)) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)
  have hslot_eq : ∀ (q : ℕ) (hq : q.Prime) (i : ι') (hi : p i.1 = q),
      slot i = Fin.castLE (hcard_le q hq)
        (Fintype.equivFin (S q) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩) := by
    rintro q hq i rfl; rfl
  have hslot_inj : ∀ i j : ι', p i.1 = p j.1 → slot i = slot j → i = j := fun i j hpij hslot ↦ by
    rw [hslot_eq (p j.1) (hp j.1) i hpij, hslot_eq (p j.1) (hp j.1) j rfl] at hslot
    exact congrArg Subtype.val ((Fintype.equivFin (S (p j.1))).injective
      (Fin.castLE_injective _ hslot))
  let eBucket : (∀ i : ι', ZMod (p i.1 ^ e i.1)) ≃+
      (∀ t : Fin r, ∀ i : {i : ι' // slot i = t}, ZMod (p i.1.1 ^ e i.1.1)) :=
    { toFun := fun f _ i ↦ f i.1, invFun := fun f i ↦ f (slot i) ⟨i, rfl⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ by ext t ⟨i, hi⟩; subst hi; rfl,
      map_add' := fun _ _ ↦ rfl }
  rw [addGroupRank_congr (eFull.trans eBucket)]
  refine addGroupRank_pi_le.trans ?_
  calc ∑ t : Fin r, addGroupRank (∀ i : {i : ι' // slot i = t}, ZMod (p i.1.1 ^ e i.1.1))
      ≤ ∑ _t : Fin r, 1 := Finset.sum_le_sum fun t _ ↦
        addGroupRank_le_one_iff_isAddCyclic.mpr <|
          isAddCyclic_pi_zmod_of_pairwise_coprime _ fun a b hab ↦
            ((Nat.coprime_primes (hp a.1.1) (hp b.1.1)).mpr fun hpeq ↦
              hab (Subtype.ext (hslot_inj a.1 b.1 hpeq (a.2.trans b.2.symm)))).pow _ _
    _ = r := by simp

/-- On a finite additive abelian `p`-group `G`, the `p`-torsion subgroup has order exactly
`p ^ addGroupRank G`. -/
theorem natCard_torsionBy_eq_pow_addGroupRank_of_isPGroup {G : Type*} [AddCommGroup G]
    [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p (Multiplicative G)) :
    Nat.card (AddSubgroup.torsionBy G (p : ℤ)) = p ^ addGroupRank G := by
  have _ : Fact p.Prime := ⟨hp⟩
  refine le_antisymm (natCard_torsionBy_prime_le_pow_addGroupRank hp) ?_
  let T := AddSubgroup.torsionBy G (p : ℤ)
  let _ : Module (ZMod p) T := AddSubgroup.torsionBy.zmodModule
  have hTcard : p ^ Module.finrank (ZMod p) T = Nat.card T :=
    FiniteField.pow_finrank_eq_natCard p T
  rw [← hTcard]
  refine Nat.pow_le_pow_right hp.pos
    (addGroupRank_le_of_forall_prime_natCard_torsionBy_le fun l hl ↦ ?_)
  by_cases hlp : l = p
  · subst hlp; exact hTcard.symm.le
  · have hsub : Subsingleton (AddSubgroup.torsionBy G (l : ℤ)) := by
      refine ⟨fun a b ↦ Subtype.ext ?_⟩
      have kill : ∀ x : G, l • x = 0 → x = 0 := fun x hlx ↦ by
        obtain ⟨k, hk⟩ := hG (Multiplicative.ofAdd x)
        have hpk : p ^ k • x = 0 := hk
        have hord : addOrderOf x = 1 := Nat.eq_one_of_dvd_coprimes
          (((Nat.coprime_primes hl hp).mpr hlp).pow_right k)
          (addOrderOf_dvd_of_nsmul_eq_zero hlx) (addOrderOf_dvd_of_nsmul_eq_zero hpk)
        simpa [hord] using addOrderOf_nsmul_eq_zero (x := x)
      exact (kill a.1 (AddSubgroup.torsionBy.nsmul_iff.mp a.2)).trans
        (kill b.1 (AddSubgroup.torsionBy.nsmul_iff.mp b.2)).symm
    rw [Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨0⟩⟩]
    exact Nat.one_le_pow _ _ hl.pos

/-- Rank is additive on products of finite abelian `p`-groups. -/
theorem addGroupRank_prod_of_isPGroup {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Finite G] [Finite H] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p (Multiplicative G)) (hH : IsPGroup p (Multiplicative H)) :
    addGroupRank (G × H) = addGroupRank G + addGroupRank H := by
  have hGH : IsPGroup p (Multiplicative (G × H)) := fun x ↦ by
    obtain ⟨a, ha⟩ := hG (Multiplicative.ofAdd (Multiplicative.toAdd x).1)
    obtain ⟨b, hb⟩ := hH (Multiplicative.ofAdd (Multiplicative.toAdd x).2)
    have ha' : p ^ a • (Multiplicative.toAdd x).1 = 0 := ha
    have hb' : p ^ b • (Multiplicative.toAdd x).2 = 0 := hb
    refine ⟨a + b, ?_⟩
    change p ^ (a + b) • (Multiplicative.toAdd x) = 0
    exact Prod.ext
      (by
        change p ^ (a + b) • (Multiplicative.toAdd x).1 = 0
        rw [pow_add, mul_nsmul, ha', smul_zero])
      (by
        change p ^ (a + b) • (Multiplicative.toAdd x).2 = 0
        rw [pow_add, mul_comm, mul_nsmul, hb', smul_zero])
  have heq : AddSubgroup.torsionBy (G × H) (p : ℤ) ≃+
      AddSubgroup.torsionBy G (p : ℤ) × AddSubgroup.torsionBy H (p : ℤ) :=
    { toFun := fun x ↦ (⟨x.1.1, AddSubgroup.torsionBy.nsmul_iff.mpr <|
          congrArg Prod.fst (AddSubgroup.torsionBy.nsmul_iff.mp x.2)⟩,
        ⟨x.1.2, AddSubgroup.torsionBy.nsmul_iff.mpr <|
          congrArg Prod.snd (AddSubgroup.torsionBy.nsmul_iff.mp x.2)⟩)
      invFun := fun y ↦ ⟨(y.1.1, y.2.1), AddSubgroup.torsionBy.nsmul_iff.mpr <| Prod.ext
        (AddSubgroup.torsionBy.nsmul_iff.mp y.1.2)
        (AddSubgroup.torsionBy.nsmul_iff.mp y.2.2)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  refine Nat.pow_right_injective hp.two_le ?_
  dsimp only
  rw [← natCard_torsionBy_eq_pow_addGroupRank_of_isPGroup hp hGH,
    Nat.card_congr heq.toEquiv, Nat.card_prod,
    natCard_torsionBy_eq_pow_addGroupRank_of_isPGroup hp hG,
    natCard_torsionBy_eq_pow_addGroupRank_of_isPGroup hp hH, pow_add]

/-- Rank is additive on finite products of finite abelian `p`-groups. -/
theorem addGroupRank_pi_of_isPGroup {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)] {p : ℕ} (hp : p.Prime)
    (hG : ∀ i, IsPGroup p (Multiplicative (G i))) :
    addGroupRank (∀ i, G i) = ∑ i, addGroupRank (G i) := by
  have hPi : IsPGroup p (Multiplicative (∀ i, G i)) := fun f ↦ by
    have hch : ∀ i : ι, ∃ k, p ^ k • (Multiplicative.toAdd f) i = 0 :=
      fun i ↦ hG i (Multiplicative.ofAdd ((Multiplicative.toAdd f) i))
    choose k hk using hch
    refine ⟨Finset.univ.sup k, ?_⟩
    change p ^ (Finset.univ.sup k) • (Multiplicative.toAdd f) = 0
    ext i
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := k) (Finset.mem_univ i))
    change p ^ (Finset.univ.sup k) • (Multiplicative.toAdd f) i = 0
    rw [hd, pow_add, mul_nsmul, hk i, smul_zero]
  have heq : AddSubgroup.torsionBy (∀ i, G i) (p : ℤ) ≃
      (∀ i, AddSubgroup.torsionBy (G i) (p : ℤ)) :=
    { toFun := fun f i ↦ ⟨f.1 i, AddSubgroup.torsionBy.nsmul_iff.mpr <|
        congrFun (AddSubgroup.torsionBy.nsmul_iff.mp f.2) i⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).1, AddSubgroup.torsionBy.nsmul_iff.mpr <|
        funext fun i ↦ AddSubgroup.torsionBy.nsmul_iff.mp (f i).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine Nat.pow_right_injective hp.two_le ?_
  dsimp only
  rw [← natCard_torsionBy_eq_pow_addGroupRank_of_isPGroup hp hPi, Nat.card_congr heq, Nat.card_pi,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ ↦
    natCard_torsionBy_eq_pow_addGroupRank_of_isPGroup hp (hG i)

private lemma isPGroup_zmod_prime {p : ℕ} (hp : p.Prime) :
    IsPGroup p (Multiplicative (ZMod p)) := fun x ↦ by
  refine ⟨1, ?_⟩
  change p ^ 1 • (Multiplicative.toAdd x) = 0
  have _ : NeZero p := ⟨hp.ne_zero⟩
  simp [nsmul_eq_mul]

/-- For a prime `p` and `e ≥ 1`, `ZMod (p ^ e)` has rank `1`. -/
theorem addGroupRank_zmod_primePow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    addGroupRank (ZMod (p ^ e)) = 1 := by
  have h1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
  have _ : NeZero (p ^ e) := ⟨by omega⟩
  have _ : Nontrivial (ZMod (p ^ e)) := ZMod.nontrivial_iff.mpr (by omega)
  exact addGroupRank_eq_one_iff.mpr ⟨inferInstance, inferInstance⟩

/-- For a prime `p`, `ZMod p` has rank `1`. -/
theorem addGroupRank_zmod_prime {p : ℕ} (hp : p.Prime) :
    addGroupRank (ZMod p) = 1 := by
  have h := addGroupRank_zmod_primePow hp le_rfl
  rwa [pow_one] at h

/-- For a prime `p`, `ZMod p × ZMod p` has rank `2`. -/
theorem addGroupRank_prod_zmod_prime {p : ℕ} (hp : p.Prime) :
    addGroupRank (ZMod p × ZMod p) = 2 := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  rw [addGroupRank_prod_of_isPGroup hp (isPGroup_zmod_prime hp) (isPGroup_zmod_prime hp),
    addGroupRank_zmod_prime hp]

/-- For a prime `p` and `r : ℕ`, `Fin r → ZMod p` has rank `r`. -/
theorem addGroupRank_pi_zmod_prime {p r : ℕ} (hp : p.Prime) :
    addGroupRank (Fin r → ZMod p) = r := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  rw [addGroupRank_pi_of_isPGroup hp fun _ ↦ isPGroup_zmod_prime hp]
  simp [addGroupRank_zmod_prime hp]

/-! ### 2. Definition 20 (`\mathcal{H}_p`) and Hasse interval symmetry -/

/-- The set of positive integer primes in the Hasse interval `[p + 1 - 2√p, p + 1 + 2√p]`. -/
def hassePrimeSet (p : ℤ) : Set ℤ :=
  {q : ℤ | 0 < q ∧ Prime q ∧
    (p : ℝ) + 1 - 2 * Real.sqrt p ≤ (q : ℝ) ∧ (q : ℝ) ≤ (p : ℝ) + 1 + 2 * Real.sqrt p}

/-- Definitional unfolding of `hassePrimeSet`. -/
theorem hassePrimeSet_def (p : ℤ) :
    hassePrimeSet p = {q : ℤ | 0 < q ∧ Prime q ∧
      (p : ℝ) + 1 - 2 * Real.sqrt p ≤ (q : ℝ) ∧ (q : ℝ) ≤ (p : ℝ) + 1 + 2 * Real.sqrt p} := by
  rfl

/-- The Hasse prime count `\mathcal{H}_p`: the number of positive primes in the Hasse interval of
`p`. -/
noncomputable def hassePrimeCount (p : ℤ) : ℕ :=
  (hassePrimeSet p).ncard

/-- Definitional unfolding of `hassePrimeCount`. -/
theorem hassePrimeCount_def (p : ℤ) :
    hassePrimeCount p = (hassePrimeSet p).ncard := by
  rfl

/-- Integer-polynomial characterization of membership of a natural number in `hassePrimeSet p`. -/
theorem mem_hassePrimeSet_natCast_iff {p q : ℕ} :
    (q : ℤ) ∈ hassePrimeSet p ↔ q.Prime ∧ ((q : ℤ) - ((p : ℤ) + 1)) ^ 2 ≤ 4 * (p : ℤ) := by
  rw [hassePrimeSet_def, Set.mem_ofPred_eq]
  have hprime : ((0 : ℤ) < q ∧ Prime (q : ℤ)) ↔ q.Prime := by
    rw [Int.prime_iff_natAbs_prime, Int.natAbs_natCast]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.cast_pos.mpr h.pos, h⟩⟩
  have hineq :
      ((p : ℝ) + 1 - 2 * Real.sqrt p ≤ (q : ℝ) ∧ (q : ℝ) ≤ (p : ℝ) + 1 + 2 * Real.sqrt p) ↔
      ((q : ℤ) - ((p : ℤ) + 1)) ^ 2 ≤ 4 * (p : ℤ) := by
    have hsq : (2 * Real.sqrt (p : ℝ)) ^ 2 = 4 * (p : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; ring
    have habs :
        ((p : ℝ) + 1 - 2 * Real.sqrt p ≤ (q : ℝ) ∧ (q : ℝ) ≤ (p : ℝ) + 1 + 2 * Real.sqrt p) ↔
        |(q : ℝ) - ((p : ℝ) + 1)| ≤ 2 * Real.sqrt p := by
      rw [abs_le]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [habs, ← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, hsq]
    exact_mod_cast Iff.rfl
  rw [← and_assoc, hprime]
  simpa only [Int.cast_natCast] using and_congr_right fun _ ↦ hineq

private lemma hassePrimeSet_natCast_eq_image_filter (p : ℕ) :
    hassePrimeSet p = Nat.cast '' (((Finset.Icc 2 (p + 1 + 2 * p)).filter
      fun q : ℕ ↦ q.Prime ∧ ((q : ℤ) - ((p : ℤ) + 1)) ^ 2 ≤ 4 * (p : ℤ)) : Set ℕ) := by
  ext x
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro hx
    refine ⟨x.toNat, ?_, Int.toNat_of_nonneg hx.1.le⟩
    have hx' : ((x.toNat : ℤ) ∈ hassePrimeSet p) := by
      rwa [Int.toNat_of_nonneg hx.1.le]
    obtain ⟨hpr, hsq⟩ := (mem_hassePrimeSet_natCast_iff (p := p) (q := x.toNat)).mp hx'
    refine ⟨⟨hpr.two_le, ?_⟩, hpr, hsq⟩
    by_contra hgt; push Not at hgt
    have h1 : (2 * (p : ℤ) + 1) ≤ (x.toNat : ℤ) - ((p : ℤ) + 1) := by omega
    nlinarith
  · rintro ⟨q, ⟨_, hpr, hsq⟩, rfl⟩
    exact mem_hassePrimeSet_natCast_iff.mpr ⟨hpr, hsq⟩

/-- Computable `Finset` formula for `hassePrimeCount p` when `p : ℕ`. -/
theorem hassePrimeCount_natCast_eq_card_filter (p : ℕ) :
    hassePrimeCount p = ((Finset.Icc 2 (p + 1 + 2 * p)).filter
      fun q : ℕ ↦ q.Prime ∧ ((q : ℤ) - ((p : ℤ) + 1)) ^ 2 ≤ 4 * (p : ℤ)).card := by
  rw [hassePrimeCount_def, hassePrimeSet_natCast_eq_image_filter p,
    Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset]

/-- Every prime `p` lies in its own Hasse prime set. -/
theorem prime_self_mem_hassePrimeSet {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ∈ hassePrimeSet p := by
  refine mem_hassePrimeSet_natCast_iff.mpr ⟨hp, ?_⟩
  have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  nlinarith

/-- Every prime `p` has at least one prime in its Hasse interval. -/
theorem one_le_hassePrimeCount {p : ℕ} (hp : p.Prime) :
    1 ≤ hassePrimeCount p := by
  rw [hassePrimeCount_natCast_eq_card_filter]
  refine Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp.two_le, by omega⟩, hp, ?_⟩⟩
  have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  nlinarith

/-- Symmetry of the integer Hasse inequality: `b` lies in the Hasse interval of `a` if and only if
`a` lies in the Hasse interval of `b`. -/
theorem hasse_interval_symm {a b : ℤ} :
    (a + 1 - b) ^ 2 ≤ 4 * a ↔ (b + 1 - a) ^ 2 ≤ 4 * b := by
  constructor <;> intro h <;> nlinarith

/-- If an elliptic curve over `ZMod q` (`q` prime) has `p` rational points, then `q` lies in the
Hasse prime set of `p`. -/
theorem natCast_mem_hassePrimeSet_of_card_point_eq {p q : ℕ} [Fact q.Prime]
    (W : WeierstrassCurve (ZMod q)) [W.IsElliptic]
    (hcard : Nat.card W.toAffine.Point = p) :
    (q : ℤ) ∈ hassePrimeSet p := by
  refine mem_hassePrimeSet_natCast_iff.mpr ⟨Fact.out, ?_⟩
  have h := W.hasse_bound
  rw [Nat.card_zmod, hcard] at h
  have hsym := hasse_interval_symm.mp (show ((q : ℤ) + 1 - p) ^ 2 ≤ 4 * (q : ℤ) by nlinarith)
  nlinarith

/-! ### 3. Prime divisibility of `#W(𝔽_p)` (`p = 3, 5` vs `p ≥ 7`) -/

private lemma finite_point_zmod {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) :
    Finite W.toAffine.Point := by
  have _ : Finite (WithZero {xy : ZMod p × ZMod p // W.toAffine.Nonsingular xy.1 xy.2}) :=
    inferInstanceAs (Finite (Option {xy : ZMod p × ZMod p // W.toAffine.Nonsingular xy.1 xy.2}))
  exact Finite.of_equiv _ W.toAffine.nonsingularPointEquiv.symm

/-- Every Weierstrass curve over `ZMod p` has at least one nonsingular point (the point at
infinity). -/
theorem card_point_zmod_pos {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) :
    1 ≤ Nat.card W.toAffine.Point := by
  have _ : Finite W.toAffine.Point := finite_point_zmod W
  exact Nat.card_pos

/-- The integer Hasse bound specialized to an elliptic curve over `ZMod p`. -/
theorem hasse_bound_zmod {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p))
    [W.IsElliptic] :
    ((Nat.card W.toAffine.Point : ℤ) - ((p : ℤ) + 1)) ^ 2 ≤ 4 * (p : ℤ) := by
  simpa [Nat.card_zmod] using W.hasse_bound

/-- For an odd prime `p ≥ 3`, `p` divides `#W(𝔽_p)` if and only if `#W(𝔽_p) = p` or
(`p ∈ {3, 5}` and `#W(𝔽_p) = 2 * p`). -/
theorem prime_dvd_card_point_zmod_iff {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] :
    p ∣ Nat.card W.toAffine.Point ↔
      Nat.card W.toAffine.Point = p ∨ ((p = 3 ∨ p = 5) ∧ Nat.card W.toAffine.Point = 2 * p) := by
  constructor
  · rintro ⟨k, hk⟩
    have hpos : 1 ≤ Nat.card W.toAffine.Point := card_point_zmod_pos W
    have hkpos : 1 ≤ k := by
      by_contra hk0; push Not at hk0
      have : k = 0 := by omega
      rw [this, mul_zero] at hk; omega
    have hhasse := hasse_bound_zmod W
    rw [hk] at hhasse; push_cast at hhasse
    have hpz : (3 : ℤ) ≤ p := by exact_mod_cast hp
    by_cases hk1 : k = 1
    · exact Or.inl (by rw [hk, hk1, mul_one])
    · by_cases hk2 : k = 2
      · right; refine ⟨?_, by rw [hk, hk2, mul_comm]⟩
        subst hk2; push_cast at hhasse
        have hp5 : p ≤ 5 := by exact_mod_cast (show (p : ℤ) ≤ 5 by nlinarith)
        have hpr : p.Prime := Fact.out
        interval_cases p
        · exact Or.inl rfl
        · exact absurd hpr (by decide)
        · exact Or.inr rfl
      · exfalso
        have hk3 : (3 : ℤ) ≤ k := by omega
        have hbig : 2 * (p : ℤ) - 1 ≤ (p : ℤ) * k - ((p : ℤ) + 1) := by nlinarith
        nlinarith
  · rintro (h | ⟨_, h⟩)
    · rw [h]
    · rw [h]; exact dvd_mul_left p 2

/-- For a prime `p ≥ 7`, `p ∣ #W(𝔽_p)` if and only if `#W(𝔽_p) = p`. -/
theorem prime_dvd_card_point_zmod_iff_eq_of_seven_le {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] :
    p ∣ Nat.card W.toAffine.Point ↔ Nat.card W.toAffine.Point = p := by
  rw [prime_dvd_card_point_zmod_iff (by omega) W]; omega

/-- For a prime `p ≥ 7`, `p` is coprime to `#W(𝔽_p)` if and only if `#W(𝔽_p) ≠ p`. -/
theorem coprime_card_point_zmod_iff_ne_of_seven_le {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] :
    p.Coprime (Nat.card W.toAffine.Point) ↔ Nat.card W.toAffine.Point ≠ p := by
  rw [(Fact.out : p.Prime).coprime_iff_not_dvd, prime_dvd_card_point_zmod_iff_eq_of_seven_le hp W]

/-! ### 4. Finite-field elliptic curve rank, trichotomy, and Washington Prop. 4.16 -/

/-- For every prime `l`, the `l`-torsion subgroup of an elliptic curve over `ZMod q` has
cardinality at most `l ^ 2`. -/
theorem natCard_torsionBy_prime_point_zmod_le_sq {q l : ℕ} [Fact q.Prime] (hl : l.Prime)
    (W : WeierstrassCurve (ZMod q)) [W.IsElliptic] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (l : ℤ)) ≤ l ^ 2 := by
  classical
  have _ : Finite W.toAffine.Point := finite_point_zmod W
  by_cases hlq : l = q
  · subst hlq
    let T := AddSubgroup.torsionBy W.toAffine.Point (l : ℤ)
    have _ : Fact l.Prime := ⟨hl⟩
    let _ : Module (ZMod l) T := AddSubgroup.torsionBy.zmodModule
    have hTcard : l ^ Module.finrank (ZMod l) T = Nat.card T :=
      FiniteField.pow_finrank_eq_natCard l T
    have hWlt : Nat.card W.toAffine.Point < l ^ 3 := by
      have hhasse := hasse_bound_zmod W
      have hl2 : (2 : ℤ) ≤ l := by exact_mod_cast hl.two_le
      by_contra hge; push Not at hge
      have hgez : (l : ℤ) ^ 3 ≤ Nat.card W.toAffine.Point := by exact_mod_cast hge
      have hdiff : 3 * (l : ℤ) - 1 ≤ (Nat.card W.toAffine.Point : ℤ) - ((l : ℤ) + 1) := by
        nlinarith [sq_nonneg ((l : ℤ) - 2)]
      nlinarith
    have hpow : l ^ Module.finrank (ZMod l) T < l ^ 3 :=
      hTcard.symm ▸
        (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_lt hWlt
    have hdim : Module.finrank (ZMod l) T ≤ 2 :=
      Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right hl.one_lt).mp hpow)
    rw [← hTcard]
    exact Nat.pow_le_pow_right hl.pos hdim
  · have hq : q.Prime := Fact.out
    have hchar : ((l : ℤ) : ZMod q) ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
      exact fun hdvd ↦ hlq ((Nat.prime_dvd_prime_iff_eq hq hl).mp hdvd).symm
    let K := SeparableClosure (ZMod q)
    let g : ZMod q →+* K := algebraMap (ZMod q) K
    have hcharK : ((l : ℤ) : K) ≠ 0 := by rwa [← map_intCast g, map_ne_zero]
    have hKcard_all : ∀ [DecidableEq K],
        Nat.card (Submodule.torsionBy ℤ (W.map g).toAffine.Point (l : ℤ)) = l ^ 2 := by
      intro inst
      have heq : inst = Classical.decEq K := Subsingleton.elim _ _
      subst heq
      have h := (W.map g).natCard_torsionBy hcharK
      rwa [Int.natAbs_natCast] at h
    have hKcard : Nat.card (Submodule.torsionBy ℤ (W.map g).toAffine.Point (l : ℤ)) = l ^ 2 :=
      hKcard_all
    have _ : Finite (Submodule.torsionBy ℤ (W.map g).toAffine.Point (l : ℤ)) :=
      Nat.finite_of_card_ne_zero (hKcard ▸ pow_ne_zero 2 hl.ne_zero)
    exact (Nat.card_le_card_of_injective _
      (W.torsionMapAlong_injective g (l : ℤ))).trans_eq hKcard

/-- Every elliptic curve over a prime finite field `ZMod q` has group rank at most `2`. -/
theorem addGroupRank_point_zmod_le_two {q : ℕ} [Fact q.Prime]
    (W : WeierstrassCurve (ZMod q)) [W.IsElliptic] :
    addGroupRank W.toAffine.Point ≤ 2 := by
  have _ : Finite W.toAffine.Point := finite_point_zmod W
  exact addGroupRank_le_of_forall_prime_natCard_torsionBy_le fun l hl ↦
    natCard_torsionBy_prime_point_zmod_le_sq hl W

/-- Exponent-`p` trichotomy for an elliptic curve over `ZMod q`: if every point is killed by a
prime `p`, then `W(𝔽_q)` is trivial, isomorphic to `ZMod p`, or isomorphic to
`ZMod p × ZMod p`. -/
theorem point_zmod_trichotomy_of_nsmul_eq_zero {p q : ℕ} (hp : p.Prime) [Fact q.Prime]
    (W : WeierstrassCurve (ZMod q)) [W.IsElliptic]
    (hexp : ∀ P : W.toAffine.Point, p • P = 0) :
    Subsingleton W.toAffine.Point ∨
      Nonempty (W.toAffine.Point ≃+ ZMod p) ∨
      Nonempty (W.toAffine.Point ≃+ ZMod p × ZMod p) := by
  classical
  have _ : Finite W.toAffine.Point := finite_point_zmod W
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hP : IsPGroup p (Multiplicative W.toAffine.Point) := fun x ↦
    ⟨1, by change p ^ 1 • Multiplicative.toAdd x = 0; simpa using hexp (Multiplicative.toAdd x)⟩
  have htors : AddSubgroup.torsionBy W.toAffine.Point (p : ℤ) = ⊤ := by
    ext P; simp [hexp P]
  have hcard : Nat.card W.toAffine.Point = p ^ addGroupRank W.toAffine.Point := by
    have h := natCard_torsionBy_eq_pow_addGroupRank_of_isPGroup hp hP
    rwa [htors, Nat.card_congr AddSubgroup.topEquiv.toEquiv] at h
  obtain ⟨g, hg⟩ := exists_closure_range_eq_top_of_finite W.toAffine.Point
  let φ : (Fin (addGroupRank W.toAffine.Point) → ZMod p) →+ W.toAffine.Point :=
    { toFun := fun v ↦ ∑ i, (v i).val • g i
      map_zero' := by simp
      map_add' := fun u v ↦ by
        simp [val_add_nsmul_eq (hexp _), Finset.sum_add_distrib] }
  have hsurj : Function.Surjective φ := fun P ↦ by
    have hle : AddSubgroup.closure (Set.range g) ≤ φ.range := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      have _ : Fact (1 < p) := ⟨hp.one_lt⟩
      change ∑ j, (Pi.single (M := fun _ ↦ ZMod p) i (1 : ZMod p) j).val • g j = g i
      rw [Finset.sum_eq_single i]
      · simp [ZMod.val_one]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact hle (hg ▸ AddSubgroup.mem_top P)
  have hcardEq : Nat.card (Fin (addGroupRank W.toAffine.Point) → ZMod p) =
      Nat.card W.toAffine.Point := by
    rw [hcard, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have hbij : Function.Bijective φ := by
    obtain ⟨e0⟩ := Finite.card_eq.mp hcardEq
    exact ⟨(Finite.injective_iff_surjective_of_equiv e0).mpr hsurj, hsurj⟩
  let e : W.toAffine.Point ≃+ (Fin (addGroupRank W.toAffine.Point) → ZMod p) :=
    (AddEquiv.ofBijective φ hbij).symm
  have hd : addGroupRank W.toAffine.Point ≤ 2 := addGroupRank_point_zmod_le_two W
  interval_cases hd_val : addGroupRank W.toAffine.Point
  · exact Or.inl (addGroupRank_eq_zero_iff.mp hd_val)
  · exact Or.inr (Or.inl ⟨e.trans (AddEquiv.funUnique (Fin 1) (ZMod p))⟩)
  · let e2 : (Fin 2 → ZMod p) ≃+ ZMod p × ZMod p :=
      { toFun := fun f ↦ (f 0, f 1),
        invFun := fun ab i ↦ Fin.cases ab.1 (fun _ ↦ ab.2) i,
        left_inv := fun f ↦ by ext i; fin_cases i <;> rfl,
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    exact Or.inr (Or.inr ⟨e.trans e2⟩)

/-- Over a prime field `ZMod q` with `q ≥ 3`, an elliptic curve can have a trivial point group
only when `q = 3`. -/
theorem eq_three_of_subsingleton_point_zmod {q : ℕ} [Fact q.Prime] (hq : 3 ≤ q)
    (W : WeierstrassCurve (ZMod q)) [W.IsElliptic]
    (hsub : Subsingleton W.toAffine.Point) :
    q = 3 := by
  have hhasse := hasse_bound_zmod W
  rw [Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨0⟩⟩] at hhasse
  push_cast at hhasse
  have hq4 : q ≤ 4 := by exact_mod_cast (show (q : ℤ) ≤ 4 by nlinarith)
  have hpr : q.Prime := Fact.out
  interval_cases q
  · rfl
  · exact absurd hpr (by decide)

/-- Over a prime field `ZMod q` with `q ≥ 5`, an elliptic curve has a nontrivial point group. -/
theorem not_subsingleton_point_zmod_of_five_le {q : ℕ} [Fact q.Prime] (hq : 5 ≤ q)
    (W : WeierstrassCurve (ZMod q)) [W.IsElliptic] :
    ¬ Subsingleton W.toAffine.Point := fun hsub ↦ by
  have := eq_three_of_subsingleton_point_zmod (by omega) W hsub; omega

/-- Intermediate five-candidate prime-field criterion: if `p ≥ 5` is prime and an elliptic curve
over `ZMod q` (`q` prime) has point group isomorphic to `ZMod p × ZMod p`, then
`q ∈ {p² - 2p + 1, p² - p + 1, p² + 1, p² + p + 1, p² + 2p + 1}`. -/
theorem washington_prop_4_16_candidates {p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) [Fact q.Prime]
    (W : WeierstrassCurve (ZMod q)) [W.IsElliptic]
    (hiso : Nonempty (W.toAffine.Point ≃+ ZMod p × ZMod p)) :
    q ∈ ({p ^ 2 - 2 * p + 1, p ^ 2 - p + 1, p ^ 2 + 1, p ^ 2 + p + 1, p ^ 2 + 2 * p + 1} :
      Set ℕ) := by
  classical
  have _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨e⟩ := hiso
  have hq : q.Prime := Fact.out
  have hcard : Nat.card W.toAffine.Point = p ^ 2 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, sq]
  have hq_ne_p : q ≠ p := fun hqp ↦ by
    subst hqp
    have hhasse := hasse_bound_zmod W
    rw [hcard] at hhasse; push_cast at hhasse
    have hqz : (5 : ℤ) ≤ q := by exact_mod_cast hp5
    have hdiff : 3 * (q : ℤ) ≤ (q : ℤ) ^ 2 - ((q : ℤ) + 1) := by nlinarith
    nlinarith
  have hchar : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hdvd ↦ hq_ne_p ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd)
  have htors_top : AddSubgroup.torsionBy W.toAffine.Point (p : ℤ) = ⊤ := by
    ext P
    simp only [AddSubgroup.torsionBy.nsmul_iff, AddSubgroup.mem_top, iff_true]
    apply e.injective
    rw [map_nsmul, map_zero]
    exact Prod.ext (by change p • (e P).1 = 0; simp [nsmul_eq_mul])
      (by change p • (e P).2 = 0; simp [nsmul_eq_mul])
  have htors_card : Nat.card (AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)) = p ^ 2 := by
    rw [htors_top, Nat.card_congr AddSubgroup.topEquiv.toEquiv, hcard]
  obtain ⟨ζ, hζ⟩ := W.exists_isPrimitiveRoot_of_natCard_torsionBy hchar htors_card
  have hζ_ne : ζ ≠ 0 := fun h0 ↦
    (zero_ne_one (α := ZMod q)) (by simpa [h0, zero_pow hp.ne_zero] using hζ.pow_eq_one)
  obtain ⟨k, hk⟩ : p ∣ q - 1 := hζ.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one hζ_ne
  have hq_eq : q = p * k + 1 := by have := hq.two_le; omega
  have hhasse := hasse_bound_zmod W
  rw [hcard, hq_eq] at hhasse
  have hbound : (p : ℤ) ^ 2 * (((k : ℤ) - p) ^ 2 - 4) ≤ 0 := by
    have hid : ((p : ℤ) ^ 2 - (((p : ℤ) * k + 1) + 1)) ^ 2 - 4 * ((p : ℤ) * k + 1) =
        (p : ℤ) ^ 2 * (((k : ℤ) - p) ^ 2 - 4) := by ring
    rw [← hid]; push_cast at hhasse; linarith
  have hp2pos : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
  have hk_sq : ((k : ℤ) - p) ^ 2 ≤ 4 := by nlinarith
  have hk_lo : (p : ℤ) - 2 ≤ k := by nlinarith
  have hk_hi : (k : ℤ) ≤ p + 2 := by nlinarith
  have hk_cases : k = p - 2 ∨ k = p - 1 ∨ k = p ∨ k = p + 1 ∨ k = p + 2 := by omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl
  · left
    have hmul : p * (p - 2) = p ^ 2 - 2 * p := by
      zify [show 2 ≤ p by omega, show 2 * p ≤ p ^ 2 by nlinarith]; ring
    omega
  · right; left
    have hmul : p * (p - 1) = p ^ 2 - p := by
      zify [show 1 ≤ p by omega, show p ≤ p ^ 2 by nlinarith]; ring
    omega
  · right; right; left; rw [hq_eq, sq]
  · right; right; right; left; rw [hq_eq]; ring
  · right; right; right; right; rw [hq_eq]; ring

/-- Washington's prime-field `ℤ/pℤ × ℤ/pℤ` criterion: if `p ≥ 5` is prime and an elliptic curve
over `ZMod q` (`q` prime) has point group isomorphic to `ZMod p × ZMod p`, then
`q = p² - p + 1` or `q = p² + p + 1`. -/
theorem washington_prop_4_16 {p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) [Fact q.Prime]
    (W : WeierstrassCurve (ZMod q)) [W.IsElliptic]
    (hiso : Nonempty (W.toAffine.Point ≃+ ZMod p × ZMod p)) :
    q = p ^ 2 - p + 1 ∨ q = p ^ 2 + p + 1 := by
  have hq : q.Prime := Fact.out
  have hmem := washington_prop_4_16_candidates hp hp5 W hiso
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h1 | h2 | h3 | h4 | h5
  · exfalso
    have hfac : p ^ 2 - 2 * p + 1 = (p - 1) * (p - 1) := by
      zify [show 1 ≤ p by omega, show 2 * p ≤ p ^ 2 by nlinarith]; ring
    rw [h1, hfac] at hq
    exact Nat.not_prime_mul (by omega) (by omega) hq
  · exact Or.inl h2
  · exfalso
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
    have hfac : p ^ 2 + 1 = 2 * (2 * m ^ 2 + 2 * m + 1) := by rw [hm]; ring
    rw [h3, hfac] at hq
    exact Nat.not_prime_mul (by omega) (by nlinarith) hq
  · exact Or.inr h4
  · exfalso
    have hfac : p ^ 2 + 2 * p + 1 = (p + 1) * (p + 1) := by ring
    rw [h5, hfac] at hq
    exact Nat.not_prime_mul (by omega) (by omega) hq

/-- For every prime `p ≥ 5`, at most one of `p² - p + 1` and `p² + p + 1` is prime (since one of
them is divisible by `3`). -/
theorem not_prime_sub_and_prime_add_of_five_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ ((p ^ 2 - p + 1).Prime ∧ (p ^ 2 + p + 1).Prime) := by
  rintro ⟨hsub, hadd⟩
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
    have hne0 : p % 3 ≠ 0 := fun h0 ↦ by
      rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    omega
  rcases hmod with h1 | h2
  · obtain ⟨m, hm⟩ : ∃ m, p = 3 * m + 1 := ⟨p / 3, by omega⟩
    have hfac : p ^ 2 + p + 1 = 3 * (3 * m ^ 2 + 3 * m + 1) := by rw [hm]; ring
    rw [hfac] at hadd
    exact Nat.not_prime_mul (by omega) (by nlinarith) hadd
  · obtain ⟨m, hm⟩ : ∃ m, p = 3 * m + 2 := ⟨p / 3, by omega⟩
    have hfac : p ^ 2 - p + 1 = 3 * (3 * m ^ 2 + 3 * m + 1) := by
      zify [show p ≤ p ^ 2 by nlinarith]; rw [hm]; push_cast; ring
    rw [hfac] at hsub
    exact Nat.not_prime_mul (by omega) (by nlinarith) hsub

/-- Uniqueness of the base prime `q` for `p ≥ 5`: at most one prime `q` admits an elliptic curve
over `ZMod q` with point group isomorphic to `ZMod p × ZMod p`. -/
theorem eq_of_nonempty_addEquiv_prod_zmod_prime {p q₁ q₂ : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    [Fact q₁.Prime] [Fact q₂.Prime]
    (W₁ : WeierstrassCurve (ZMod q₁)) [W₁.IsElliptic]
    (W₂ : WeierstrassCurve (ZMod q₂)) [W₂.IsElliptic]
    (h₁ : Nonempty (W₁.toAffine.Point ≃+ ZMod p × ZMod p))
    (h₂ : Nonempty (W₂.toAffine.Point ≃+ ZMod p × ZMod p)) :
    q₁ = q₂ := by
  have hq₁ : q₁.Prime := Fact.out
  have hq₂ : q₂.Prime := Fact.out
  have hnot := not_prime_sub_and_prime_add_of_five_le hp hp5
  rcases washington_prop_4_16 hp hp5 W₁ h₁ with rfl | rfl <;>
    rcases washington_prop_4_16 hp hp5 W₂ h₂ with rfl | rfl
  · rfl
  · exact absurd ⟨hq₁, hq₂⟩ hnot
  · exact absurd ⟨hq₂, hq₁⟩ hnot
  · rfl

/-! ### 5. Concrete finite-field witnesses for `p = 5, 11, 13` -/

/-- Exact Hasse prime set for `p = 5`: `{2, 3, 5, 7}`. -/
theorem hassePrimeSet_five : hassePrimeSet 5 = {2, 3, 5, 7} := by
  have hf : ((Finset.Icc 2 (5 + 1 + 2 * 5)).filter
      fun q : ℕ ↦ q.Prime ∧ ((q : ℤ) - (((5 : ℕ) : ℤ) + 1)) ^ 2 ≤ 4 * ((5 : ℕ) : ℤ)) =
      {2, 3, 5, 7} := by decide
  rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, hassePrimeSet_natCast_eq_image_filter 5, hf]
  ext x; simp

/-- `\mathcal{H}_5 = 4`. -/
theorem hassePrimeCount_five : hassePrimeCount 5 = 4 := by
  rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, hassePrimeCount_natCast_eq_card_filter 5]; decide

/-- Exact Hasse prime set for `p = 11`: `{7, 11, 13, 17}`. -/
theorem hassePrimeSet_eleven : hassePrimeSet 11 = {7, 11, 13, 17} := by
  have hf : ((Finset.Icc 2 (11 + 1 + 2 * 11)).filter
      fun q : ℕ ↦ q.Prime ∧ ((q : ℤ) - (((11 : ℕ) : ℤ) + 1)) ^ 2 ≤ 4 * ((11 : ℕ) : ℤ)) =
      {7, 11, 13, 17} := by decide
  rw [show (11 : ℤ) = ((11 : ℕ) : ℤ) from rfl, hassePrimeSet_natCast_eq_image_filter 11, hf]
  ext x; simp

/-- `\mathcal{H}_{11} = 4`. -/
theorem hassePrimeCount_eleven : hassePrimeCount 11 = 4 := by
  rw [show (11 : ℤ) = ((11 : ℕ) : ℤ) from rfl, hassePrimeCount_natCast_eq_card_filter 11]; decide

/-- Exact Hasse prime set for `p = 13`: `{7, 11, 13, 17, 19}`. -/
theorem hassePrimeSet_thirteen : hassePrimeSet 13 = {7, 11, 13, 17, 19} := by
  have hf : ((Finset.Icc 2 (13 + 1 + 2 * 13)).filter
      fun q : ℕ ↦ q.Prime ∧ ((q : ℤ) - (((13 : ℕ) : ℤ) + 1)) ^ 2 ≤ 4 * ((13 : ℕ) : ℤ)) =
      {7, 11, 13, 17, 19} := by decide
  rw [show (13 : ℤ) = ((13 : ℕ) : ℤ) from rfl, hassePrimeSet_natCast_eq_image_filter 13, hf]
  ext x; simp

/-- `\mathcal{H}_{13} = 5`. -/
theorem hassePrimeCount_thirteen : hassePrimeCount 13 = 5 := by
  rw [show (13 : ℤ) = ((13 : ℕ) : ℤ) from rfl, hassePrimeCount_natCast_eq_card_filter 13]; decide

/-- Neither `11² - 11 + 1 = 111` nor `11² + 11 + 1 = 133` is prime. -/
theorem not_prime_111_and_not_prime_133 :
    ¬ Nat.Prime (11 ^ 2 - 11 + 1) ∧ ¬ Nat.Prime (11 ^ 2 + 11 + 1) := by decide

/-- `13² - 13 + 1 = 157` is prime. -/
theorem prime_157 : Nat.Prime (13 ^ 2 - 13 + 1) := by decide

/-- `5² + 5 + 1 = 31` is prime. -/
theorem prime_31 : Nat.Prime (5 ^ 2 + 5 + 1) := by decide

private lemma nonempty_addEquiv_prod_zmod_prime_of_generators
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (W : WeierstrassCurve (ZMod q)) [W.IsElliptic]
    (P₁ P₂ : W.toAffine.Point)
    (hP₁ : P₁ ≠ 0) (h1 : p • P₁ = 0) (h2 : p • P₂ = 0)
    (hind : ∀ a : Fin p, a.val • P₁ ≠ P₂)
    (hgt : (q : ℤ) + 1 ≤ 2 * (p : ℤ) ^ 2)
    (hhasse : 4 * (q : ℤ) < (2 * (p : ℤ) ^ 2 - ((q : ℤ) + 1)) ^ 2) :
    Nonempty (W.toAffine.Point ≃+ ZMod p × ZMod p) := by
  have _ : Finite W.toAffine.Point := finite_point_zmod W
  let φ : ZMod p × ZMod p →+ W.toAffine.Point :=
    { toFun := fun ab ↦ ab.1.val • P₁ + ab.2.val • P₂
      map_zero' := by simp
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, val_add_nsmul_eq h1, val_add_nsmul_eq h2]; abel }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    change a.val • P₁ + b.val • P₂ = 0 at hab
    by_cases hb : b = 0
    · subst hb
      simp only [ZMod.val_zero, zero_nsmul, add_zero] at hab
      by_cases ha : a = 0
      · exact Prod.ext ha rfl
      · exfalso
        have hmul : (a⁻¹ * a).val • P₁ = 0 := by rw [val_mul_nsmul_eq h1, hab, nsmul_zero]
        rw [inv_mul_cancel₀ ha, ZMod.val_one, one_nsmul] at hmul
        exact hP₁ hmul
    · exfalso
      have hmul : (b⁻¹).val • (a.val • P₁ + b.val • P₂) = 0 := by rw [hab, nsmul_zero]
      rw [nsmul_add, ← val_mul_nsmul_eq h1, ← val_mul_nsmul_eq h2, inv_mul_cancel₀ hb,
        ZMod.val_one, one_nsmul] at hmul
      have hsum : (-(b⁻¹ * a)).val • P₁ + (b⁻¹ * a).val • P₁ = 0 := by
        rw [← val_add_nsmul_eq h1, neg_add_cancel, ZMod.val_zero, zero_nsmul]
      have hneg : (-(b⁻¹ * a)).val • P₁ = P₂ := by
        calc (-(b⁻¹ * a)).val • P₁
            = (-(b⁻¹ * a)).val • P₁ + ((b⁻¹ * a).val • P₁ + P₂) := by rw [hmul, add_zero]
          _ = ((-(b⁻¹ * a)).val • P₁ + (b⁻¹ * a).val • P₁) + P₂ := by abel
          _ = P₂ := by rw [hsum, zero_add]
      exact hind ⟨(-(b⁻¹ * a)).val, ZMod.val_lt _⟩ hneg
  have hrange_card : Nat.card φ.range = p ^ 2 := by
    have heq : (ZMod p × ZMod p) ≃ φ.range := Equiv.ofInjective φ hinj
    rw [← Nat.card_congr heq, Nat.card_prod, Nat.card_zmod, sq]
  obtain ⟨k, hk⟩ : p ^ 2 ∣ Nat.card W.toAffine.Point :=
    hrange_card ▸ ⟨φ.range.index, (AddSubgroup.card_mul_index φ.range).symm⟩
  have hkpos : 1 ≤ k := by
    have hpos := card_point_zmod_pos W
    by_contra hk0; push Not at hk0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk; omega
  have hk1 : k = 1 := by
    by_contra hkne
    have hk2 : (2 : ℤ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have hWbound := hasse_bound_zmod W
    rw [hk] at hWbound; push_cast at hWbound
    have hge : 2 * (p : ℤ) ^ 2 ≤ (p : ℤ) ^ 2 * k := by nlinarith
    nlinarith
  have hcard : Nat.card W.toAffine.Point = Nat.card (ZMod p × ZMod p) := by
    rw [hk, hk1, mul_one, Nat.card_prod, Nat.card_zmod, sq]
  exact ⟨(AddEquiv.ofBijective φ (hinj.bijective_of_nat_card_le hcard.le)).symm⟩

private lemma shortWeierstrass_nonsingular {F : Type*} [Field F] {b x y : F}
    (heq : y ^ 2 = x ^ 3 + b) (hy : 2 * y ≠ 0) :
    (WeierstrassCurve.mk 0 0 0 (0 : F) b).toAffine.Nonsingular x y :=
  ⟨by rw [WeierstrassCurve.Affine.equation_iff]; simp [heq],
   Or.inr (by simpa [WeierstrassCurve.Affine.evalEval_polynomialY] using hy)⟩

private lemma shortWeierstrass_isElliptic {F : Type*} [Field F] {b : F}
    (hΔ : (-432 : F) * b ^ 2 ≠ 0) :
    (WeierstrassCurve.mk 0 0 0 (0 : F) b).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  have h : (WeierstrassCurve.mk 0 0 0 (0 : F) b).Δ = (-432 : F) * b ^ 2 := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  exact h ▸ hΔ

private lemma shortWeierstrass_add_X_ne {F : Type*} [Field F] [DecidableEq F] {b : F}
    {x₁ y₁ x₂ y₂ x₃ y₃ ℓ : F}
    {h₁ : (WeierstrassCurve.mk 0 0 0 (0 : F) b).toAffine.Nonsingular x₁ y₁}
    {h₂ : (WeierstrassCurve.mk 0 0 0 (0 : F) b).toAffine.Nonsingular x₂ y₂}
    {h₃ : (WeierstrassCurve.mk 0 0 0 (0 : F) b).toAffine.Nonsingular x₃ y₃}
    (hx : x₁ ≠ x₂) (hℓ : ℓ * (x₁ - x₂) = y₁ - y₂)
    (hx₃ : x₃ = ℓ ^ 2 - x₁ - x₂) (hy₃ : y₃ = ℓ * (x₁ - x₃) - y₁) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := by
  have hslope : (WeierstrassCurve.mk 0 0 0 (0 : F) b).toAffine.slope x₁ x₂ y₁ y₂ = ℓ := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]; exact hℓ.symm
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]; congr 1
  · simp [WeierstrassCurve.Affine.addX, hslope, hx₃]
  · simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, hslope, hx₃, hy₃]; ring

private lemma shortWeierstrass_double {F : Type*} [Field F] [DecidableEq F] {b : F}
    {x y x₃ y₃ ℓ : F}
    {h : (WeierstrassCurve.mk 0 0 0 (0 : F) b).toAffine.Nonsingular x y}
    {h₃ : (WeierstrassCurve.mk 0 0 0 (0 : F) b).toAffine.Nonsingular x₃ y₃}
    (hy : 2 * y ≠ 0) (hℓ : ℓ * (2 * y) = 3 * x ^ 2)
    (hx₃ : x₃ = ℓ ^ 2 - 2 * x) (hy₃ : y₃ = ℓ * (x - x₃) - y) :
    WeierstrassCurve.Affine.Point.some x y h +
      WeierstrassCurve.Affine.Point.some x y h =
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := by
  have hny : y ≠ (WeierstrassCurve.mk 0 0 0 (0 : F) b).toAffine.negY x y := by
    simp only [WeierstrassCurve.Affine.negY]
    exact fun heq ↦ hy (by linear_combination heq)
  have hslope : (WeierstrassCurve.mk 0 0 0 (0 : F) b).toAffine.slope x x y y = ℓ := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hny]
    simp only [WeierstrassCurve.Affine.negY, zero_mul, mul_zero, add_zero, sub_zero,
      sub_neg_eq_add]
    rw [show y + y = 2 * y by ring, div_eq_iff hy]; exact hℓ.symm
  rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hny]; congr 1
  · simp [WeierstrassCurve.Affine.addX, hslope, hx₃]; ring
  · simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, hslope, hx₃, hy₃]; ring

private lemma shortWeierstrass_add_neg {F : Type*} [Field F] [DecidableEq F] {b : F}
    {x y₁ y₂ : F}
    {h₁ : (WeierstrassCurve.mk 0 0 0 (0 : F) b).toAffine.Nonsingular x y₁}
    {h₂ : (WeierstrassCurve.mk 0 0 0 (0 : F) b).toAffine.Nonsingular x y₂}
    (hy : y₁ + y₂ = 0) :
    WeierstrassCurve.Affine.Point.some x y₁ h₁ +
      WeierstrassCurve.Affine.Point.some x y₂ h₂ = 0 :=
  WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by
    simp only [WeierstrassCurve.Affine.negY]; linear_combination hy)

private lemma some_ne_of_x_ne {F : Type*} [Field F] {W : WeierstrassCurve F}
    {x₁ y₁ x₂ y₂ : F} {h₁ : W.toAffine.Nonsingular x₁ y₁} {h₂ : W.toAffine.Nonsingular x₂ y₂}
    (hx : x₁ ≠ x₂) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ ≠
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ := fun h ↦
  hx (WeierstrassCurve.Affine.Point.some.inj h).1

private lemma neg_some_ne_of_x_ne {F : Type*} [Field F] {W : WeierstrassCurve F}
    {x₁ y₁ x₂ y₂ : F} {h₁ : W.toAffine.Nonsingular x₁ y₁} {h₂ : W.toAffine.Nonsingular x₂ y₂}
    (hx : x₁ ≠ x₂) :
    -(WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) ≠
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ := fun h ↦ by
  rw [WeierstrassCurve.Affine.Point.neg_some] at h
  exact hx (WeierstrassCurve.Affine.Point.some.inj h).1

private lemma sub_nsmul_eq_neg_of_nsmul_eq_zero {G : Type*} [AddCommGroup G]
    {n : ℕ} (k : ℕ) {P : G} (hn : n • P = 0) (hk : k ≤ n) :
    (n - k) • P = -(k • P) :=
  eq_neg_of_add_eq_zero_left (by rw [← add_nsmul, Nat.sub_add_cancel hk, hn])

/-- Scoped primality fact for `157` (for the `𝔽_{157}` field instance). -/
scoped instance instFactPrime157 : Fact (Nat.Prime 157) := ⟨by decide⟩

/-- Scoped primality fact for `31` (for the `𝔽_{31}` field instance). -/
scoped instance instFactPrime31 : Fact (Nat.Prime 31) := ⟨by decide⟩

/-- Concrete witness for `p = 13`: `E_{0, 15}(𝔽_{157}) ≃+ ℤ/13ℤ × ℤ/13ℤ`. -/
theorem e_0_15_f157_addEquiv :
    Nonempty ((WeierstrassCurve.mk 0 0 0 (0 : ZMod 157) 15).toAffine.Point ≃+
      ZMod 13 × ZMod 13) := by
  have _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  let W : WeierstrassCurve (ZMod 157) := WeierstrassCurve.mk 0 0 0 0 15
  have _ : W.IsElliptic := shortWeierstrass_isElliptic (by decide)
  let mkPt : ∀ (x y : ZMod 157), y ^ 2 = x ^ 3 + 15 → 2 * y ≠ 0 → W.toAffine.Point :=
    fun x y heq hy ↦ .some x y (shortWeierstrass_nonsingular heq hy)
  let P₁ := mkPt 1 4 (by decide) (by decide)
  let P₁2 := mkPt 84 63 (by decide) (by decide)
  let P₁3 := mkPt 21 135 (by decide) (by decide)
  let P₁4 := mkPt 110 122 (by decide) (by decide)
  let P₁5 := mkPt 127 31 (by decide) (by decide)
  let P₁6 := mkPt 150 65 (by decide) (by decide)
  let P₁7 := mkPt 150 92 (by decide) (by decide)
  have h2 : 2 • P₁ = P₁2 := by
    rw [two_nsmul]
    exact shortWeierstrass_double (ℓ := 20) (by decide) (by decide) (by decide) (by decide)
  have h3 : 3 • P₁ = P₁3 := by
    rw [show 3 • P₁ = 2 • P₁ + P₁ by module, h2]
    exact shortWeierstrass_add_X_ne (ℓ := 48) (by decide) (by decide) (by decide) (by decide)
  have h4 : 4 • P₁ = P₁4 := by
    rw [show 4 • P₁ = 3 • P₁ + P₁ by module, h3]
    exact shortWeierstrass_add_X_ne (ℓ := 140) (by decide) (by decide) (by decide) (by decide)
  have h5 : 5 • P₁ = P₁5 := by
    rw [show 5 • P₁ = 4 • P₁ + P₁ by module, h4]
    exact shortWeierstrass_add_X_ne (ℓ := 148) (by decide) (by decide) (by decide) (by decide)
  have h6 : 6 • P₁ = P₁6 := by
    rw [show 6 • P₁ = 5 • P₁ + P₁ by module, h5]
    exact shortWeierstrass_add_X_ne (ℓ := 146) (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 • P₁ = P₁7 := by
    rw [show 7 • P₁ = 6 • P₁ + P₁ by module, h6]
    exact shortWeierstrass_add_X_ne (ℓ := 12) (by decide) (by decide) (by decide) (by decide)
  have h13_1 : 13 • P₁ = 0 := by
    rw [show 13 • P₁ = 6 • P₁ + 7 • P₁ by module, h6, h7]
    exact shortWeierstrass_add_neg (by decide)
  let P₂ := mkPt 3 55 (by decide) (by decide)
  let P₂2 := mkPt 46 110 (by decide) (by decide)
  let P₂4 := mkPt 113 32 (by decide) (by decide)
  let P₂6 := mkPt 109 118 (by decide) (by decide)
  let P₂12 := mkPt 3 102 (by decide) (by decide)
  have h2' : 2 • P₂ = P₂2 := by
    rw [two_nsmul]
    exact shortWeierstrass_double (ℓ := 113) (by decide) (by decide) (by decide) (by decide)
  have h4' : 4 • P₂ = P₂4 := by
    rw [show 4 • P₂ = 2 • P₂ + 2 • P₂ by module, h2']
    exact shortWeierstrass_double (ℓ := 26) (by decide) (by decide) (by decide) (by decide)
  have h6' : 6 • P₂ = P₂6 := by
    rw [show 6 • P₂ = 4 • P₂ + 2 • P₂ by module, h4', h2']
    exact shortWeierstrass_add_X_ne (ℓ := 116) (by decide) (by decide) (by decide) (by decide)
  have h12' : 12 • P₂ = P₂12 := by
    rw [show 12 • P₂ = 6 • P₂ + 6 • P₂ by module, h6']
    exact shortWeierstrass_double (ℓ := 8) (by decide) (by decide) (by decide) (by decide)
  have h13_2 : 13 • P₂ = 0 := by
    rw [show 13 • P₂ = 12 • P₂ + P₂ by module, h12']
    exact shortWeierstrass_add_neg (by decide)
  have hind : ∀ a : Fin 13, a.val • P₁ ≠ P₂ := fun ⟨a, ha⟩ ↦ by
    interval_cases a
    · simp [P₂, mkPt]
    · rw [one_nsmul]; exact some_ne_of_x_ne (by decide)
    · rw [h2]; exact some_ne_of_x_ne (by decide)
    · rw [h3]; exact some_ne_of_x_ne (by decide)
    · rw [h4]; exact some_ne_of_x_ne (by decide)
    · rw [h5]; exact some_ne_of_x_ne (by decide)
    · rw [h6]; exact some_ne_of_x_ne (by decide)
    · rw [show (7 : ℕ) • P₁ = -(6 • P₁) from sub_nsmul_eq_neg_of_nsmul_eq_zero 6 h13_1 (by omega),
        h6]; exact neg_some_ne_of_x_ne (by decide)
    · rw [show (8 : ℕ) • P₁ = -(5 • P₁) from sub_nsmul_eq_neg_of_nsmul_eq_zero 5 h13_1 (by omega),
        h5]; exact neg_some_ne_of_x_ne (by decide)
    · rw [show (9 : ℕ) • P₁ = -(4 • P₁) from sub_nsmul_eq_neg_of_nsmul_eq_zero 4 h13_1 (by omega),
        h4]; exact neg_some_ne_of_x_ne (by decide)
    · rw [show (10 : ℕ) • P₁ = -(3 • P₁) from sub_nsmul_eq_neg_of_nsmul_eq_zero 3 h13_1
        (by omega), h3]; exact neg_some_ne_of_x_ne (by decide)
    · rw [show (11 : ℕ) • P₁ = -(2 • P₁) from sub_nsmul_eq_neg_of_nsmul_eq_zero 2 h13_1
        (by omega), h2]; exact neg_some_ne_of_x_ne (by decide)
    · rw [show (12 : ℕ) • P₁ = -(1 • P₁) from sub_nsmul_eq_neg_of_nsmul_eq_zero 1 h13_1
        (by omega), one_nsmul]; exact neg_some_ne_of_x_ne (by decide)
  exact nonempty_addEquiv_prod_zmod_prime_of_generators W P₁ P₂
    (by simp [P₁, mkPt]) h13_1 h13_2 hind (by norm_num) (by norm_num)

/-- Concrete witness for `p = 5`: `E_{0, 11}(𝔽_{31}) ≃+ ℤ/5ℤ × ℤ/5ℤ`. -/
theorem e_0_11_f31_addEquiv :
    Nonempty ((WeierstrassCurve.mk 0 0 0 (0 : ZMod 31) 11).toAffine.Point ≃+
      ZMod 5 × ZMod 5) := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let W : WeierstrassCurve (ZMod 31) := WeierstrassCurve.mk 0 0 0 0 11
  have _ : W.IsElliptic := shortWeierstrass_isElliptic (by decide)
  let mkPt : ∀ (x y : ZMod 31), y ^ 2 = x ^ 3 + 11 → 2 * y ≠ 0 → W.toAffine.Point :=
    fun x y heq hy ↦ .some x y (shortWeierstrass_nonsingular heq hy)
  let P₁ := mkPt 2 9 (by decide) (by decide)
  let P₁2 := mkPt 24 28 (by decide) (by decide)
  let P₁3 := mkPt 24 3 (by decide) (by decide)
  have h2 : 2 • P₁ = P₁2 := by
    rw [two_nsmul]
    exact shortWeierstrass_double (ℓ := 11) (by decide) (by decide) (by decide) (by decide)
  have h3 : 3 • P₁ = P₁3 := by
    rw [show 3 • P₁ = 2 • P₁ + P₁ by module, h2]
    exact shortWeierstrass_add_X_ne (ℓ := 22) (by decide) (by decide) (by decide) (by decide)
  have h5_1 : 5 • P₁ = 0 := by
    rw [show 5 • P₁ = 2 • P₁ + 3 • P₁ by module, h2, h3]
    exact shortWeierstrass_add_neg (by decide)
  let P₂ := mkPt 3 10 (by decide) (by decide)
  let P₂2 := mkPt 30 14 (by decide) (by decide)
  let P₂4 := mkPt 3 21 (by decide) (by decide)
  have h2' : 2 • P₂ = P₂2 := by
    rw [two_nsmul]
    exact shortWeierstrass_double (ℓ := 6) (by decide) (by decide) (by decide) (by decide)
  have h4' : 4 • P₂ = P₂4 := by
    rw [show 4 • P₂ = 2 • P₂ + 2 • P₂ by module, h2']
    exact shortWeierstrass_double (ℓ := 30) (by decide) (by decide) (by decide) (by decide)
  have h5_2 : 5 • P₂ = 0 := by
    rw [show 5 • P₂ = 4 • P₂ + P₂ by module, h4']
    exact shortWeierstrass_add_neg (by decide)
  have hind : ∀ a : Fin 5, a.val • P₁ ≠ P₂ := fun ⟨a, ha⟩ ↦ by
    interval_cases a
    · simp [P₂, mkPt]
    · rw [one_nsmul]; exact some_ne_of_x_ne (by decide)
    · rw [h2]; exact some_ne_of_x_ne (by decide)
    · rw [show (3 : ℕ) • P₁ = -(2 • P₁) from sub_nsmul_eq_neg_of_nsmul_eq_zero 2 h5_1 (by omega),
        h2]; exact neg_some_ne_of_x_ne (by decide)
    · rw [show (4 : ℕ) • P₁ = -(1 • P₁) from sub_nsmul_eq_neg_of_nsmul_eq_zero 1 h5_1 (by omega),
        one_nsmul]; exact neg_some_ne_of_x_ne (by decide)
  exact nonempty_addEquiv_prod_zmod_prime_of_generators W P₁ P₂
    (by simp [P₁, mkPt]) h5_1 h5_2 hind (by norm_num) (by norm_num)

end Papers.arxiv_2010_15543

end
