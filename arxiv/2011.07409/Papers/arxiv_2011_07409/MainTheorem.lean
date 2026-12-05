module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Mishra, Rene Schoof, Lawrence C.
   Washington, "Class groups of real cyclotomic fields", arXiv:2011.07409v1,
   https://arxiv.org/abs/2011.07409, DOI: https://doi.org/10.1007/s00605-020-01499-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.RingTheory.ClassGroup.Basic
public import Papers.arxiv_2011_07409.RealCyclotomic
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Papers.arxiv_2011_07409.CohomologyClassGroup
import Papers.arxiv_2011_07409.CyclotomicNorms
import Papers.arxiv_2011_07409.FieldExtensions
import Papers.arxiv_2011_07409.UchidaCubic
import Papers.arxiv_2011_07409.YamamotoRealQuadratic
import TauCeti.FieldTheory.Galois.Abelian.Basic
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.ClassFieldTheory.Local.Conductor.Basic
import TauCeti.NumberTheory.ClassGroup.Equiv
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Inertia
import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex

/-!
# Main Theorem: Real Cyclotomic Fields with Prescribed Class-Group Subgroups

This module completes the formalization of Theorem 1 of Mishra–Schoof–Washington
(*Class groups of real cyclotomic fields*, `arXiv:2011.07409v1`) by giving both independent proofs
from the paper under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **First proof (Section 3)**: decomposes a finite abelian group $G = G_2 \oplus G_2'$, lifts
   $G_2'$ from a compositum of real quadratic fields (Yamamoto–Weinberger + Lemma 2) and $G_2$ from
   a compositum of cyclic cubic fields (Uchida + Lemma 2), transfers both to a common real
   cyclotomic field $\mathbb{Q}(\zeta_n)^+$ via Proposition 3 / Theorem 4, and iterates over
   disjoint ramified primes to obtain infinitely many real cyclotomic fields with no containment
   relations among them.
2. **Second proof (Section 6)**: surjects $(\mathbb{Z}/M\mathbb{Z})^T$ onto $G$ and applies
   Corollary 9 with Dirichlet's theorem on primes in arithmetic progressions to obtain, for any
   finite set $S$ of primes, a real cyclotomic field $\mathbb{Q}(\zeta_n)^+$ unramified at all
   primes in $S$ whose class group contains $G$, and iterates to obtain infinitely many pairwise
   non-containing real cyclotomic fields.

## Main declarations

* `Papers.arxiv_2011_07409.thm1_first_proof`: Theorem 1 via Section 3, producing an infinite
  family of real cyclotomic fields with no containment relations among them.
* `Papers.arxiv_2011_07409.thm1_second_proof_unramified_at`: Section 1 / Section 6 result
  producing, for any finite set $S$ of primes, a real cyclotomic field $\mathbb{Q}(\zeta_n)^+$
  unramified at all primes in $S$ whose class group contains $G$.
* `Papers.arxiv_2011_07409.thm1_second_proof`: second independent proof of Theorem 1 via
  Section 6 (Corollary 9 and Dirichlet's theorem).
* `Papers.arxiv_2011_07409.thm1`: headline statement of Theorem 1.

## Source correspondence

* `main.tex`:
  * Section 1, Theorem 1 (`lines 67–69`) and remarks (`lines 74–77`).
  * Section 3 (`lines 146–170`): `thm1_first_proof`.
  * Section 6 (`lines 333–340`): `thm1_second_proof_unramified_at`, `thm1_second_proof`.
-/

public section

open IntermediateField IsDedekindDomain NumberField TauCeti.ClassFieldTheory
open scoped NumberField DirectSum AdicCompletionExtension

namespace Papers.arxiv_2011_07409

/-! ### Part 1: Finite Abelian Group Decomposition and Subgroup Helpers -/

section FiniteAbelianHelpers

private def zmodAddEquivOfEq {a b : ℕ} (h : a = b) : ZMod a ≃+ ZMod b :=
  h ▸ AddEquiv.refl (ZMod a)

private theorem exists_subgroup_mulEquiv_of_surj_on_subgroup {A B : Type*}
    [CommGroup A] [Finite A] [CommGroup B] (f : A →* B) (H : Subgroup B)
    (hH : H ≤ f.range) :
    ∃ K : Subgroup A, Nonempty (K ≃* H) := by
  let A₀ : Subgroup A := H.comap f
  let f₀ : A₀ →* H := (f.comp A₀.subtype).codRestrict H (fun x ↦ x.2)
  have hf₀ : Function.Surjective f₀ := by
    rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := hH hb
    refine ⟨⟨a, ?_⟩, Subtype.ext ha⟩
    simpa [A₀, ha] using hb
  exact exists_subgroup_equiv_of_surjective A₀ f₀ hf₀

private theorem exists_subgroup_prod_of_coprime_cards {A : Type*} [CommGroup A] [Finite A]
    (H₁ H₂ : Subgroup A) (hcop : Nat.Coprime (Nat.card H₁) (Nat.card H₂)) :
    ∃ H : Subgroup A, Nonempty (H ≃* H₁ × H₂) := by
  have _ : Fintype H₁ := Fintype.ofFinite H₁
  have _ : Fintype H₂ := Fintype.ofFinite H₂
  have hdisj : H₁ ⊓ H₂ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_bot]
    have h1 : orderOf x ∣ Nat.card H₁ := by
      have hx1 : (⟨x, hx.1⟩ : H₁) ^ Nat.card H₁ = 1 := by
        rw [Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      rw [orderOf_dvd_iff_pow_eq_one]
      exact congrArg Subtype.val hx1
    have h2 : orderOf x ∣ Nat.card H₂ := by
      have hx2 : (⟨x, hx.2⟩ : H₂) ^ Nat.card H₂ = 1 := by
        rw [Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      rw [orderOf_dvd_iff_pow_eq_one]
      exact congrArg Subtype.val hx2
    have hdvd1 : orderOf x ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd h1 h2
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd1)
  let φ : H₁ × H₂ →* ↥(H₁ ⊔ H₂) :=
    { toFun := fun p ↦ ⟨p.1.1 * p.2.1, Subgroup.mul_mem_sup p.1.2 p.2.2⟩
      map_one' := by ext; simp
      map_mul' := fun p q ↦ by ext; simp [mul_comm, mul_left_comm] }
  have hbij : Function.Bijective φ := by
    constructor
    · intro p q hpq
      have hval : p.1.1 * p.2.1 = q.1.1 * q.2.1 := congrArg Subtype.val hpq
      have heq : q.1.1⁻¹ * p.1.1 = q.2.1 * p.2.1⁻¹ := by
        calc q.1.1⁻¹ * p.1.1
            = q.1.1⁻¹ * (p.1.1 * p.2.1) * p.2.1⁻¹ := by group
          _ = q.1.1⁻¹ * (q.1.1 * q.2.1) * p.2.1⁻¹ := by rw [hval]
          _ = q.2.1 * p.2.1⁻¹ := by group
      have hmem1 : q.1.1⁻¹ * p.1.1 ∈ H₁ := H₁.mul_mem (H₁.inv_mem q.1.2) p.1.2
      have hmem2 : q.1.1⁻¹ * p.1.1 ∈ H₂ := heq ▸ H₂.mul_mem q.2.2 (H₂.inv_mem p.2.2)
      have hbot : q.1.1⁻¹ * p.1.1 = 1 := by
        have h : q.1.1⁻¹ * p.1.1 ∈ (H₁ ⊓ H₂ : Subgroup A) := ⟨hmem1, hmem2⟩
        rwa [hdisj, Subgroup.mem_bot] at h
      have h1 : p.1 = q.1 := Subtype.ext (inv_mul_eq_one.mp hbot).symm
      have h2 : p.2 = q.2 := by
        rw [hbot] at heq
        exact Subtype.ext (mul_inv_eq_one.mp heq.symm).symm
      exact Prod.ext h1 h2
    · rintro ⟨x, hx⟩
      rw [Subgroup.mem_sup] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  exact ⟨H₁ ⊔ H₂, ⟨(MulEquiv.ofBijective φ hbij).symm⟩⟩

private theorem exists_surj_pi_zmod (G : Type*) [CommGroup G] [Finite G] :
    ∃ (r M : ℕ), 2 ≤ M ∧
      ∃ φ : (Fin r → Multiplicative (ZMod M)) →* G, Function.Surjective φ := by
  obtain ⟨ι, hFin, n, hn_gt, ⟨eAdd⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' (Additive G)
  let r := Fintype.card ι
  let eι : ι ≃ Fin r := Fintype.equivFin ι
  let M : ℕ := 2 * ∏ i : ι, n i
  have hprod_pos : 0 < ∏ i : ι, n i := Finset.prod_pos fun i _ ↦ by linarith [hn_gt i]
  have hM_ge : 2 ≤ M := by omega
  have _ : NeZero M := ⟨by omega⟩
  have hdvd : ∀ i : ι, n i ∣ M := fun i ↦
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) 2
  have _ : ∀ i : ι, NeZero (n i) := fun i ↦ ⟨by linarith [hn_gt i]⟩
  let castPi : (Fin r → ZMod M) →+ (∀ i : ι, ZMod (n i)) :=
    { toFun := fun f i ↦ ZMod.castHom (hdvd i) (ZMod (n i)) (f (eι i))
      map_zero' := by ext i; exact map_zero (ZMod.castHom (hdvd i) (ZMod (n i)))
      map_add' := fun f g ↦ by
        ext i
        exact map_add (ZMod.castHom (hdvd i) (ZMod (n i))) (f (eι i)) (g (eι i)) }
  have hcastPi_surj : Function.Surjective castPi := by
    intro y
    refine ⟨fun j ↦ ((y (eι.symm j)).val : ZMod M), funext fun i ↦ ?_⟩
    change ZMod.castHom (hdvd i) (ZMod (n i)) ((y (eι.symm (eι i))).val : ZMod M) = y i
    rw [eι.symm_apply_apply, map_natCast, ZMod.natCast_zmod_val]
  let eDirectPi : (⨁ i : ι, ZMod (n i)) ≃+ (∀ i : ι, ZMod (n i)) :=
    (DirectSum.linearEquivFunOnFintype ℤ ι (fun i ↦ ZMod (n i))).toAddEquiv
  let eAll : Additive G ≃+ (∀ i : ι, ZMod (n i)) := eAdd.trans eDirectPi
  let eMul : G ≃* ∀ i : ι, Multiplicative (ZMod (n i)) :=
    { toFun := fun x i ↦ Multiplicative.ofAdd (eAll (Additive.ofMul x) i)
      invFun := fun f ↦ Additive.toMul (eAll.symm (fun i ↦ (f i).toAdd))
      left_inv := fun x ↦ by
        change Additive.toMul (eAll.symm (eAll (Additive.ofMul x))) = x
        simp
      right_inv := fun f ↦ by
        funext i
        change Multiplicative.ofAdd (eAll (eAll.symm (fun j ↦ (f j).toAdd)) i) = f i
        simp
      map_mul' := fun x y ↦ by
        funext i
        change Multiplicative.ofAdd (eAll (Additive.ofMul x + Additive.ofMul y) i) =
          Multiplicative.ofAdd (eAll (Additive.ofMul x) i) *
            Multiplicative.ofAdd (eAll (Additive.ofMul y) i)
        rw [map_add]
        rfl }
  let castMul : (Fin r → Multiplicative (ZMod M)) →* ∀ i : ι, Multiplicative (ZMod (n i)) :=
    { toFun := fun f i ↦ Multiplicative.ofAdd (castPi (fun j ↦ (f j).toAdd) i)
      map_one' := by ext i; exact map_zero (ZMod.castHom (hdvd i) (ZMod (n i)))
      map_mul' := fun f g ↦ by
        ext i
        exact map_add (ZMod.castHom (hdvd i) (ZMod (n i))) (f (eι i)).toAdd (g (eι i)).toAdd }
  have hcastMul_surj : Function.Surjective castMul := by
    intro y
    obtain ⟨x, hx⟩ := hcastPi_surj (fun i ↦ (y i).toAdd)
    refine ⟨fun j ↦ Multiplicative.ofAdd (x j), funext fun i ↦ ?_⟩
    have hi := congrFun hx i
    simpa [castMul] using congrArg Multiplicative.ofAdd hi
  refine ⟨r, M, hM_ge, eMul.symm.toMonoidHom.comp castMul,
    eMul.symm.surjective.comp hcastMul_surj⟩

private theorem zmodAddEquivOfEq_trans {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : ZMod a) :
    zmodAddEquivOfEq h2 (zmodAddEquivOfEq h1 x) = zmodAddEquivOfEq (h1.trans h2) x := by
  subst h1
  subst h2
  rfl

private theorem zmodAddEquivOfEq_fn_apply {ι : Type*} (m : ι → ℕ) (f : ∀ i, ZMod (m i))
    {x i : ι} (hx : x = i) (hEq : m x = m i) :
    zmodAddEquivOfEq hEq (f x) = f i := by
  subst hx
  rfl

private theorem exists_mulEquiv_prod_two_odd (G : Type*) [CommGroup G] [Finite G] :
    ∃ (s₂ sOdd : ℕ) (k : Fin s₂ → ℕ) (r : Fin sOdd → ℕ),
      (∀ i, 1 ≤ k i) ∧ (∀ j, Odd (r j)) ∧
      Nonempty (G ≃*
        (∀ i : Fin s₂, Multiplicative (ZMod (2 ^ k i))) ×
        (∀ j : Fin sOdd, Multiplicative (ZMod (r j)))) := by
  classical
  obtain ⟨ι, hFin, p, hp, e, ⟨eAdd⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive G)
  let I₂ : Finset ι := Finset.univ.filter fun i ↦ p i = 2 ∧ 1 ≤ e i
  let IOdd : Finset ι := Finset.univ.filter fun i ↦ p i ≠ 2 ∧ 1 ≤ e i
  let s₂ := I₂.card
  let sOdd := IOdd.card
  let e₂ : Fin s₂ ≃ ↥I₂ := I₂.equivFin.symm
  let eOdd : Fin sOdd ≃ ↥IOdd := IOdd.equivFin.symm
  let k : Fin s₂ → ℕ := fun i ↦ e (e₂ i).1
  let r : Fin sOdd → ℕ := fun j ↦ p (eOdd j).1 ^ e (eOdd j).1
  have hk : ∀ i, 1 ≤ k i := fun i ↦ ((Finset.mem_filter.mp (e₂ i).2).2).2
  have hp_eq2 : ∀ i : Fin s₂, p (e₂ i).1 ^ e (e₂ i).1 = 2 ^ k i := fun i ↦ by
    dsimp only [k]
    rw [((Finset.mem_filter.mp (e₂ i).2).2).1]
  have hr : ∀ j, Odd (r j) := fun j ↦ by
    have hne2 : p (eOdd j).1 ≠ 2 := ((Finset.mem_filter.mp (eOdd j).2).2).1
    exact ((hp (eOdd j).1).odd_of_ne_two hne2).pow
  have h2_inv : ∀ (i : ι) (h₂ : i ∈ I₂), 2 ^ k (e₂.symm ⟨i, h₂⟩) = p i ^ e i := by
    intro i h₂
    have hidx : (e₂ (e₂.symm ⟨i, h₂⟩)).1 = i := congrArg Subtype.val (e₂.apply_symm_apply _)
    dsimp only [k]
    rw [hidx, (Finset.mem_filter.mp h₂).2.1]
  have hOdd_inv : ∀ (i : ι) (hOdd : i ∈ IOdd), r (eOdd.symm ⟨i, hOdd⟩) = p i ^ e i := by
    intro i hOdd
    have hidx : (eOdd (eOdd.symm ⟨i, hOdd⟩)).1 = i := congrArg Subtype.val (eOdd.apply_symm_apply _)
    dsimp only [r]
    rw [hidx]
  let eDirectPi : (⨁ i : ι, ZMod (p i ^ e i)) ≃+ (∀ i : ι, ZMod (p i ^ e i)) :=
    (DirectSum.linearEquivFunOnFintype ℤ ι (fun i ↦ ZMod (p i ^ e i))).toAddEquiv
  let splitAdd : (∀ i : ι, ZMod (p i ^ e i)) ≃+
      (∀ i : Fin s₂, ZMod (2 ^ k i)) × (∀ j : Fin sOdd, ZMod (r j)) :=
    { toFun := fun f ↦
        (fun i ↦ zmodAddEquivOfEq (hp_eq2 i) (f (e₂ i).1), fun j ↦ f (eOdd j).1)
      invFun := fun fg i ↦
        if h₂ : i ∈ I₂ then
          zmodAddEquivOfEq (h2_inv i h₂) (fg.1 (e₂.symm ⟨i, h₂⟩))
        else if hOdd : i ∈ IOdd then
          zmodAddEquivOfEq (hOdd_inv i hOdd) (fg.2 (eOdd.symm ⟨i, hOdd⟩))
        else 0
      left_inv := fun f ↦ by
        funext i
        dsimp only
        split_ifs with h₂ hOdd
        · rw [zmodAddEquivOfEq_trans]
          have hidx : (e₂ (e₂.symm ⟨i, h₂⟩)).1 = i := congrArg Subtype.val (e₂.apply_symm_apply _)
          exact zmodAddEquivOfEq_fn_apply (fun l ↦ p l ^ e l) f hidx _
        · have hidx : (eOdd (eOdd.symm ⟨i, hOdd⟩)).1 = i :=
            congrArg Subtype.val (eOdd.apply_symm_apply _)
          exact zmodAddEquivOfEq_fn_apply (fun l ↦ p l ^ e l) f hidx _
        · have he0 : e i = 0 := by
            by_contra hne
            have h1 : 1 ≤ e i := Nat.one_le_iff_ne_zero.mpr hne
            by_cases hp2 : p i = 2
            · exact h₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp2, h1⟩)
            · exact hOdd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp2, h1⟩)
          have hsub : Subsingleton (ZMod (p i ^ e i)) := by
            rw [he0, pow_zero]
            infer_instance
          exact Subsingleton.elim _ _
      right_inv := fun ⟨f₁, f₂⟩ ↦ by
        apply Prod.ext
        · funext i
          dsimp only
          have hmem : (e₂ i).1 ∈ I₂ := (e₂ i).2
          simp only [hmem, ↓reduceDIte]
          rw [zmodAddEquivOfEq_trans]
          have hsym : e₂.symm ⟨(e₂ i).1, hmem⟩ = i := e₂.symm_apply_apply i
          generalize_proofs hEq
          revert hEq hsym
          generalize e₂.symm ⟨(e₂ i).1, hmem⟩ = j
          rintro rfl _
          rfl
        · funext i
          dsimp only
          have hmem : (eOdd i).1 ∈ IOdd := (eOdd i).2
          have hnot : (eOdd i).1 ∉ I₂ := fun h2 ↦
            (Finset.mem_filter.mp hmem).2.1 (Finset.mem_filter.mp h2).2.1
          simp only [hnot, hmem, ↓reduceDIte]
          have hsym : eOdd.symm ⟨(eOdd i).1, hmem⟩ = i := eOdd.symm_apply_apply i
          generalize_proofs hEq
          revert hEq hsym
          generalize eOdd.symm ⟨(eOdd i).1, hmem⟩ = j
          rintro rfl _
          rfl
      map_add' := fun f g ↦ by
        apply Prod.ext
        · funext i
          exact map_add (zmodAddEquivOfEq (hp_eq2 i)) (f (e₂ i).1) (g (e₂ i).1)
        · rfl }
  let eTotalAdd : Additive G ≃+
      (∀ i : Fin s₂, ZMod (2 ^ k i)) × (∀ j : Fin sOdd, ZMod (r j)) :=
    (eAdd.trans eDirectPi).trans splitAdd
  let eMul : G ≃*
      (∀ i : Fin s₂, Multiplicative (ZMod (2 ^ k i))) ×
      (∀ j : Fin sOdd, Multiplicative (ZMod (r j))) :=
    { toFun := fun x ↦
        (fun i ↦ Multiplicative.ofAdd (eTotalAdd (Additive.ofMul x)).1 i,
         fun j ↦ Multiplicative.ofAdd (eTotalAdd (Additive.ofMul x)).2 j)
      invFun := fun fg ↦
        Additive.toMul (eTotalAdd.symm (fun i ↦ (fg.1 i).toAdd, fun j ↦ (fg.2 j).toAdd))
      left_inv := fun x ↦ by
        change Additive.toMul (eTotalAdd.symm (eTotalAdd (Additive.ofMul x))) = x
        simp
      right_inv := fun ⟨f₁, f₂⟩ ↦ by
        apply Prod.ext
        · funext i
          change Multiplicative.ofAdd
            (eTotalAdd (eTotalAdd.symm (fun l ↦ (f₁ l).toAdd, fun l ↦ (f₂ l).toAdd))).1 i = f₁ i
          rw [AddEquiv.apply_symm_apply]
          rfl
        · funext i
          change Multiplicative.ofAdd
            (eTotalAdd (eTotalAdd.symm (fun l ↦ (f₁ l).toAdd, fun l ↦ (f₂ l).toAdd))).2 i = f₂ i
          rw [AddEquiv.apply_symm_apply]
          rfl
      map_mul' := fun x y ↦ by
        apply Prod.ext
        · funext i
          simp only [ofMul_mul, map_add]
          rfl
        · funext i
          simp only [ofMul_mul, map_add]
          rfl }
  exact ⟨s₂, sOdd, k, r, hk, hr, ⟨eMul⟩⟩

end FiniteAbelianHelpers

/-! ### Part 2: Ramification, Non-Containment, and Real Cyclotomic Embeddings -/

section RamificationAndNonContainment

private theorem not_mem_ramifiedPrimes_realCyclotomicField_of_not_dvd {n p : ℕ} [NeZero n]
    (hp : p.Prime) (hpn : ¬ p ∣ n) :
    p ∉ NumberField.ramifiedPrimes (realCyclotomicField n) := by
  rw [NumberField.mem_ramifiedPrimes_iff]
  rintro ⟨_, hram⟩
  apply hram
  intro Q hQ_prime hQ_over
  have hQ_ne : Q ≠ ⊥ := by
    intro hbot
    have hmem : ((p : ℤ) : 𝓞 (realCyclotomicField n)) ∈ Q := by
      have h := Ideal.LiesOver.over (p := Ideal.span {(p : ℤ)}) (P := Q)
      have hp_mem : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span rfl
      rw [h] at hp_mem
      exact hp_mem
    rw [hbot, Ideal.mem_bot] at hmem
    have : (p : ℤ) = 0 := Int.cast_eq_zero.mp hmem
    exact hp.ne_zero (Int.ofNat_eq_zero.mp this)
  let w : HeightOneSpectrum (𝓞 (realCyclotomicField n)) := ⟨Q, hQ_prime, hQ_ne⟩
  exact isUnramifiedAt_realCyclotomicField_of_not_dvd n hp hpn w

private theorem ramifiedPrimes_subset_of_algHom {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (f : K →ₐ[ℚ] L) :
    NumberField.ramifiedPrimes K ⊆ NumberField.ramifiedPrimes L := by
  let _ : Algebra K L := f.toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  intro p hp
  rw [NumberField.mem_ramifiedPrimes_iff] at hp ⊢
  refine ⟨hp.1, fun hunr ↦ hp.2 ?_⟩
  intro P hP_prime hP_over
  obtain ⟨Q, hQ_prime, hQ_over⟩ := P.nonempty_primesOver (S := 𝓞 L)
  have _ : Q.IsPrime := hQ_prime
  have hQ_over_p : Q.LiesOver (Ideal.span {(p : ℤ)}) :=
    Ideal.LiesOver.trans Q P (Ideal.span {(p : ℤ)})
  have hQ_unr : Algebra.IsUnramifiedAt ℤ Q := hunr Q hQ_prime hQ_over_p
  exact Algebra.IsUnramifiedAt.of_liesOver ℤ P Q

private theorem nonempty_algHom_realCyclotomicField_of_dvd {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m ∣ n) :
    Nonempty (realCyclotomicField m →ₐ[ℚ] realCyclotomicField n) := by
  let Km := CyclotomicField m ℚ
  let Kn := CyclotomicField n ℚ
  have _ : IsCyclotomicExtension {m} ℚ Km := CyclotomicField.isCyclotomicExtension m ℚ
  have _ : IsAbelianGalois ℚ Km := IsCyclotomicExtension.isAbelianGalois {m} ℚ Km
  have hcond_m : Ideal.absNorm (abelianConductor ℚ Km).finitePart ∣ m :=
    (nonempty_algHom_cyclotomicField_iff (E := Km) (n := m)).mp ⟨AlgHom.id ℚ Km⟩
  obtain ⟨f⟩ := (nonempty_algHom_cyclotomicField_iff (E := Km) (n := n)).mpr (hcond_m.trans hmn)
  have hreal : ∀ x : realCyclotomicField m, f x.1 ∈ realCyclotomicField n := by
    intro x
    rw [mem_realCyclotomicField_iff]
    let φ : Kn →+* ℂ := Classical.choice inferInstance
    apply φ.injective
    rw [complexEmbedding_cyclotomicConjAut n φ (f x.1)]
    have hconj : starRingEnd ℂ ((φ.comp f.toRingHom) x.1) = (φ.comp f.toRingHom) x.1 := by
      rw [← complexEmbedding_cyclotomicConjAut m (φ.comp f.toRingHom) x.1]
      congr 1
      exact (mem_realCyclotomicField_iff m x.1).mp x.2
    exact hconj
  exact ⟨(f.comp (realCyclotomicField m).val).codRestrict
    (realCyclotomicField n).toSubalgebra hreal⟩

private theorem mem_ramifiedPrimes_realCyclotomicField_of_five_le_of_dvd {q n : ℕ} [NeZero n]
    (hq : q.Prime) (hq5 : 5 ≤ q) (hqn : q ∣ n) :
    q ∈ NumberField.ramifiedPrimes (realCyclotomicField n) := by
  have _ : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨f⟩ := nonempty_algHom_realCyclotomicField_of_dvd hqn
  apply ramifiedPrimes_subset_of_algHom f
  have hfin_ne : Module.finrank ℚ (realCyclotomicField q) ≠ 1 := by
    rw [finrank_realCyclotomicField q (by omega), Nat.totient_prime hq]
    omega
  obtain ⟨p, hp⟩ :=
    (NumberField.ramifiedPrimes_nonempty_iff (K := realCyclotomicField q)).mpr hfin_ne
  have hp_prime : p.Prime := NumberField.prime_of_mem_ramifiedPrimes hp
  have hpq : p ∣ q := by
    by_contra hndvd
    exact not_mem_ramifiedPrimes_realCyclotomicField_of_not_dvd hp_prime hndvd hp
  rcases (Nat.dvd_prime hq).mp hpq with h1 | rfl
  · exact absurd h1 hp_prime.ne_one
  · exact hp

private theorem isEmpty_algHom_realCyclotomicField_of_prime_dvd_not_dvd {n₁ n₂ q : ℕ}
    [NeZero n₁] [NeZero n₂] (hq : q.Prime) (hq5 : 5 ≤ q) (h1 : q ∣ n₁) (h2 : ¬ q ∣ n₂) :
    IsEmpty (realCyclotomicField n₁ →ₐ[ℚ] realCyclotomicField n₂) := by
  refine ⟨fun f ↦ ?_⟩
  have hram1 : q ∈ NumberField.ramifiedPrimes (realCyclotomicField n₁) :=
    mem_ramifiedPrimes_realCyclotomicField_of_five_le_of_dvd hq hq5 h1
  have hram2 : q ∈ NumberField.ramifiedPrimes (realCyclotomicField n₂) :=
    ramifiedPrimes_subset_of_algHom f hram1
  exact not_mem_ramifiedPrimes_realCyclotomicField_of_not_dvd hq h2 hram2

private theorem exists_conductor_algHom_realCyclotomicField (E : Type) [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] [IsTotallyReal E] :
    ∃ (n : ℕ) (_ : NeZero n),
      Nonempty (E →ₐ[ℚ] realCyclotomicField n) ∧
      (∀ p : ℕ, p.Prime → (p ∣ n ↔ p ∈ NumberField.ramifiedPrimes E)) := by
  let 𝔪 := abelianConductor ℚ E
  let n : ℕ := Ideal.absNorm 𝔪.finitePart
  have hfin_ne : 𝔪.finitePart ≠ ⊥ := 𝔪.finitePart_ne_bot
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h ↦ hfin_ne (Ideal.absNorm_eq_zero_iff.mp h)
  have _ : NeZero n := ⟨hn_pos.ne'⟩
  obtain ⟨f⟩ := (nonempty_algHom_cyclotomicField_iff (E := E) (n := n)).mpr dvd_rfl
  have hreal : ∀ x : E, f x ∈ realCyclotomicField n := by
    intro x
    rw [mem_realCyclotomicField_iff]
    let φ : CyclotomicField n ℚ →+* ℂ := Classical.choice inferInstance
    apply φ.injective
    rw [complexEmbedding_cyclotomicConjAut n φ (f x)]
    have hReal : (InfinitePlace.mk (φ.comp f.toRingHom)).IsReal :=
      IsTotallyReal.isReal (InfinitePlace.mk (φ.comp f.toRingHom))
    have hConj : ComplexEmbedding.conjugate (φ.comp f.toRingHom) = φ.comp f.toRingHom :=
      (InfinitePlace.isReal_mk_iff).mp hReal
    exact RingHom.congr_fun hConj x
  refine ⟨n, inferInstance, ⟨f.codRestrict (realCyclotomicField n).toSubalgebra hreal⟩,
    fun p hp ↦ ?_⟩
  constructor
  · intro hp_dvd
    by_contra hnot_ram
    rw [NumberField.mem_ramifiedPrimes_iff] at hnot_ram
    push Not at hnot_ram
    have hunr : Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(p : ℤ)}) := hnot_ram hp
    let eQ : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
    let I : Ideal (𝓞 ℚ) := Ideal.span {((p : ℤ) : 𝓞 ℚ)}
    have hI_comap : I = Ideal.comap eQ.toRingHom (Ideal.span {(p : ℤ)}) := by
      ext x
      simp only [I, Ideal.mem_comap, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨eQ a, by simp⟩
      · rintro ⟨a, ha⟩
        refine ⟨eQ.symm a, eQ.injective ?_⟩
        simpa using ha
    have hI_prime : I.IsPrime := by
      rw [hI_comap]
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hspan : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime :=
        (Ideal.span_singleton_prime hp_int.ne_zero).mpr hp_int
      exact hspan.comap eQ.toRingHom
    have hI_ne : I ≠ ⊥ := by
      intro hbot
      have hmem : ((p : ℤ) : 𝓞 ℚ) ∈ I := Ideal.subset_span rfl
      rw [hbot, Ideal.mem_bot] at hmem
      have : (p : ℤ) = 0 := Int.cast_eq_zero.mp hmem
      exact hp.ne_zero (Int.ofNat_eq_zero.mp this)
    let v : HeightOneSpectrum (𝓞 ℚ) := ⟨I, hI_prime, hI_ne⟩
    obtain ⟨Q, hQ_prime, hQ_over⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 E)
    have _ : Q.IsPrime := hQ_prime
    have hQ_ne : Q ≠ ⊥ := by
      intro hbot
      have hmem : ((p : ℤ) : 𝓞 E) ∈ Q := by
        have h := Ideal.LiesOver.over (p := v.asIdeal) (P := Q)
        have hv : ((p : ℤ) : 𝓞 ℚ) ∈ v.asIdeal := Ideal.subset_span rfl
        rw [h] at hv
        simpa using hv
      rw [hbot, Ideal.mem_bot] at hmem
      have : (p : ℤ) = 0 := Int.cast_eq_zero.mp hmem
      exact hp.ne_zero (Int.ofNat_eq_zero.mp this)
    let w : HeightOneSpectrum (𝓞 E) := ⟨Q, hQ_prime, hQ_ne⟩
    have hQ_over_int : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
      refine ⟨?_⟩
      ext z
      have h := Ideal.LiesOver.over (p := v.asIdeal) (P := Q)
      have hz : (z : 𝓞 ℚ) ∈ v.asIdeal ↔ z ∈ Ideal.span {(p : ℤ)} := by
        change (z : 𝓞 ℚ) ∈ I ↔ z ∈ Ideal.span {(p : ℤ)}
        rw [hI_comap, Ideal.mem_comap]
        simp [eQ]
      rw [← hz, h]
      simp
    have hQ_unr_int : Algebra.IsUnramifiedAt ℤ Q := hunr Q hQ_prime hQ_over_int
    have _ : Algebra.IsUnramifiedAt (𝓞 ℚ) w.asIdeal :=
      Algebra.IsUnramifiedAt.of_restrictScalars ℤ w.asIdeal
    let _ : Finite (𝓞 ℚ ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    let _ : Finite (𝓞 E ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
    have _ : TauCeti.IsUnramified (v.adicCompletion ℚ) (w.adicCompletion E) :=
      HeightOneSpectrum.isUnramified_adicCompletion_of_isUnramifiedAt (R := 𝓞 ℚ) (K := ℚ)
        (L := E) (B := 𝓞 E) (v := v) (w := w)
    have hexp0 : 𝔪.exponent v = 0 := by
      rw [exponent_abelianConductor (K := ℚ) (L := E) (v := v) (w := w)]
      exact conductorExponent_eq_zero_of_isUnramified (v.adicCompletion ℚ) (w.adicCompletion E)
    have hv_not_dvd : ¬ v.asIdeal ∣ 𝔪.finitePart := by
      intro hdvd
      have hmem : v ∈ 𝔪.support :=
        (TauCeti.GlobalNumberFields.Modulus.mem_support_iff 𝔪 v).mpr hdvd
      have hne : 𝔪.exponent v ≠ 0 :=
        (TauCeti.GlobalNumberFields.Modulus.mem_support_iff_exponent_ne_zero 𝔪 v).mp hmem
      exact hne hexp0
    have hv_dvd : v.asIdeal ∣ 𝔪.finitePart := by
      rw [Ideal.dvd_iff_le]
      let Jint : Ideal ℤ := 𝔪.finitePart.map eQ.toRingHom
      obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal Jint
      have hgnat : g.natAbs = n := by
        have h1 : Ideal.absNorm 𝔪.finitePart = Nat.card (𝓞 ℚ ⧸ 𝔪.finitePart) :=
          Ideal.absNorm_apply 𝔪.finitePart
        have h2 : Nat.card (ℤ ⧸ Ideal.span {g}) = g.natAbs := by
          rw [Nat.card_congr (Int.quotientSpanEquivZMod g).toEquiv]
          exact Nat.card_zmod g.natAbs
        have h3 : Nat.card (𝓞 ℚ ⧸ 𝔪.finitePart) = Nat.card (ℤ ⧸ Jint) := by
          let eQuot : (𝓞 ℚ ⧸ 𝔪.finitePart) ≃+* (ℤ ⧸ Jint) :=
            Ideal.quotientEquiv 𝔪.finitePart Jint eQ rfl
          exact Nat.card_congr eQuot.toEquiv
        change g.natAbs = Ideal.absNorm 𝔪.finitePart
        rw [h1, h3, hg, h2]
      have hp_dvd_g : (p : ℤ) ∣ g := by
        rw [Int.natCast_dvd]
        exact hgnat.symm ▸ hp_dvd
      intro x hx
      have hx_Jint : eQ x ∈ Jint := Ideal.mem_map_of_mem eQ.toRingHom hx
      rw [hg, Ideal.mem_span_singleton] at hx_Jint
      have hp_dvd_ex : (p : ℤ) ∣ eQ x := hp_dvd_g.trans hx_Jint
      change x ∈ I
      rw [hI_comap, Ideal.mem_comap, Ideal.mem_span_singleton]
      exact hp_dvd_ex
    exact hv_not_dvd hv_dvd
  · intro hp_ram
    have hp_ram_cyc : p ∈ NumberField.ramifiedPrimes (CyclotomicField n ℚ) :=
      ramifiedPrimes_subset_of_algHom f hp_ram
    have _ : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
      CyclotomicField.isCyclotomicExtension n ℚ
    exact ((IsCyclotomicExtension.Rat.mem_ramifiedPrimes_iff (n := n)
      (K := CyclotomicField n ℚ)).mp hp_ram_cyc).2.1

private theorem exists_pairwise_noncontaining_sequence (P : ∀ n : ℕ, [NeZero n] → Prop)
    (hstep : ∀ S : Finset ℕ,
      ∃ (n : ℕ) (_ : NeZero n), P n ∧
        (∀ p ∈ S, p.Prime → ¬ p ∣ n) ∧
        (∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∉ S ∧ q ∣ n)) :
    ∃ (n : ℕ → ℕ) (hn : ∀ k, 0 < n k),
      (∀ k, have _ : NeZero (n k) := ⟨(hn k).ne'⟩; P (n k)) ∧
      (∀ i j, i ≠ j →
        have _ : NeZero (n i) := ⟨(hn i).ne'⟩
        have _ : NeZero (n j) := ⟨(hn j).ne'⟩
        IsEmpty (realCyclotomicField (n i) →ₐ[ℚ] realCyclotomicField (n j))) := by
  have hstep' : ∀ S : Finset ℕ,
      ∃ n : ℕ, 0 < n ∧ (∀ h : NeZero n, P n) ∧
        (∀ p ∈ S, p.Prime → ¬ p ∣ n) ∧
        (∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∉ S ∧ q ∣ n) := by
    intro S
    obtain ⟨n, hn, hP, hS, hq⟩ := hstep S
    exact ⟨n, NeZero.pos n, fun _ ↦ hP, hS, hq⟩
  choose next hnext_pos hnext_P hnext_avoid hnext_fresh using hstep'
  let seq : ℕ → Σ _n : ℕ, Finset ℕ :=
    Nat.rec
      ⟨next {2, 3}, ({2, 3} : Finset ℕ) ∪ (next {2, 3}).primeFactors⟩
      (fun _ prev ↦ ⟨next prev.2, prev.2 ∪ (next prev.2).primeFactors⟩)
  let n : ℕ → ℕ := fun k ↦ (seq k).1
  let acc : ℕ → Finset ℕ := fun k ↦ (seq k).2
  have hacc_mono : ∀ {i j : ℕ}, i ≤ j → acc i ⊆ acc j := by
    intro i j hij
    induction hij with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact ih.trans Finset.subset_union_left
  have hpf_sub : ∀ k, (n k).primeFactors ⊆ acc k := by
    intro k
    cases k with
    | zero => exact Finset.subset_union_right
    | succ m => exact Finset.subset_union_right
  have hn_pos : ∀ k, 0 < n k := by
    intro k
    cases k with
    | zero => exact hnext_pos {2, 3}
    | succ m => exact hnext_pos (acc m)
  have hn_P : ∀ k (h : NeZero (n k)), P (n k) := by
    intro k h
    cases k with
    | zero => exact hnext_P {2, 3} h
    | succ m => exact hnext_P (acc m) h
  have hn_fresh : ∀ k, ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ n k ∧
      (∀ j, j ≠ k → ¬ q ∣ n j) := by
    intro k
    have hq_ex : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ n k ∧
        (∀ j, j < k → q ∉ acc j) := by
      cases k with
      | zero =>
        obtain ⟨q, hq, hq5, _, hqdvd⟩ := hnext_fresh {2, 3}
        exact ⟨q, hq, hq5, hqdvd, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
      | succ m =>
        obtain ⟨q, hq, hq5, hq_not, hqdvd⟩ := hnext_fresh (acc m)
        exact ⟨q, hq, hq5, hqdvd, fun j hj ↦ fun hmem ↦
          hq_not (hacc_mono (Nat.lt_succ_iff.mp hj) hmem)⟩
    obtain ⟨q, hq, hq5, hqdvd, hnot_lt⟩ := hq_ex
    refine ⟨q, hq, hq5, hqdvd, fun j hjk ↦ ?_⟩
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · intro hqj
      have hmem : q ∈ (n j).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq, hqj, (hn_pos j).ne'⟩
      exact hnot_lt j hlt (hpf_sub j hmem)
    · cases j with
      | zero => omega
      | succ m =>
        have hmem_k : q ∈ acc k := hpf_sub k (Nat.mem_primeFactors.mpr ⟨hq, hqdvd, (hn_pos k).ne'⟩)
        have hmem_m : q ∈ acc m := hacc_mono (Nat.lt_succ_iff.mp hgt) hmem_k
        exact hnext_avoid (acc m) q hmem_m hq
  refine ⟨n, hn_pos, fun k ↦ hn_P k ⟨(hn_pos k).ne'⟩, fun i j hij ↦ ?_⟩
  have _ : NeZero (n i) := ⟨(hn_pos i).ne'⟩
  have _ : NeZero (n j) := ⟨(hn_pos j).ne'⟩
  obtain ⟨q, hq, hq5, hqi, hq_not⟩ := hn_fresh i
  exact isEmpty_algHom_realCyclotomicField_of_prime_dvd_not_dvd hq hq5 hqi (hq_not j hij.symm)

end RamificationAndNonContainment

/-! ### Part 3: Section 3 — First Proof of Theorem 1 -/

section FirstProof

private theorem isGalois_quadraticAlgebra_rat (d : ℕ) [Fact (¬ IsSquare (d : ℚ))] :
    IsGalois ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) := by
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  have hfin : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two (d : ℚ) 0
  have _ : FiniteDimensional ℚ K := Module.finite_of_finrank_eq_succ hfin
  have hsep : Algebra.IsSeparable ℚ K := inferInstance
  have hnorm : Normal ℚ K := by
    refine ⟨fun x ↦ ?_⟩
    let p : Polynomial ℚ :=
      Polynomial.X ^ 2 - Polynomial.C (QuadraticAlgebra.trace x) * Polynomial.X +
        Polynomial.C (QuadraticAlgebra.norm x : ℚ)
    have hp_map : p.map (algebraMap ℚ K) =
        (Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C (star x)) := by
      have hadd : x + star x = algebraMap ℚ K (QuadraticAlgebra.trace x) :=
        (QuadraticAlgebra.algebraMap_trace_eq_add_star (z := x)).symm
      have hmul : x * star x = algebraMap ℚ K (QuadraticAlgebra.norm x : ℚ) :=
        (QuadraticAlgebra.algebraMap_norm_eq_mul_star x).symm
      simp only [p, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C]
      rw [← hadd, ← hmul, Polynomial.C_add, Polynomial.C_mul]
      ring
    have hp_root : Polynomial.aeval x p = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hp_map]
      simp
    have hmin_dvd : minpoly ℚ x ∣ p := minpoly.dvd ℚ x hp_root
    have hmap_dvd : (minpoly ℚ x).map (algebraMap ℚ K) ∣ p.map (algebraMap ℚ K) :=
      Polynomial.map_dvd (algebraMap ℚ K) hmin_dvd
    have hp_splits : (p.map (algebraMap ℚ K)).Splits := by
      rw [hp_map]
      exact (Polynomial.Splits.X_sub_C x).mul (Polynomial.Splits.X_sub_C (star x))
    have hp_ne : p.map (algebraMap ℚ K) ≠ 0 := by
      rw [hp_map]
      exact mul_ne_zero (Polynomial.X_sub_C_ne_zero x) (Polynomial.X_sub_C_ne_zero (star x))
    exact hp_splits.of_dvd hp_ne hmap_dvd
  exact { to_isSeparable := hsep, to_normal := hnorm }

private theorem isAbelianGalois_quadraticAlgebra_rat (d : ℕ) [Fact (¬ IsSquare (d : ℚ))] :
    IsAbelianGalois ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) := by
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  have _ : IsGalois ℚ K := isGalois_quadraticAlgebra_rat d
  have hcard : Nat.card (K ≃ₐ[ℚ] K) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, QuadraticAlgebra.finrank_eq_two (d : ℚ) 0]
  have _ : IsCyclic (K ≃ₐ[ℚ] K) := isCyclic_of_prime_card (p := 2) hcard
  have _ : Std.Commutative (α := K ≃ₐ[ℚ] K) (· * ·) := ⟨IsCyclic.commGroup.mul_comm⟩
  exact {}

private theorem isTotallyReal_quadraticAlgebra_rat (d : ℕ) [Fact (¬ IsSquare (d : ℚ))] :
    IsTotallyReal (QuadraticAlgebra ℚ (d : ℚ) 0) := by
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  let ω : K := QuadraticAlgebra.omega
  have hω2 : ω ^ 2 = algebraMap ℚ K (d : ℚ) := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  have hgen : Algebra.adjoin ℚ ({ω} : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← QuadraticAlgebra.re_smul_add_im_smul x]
    exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin rfl) _)
  exact NumberField.isTotallyReal_of_sq_ratCast_of_nonneg hω2 hgen (Nat.cast_nonneg d)

private theorem isTotallyReal_iSup {Ω : Type*} [Field Ω] [CharZero Ω] {ι : Type*}
    (K : ι → IntermediateField ℚ Ω) [∀ i, IsTotallyReal (K i)] :
    IsTotallyReal ↥(⨆ i, K i) := by
  constructor
  intro v
  rw [InfinitePlace.isReal_iff]
  ext x
  let φ : ↥(⨆ i, K i) →+* ℂ := v.embedding
  change starRingEnd ℂ (φ x) = φ x
  let E : IntermediateField ℚ Ω := ⨆ i, K i
  have hsub : ∀ i, ∀ y : K i, starRingEnd ℂ (φ ⟨y.1, le_iSup K i y.2⟩) =
      φ ⟨y.1, le_iSup K i y.2⟩ := by
    intro i y
    let ψ : K i →+* ℂ := φ.comp (IntermediateField.inclusion (le_iSup K i)).toRingHom
    have hReal : (InfinitePlace.mk ψ).IsReal := IsTotallyReal.isReal (InfinitePlace.mk ψ)
    have hConj : ComplexEmbedding.conjugate ψ = ψ := (InfinitePlace.isReal_mk_iff).mp hReal
    exact RingHom.congr_fun hConj y
  let fixSub : IntermediateField ℚ Ω :=
    { carrier := {y : Ω | ∃ hy : y ∈ E, starRingEnd ℂ (φ ⟨y, hy⟩) = φ ⟨y, hy⟩}
      zero_mem' := ⟨E.zero_mem, by
        change starRingEnd ℂ (φ 0) = φ 0
        rw [map_zero, map_zero]⟩
      one_mem' := ⟨E.one_mem, by
        change starRingEnd ℂ (φ 1) = φ 1
        rw [map_one, map_one]⟩
      add_mem' := fun {a b} ⟨ha, hfa⟩ ⟨hb, hfb⟩ ↦ ⟨E.add_mem ha hb, by
        have : (⟨a + b, E.add_mem ha hb⟩ : E) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
        rw [this, map_add, map_add, hfa, hfb]⟩
      mul_mem' := fun {a b} ⟨ha, hfa⟩ ⟨hb, hfb⟩ ↦ ⟨E.mul_mem ha hb, by
        have : (⟨a * b, E.mul_mem ha hb⟩ : E) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
        rw [this, map_mul, map_mul, hfa, hfb]⟩
      inv_mem' := fun {a} ⟨ha, hfa⟩ ↦ ⟨E.inv_mem ha, by
        have : (⟨a⁻¹, E.inv_mem ha⟩ : E) = (⟨a, ha⟩ : E)⁻¹ := rfl
        rw [this, map_inv₀, map_inv₀, hfa]⟩
      algebraMap_mem' := fun q ↦ ⟨E.algebraMap_mem q, by
        have : (⟨algebraMap ℚ Ω q, E.algebraMap_mem q⟩ : E) = algebraMap ℚ E q := rfl
        rw [this, show φ (algebraMap ℚ E q) = (q : ℂ) from map_ratCast φ q, map_ratCast]⟩ }
  have hle : E ≤ fixSub := iSup_le fun i y hy ↦ ⟨le_iSup K i hy, hsub i ⟨y, hy⟩⟩
  exact (hle x.2).2

private theorem finrank_iSup_eq_prod_aux {Ω : Type*} [Field Ω] [CharZero Ω]
    (s : ℕ) (K : Fin s → IntermediateField ℚ Ω) [∀ i, FiniteDimensional ℚ (K i)]
    [∀ i, IsGalois ℚ (K i)]
    (hdisj : ∀ i, K i ⊓ (⨆ j ∈ Finset.univ.erase i, K j) = ⊥) :
    Module.finrank ℚ ↥(⨆ i, K i) = ∏ i, Module.finrank ℚ (K i) := by
  induction s with
  | zero =>
    have hbot : (⨆ i : Fin 0, K i) = ⊥ := by
      rw [eq_bot_iff]
      exact iSup_le fun i ↦ i.elim0
    rw [hbot, Fintype.prod_empty, IntermediateField.finrank_bot]
  | succ m ih =>
    let K' : Fin m → IntermediateField ℚ Ω := fun j ↦ K j.castSucc
    have hdisj' : ∀ j : Fin m, K' j ⊓ (⨆ l ∈ Finset.univ.erase j, K' l) = ⊥ := by
      intro j
      rw [eq_bot_iff, ← hdisj j.castSucc]
      refine inf_le_inf_left _ (iSup₂_le fun l hl ↦ ?_)
      have hl' : l.castSucc ∈ Finset.univ.erase j.castSucc :=
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.castSucc_injective m h),
          Finset.mem_univ _⟩
      exact le_iSup₂ (f := fun a _ ↦ K a) l.castSucc hl'
    let M : IntermediateField ℚ Ω := ⨆ j : Fin m, K' j
    have hsup_eq : (⨆ i : Fin (m + 1), K i) = K (Fin.last m) ⊔ M := by
      refine le_antisymm (iSup_le fun i ↦ ?_) (sup_le (le_iSup K (Fin.last m))
        (iSup_le fun j ↦ le_iSup K j.castSucc))
      refine Fin.lastCases le_sup_left (fun j ↦ le_trans (le_iSup K' j) le_sup_right) i
    have hinf_eq : K (Fin.last m) ⊓ M = ⊥ := by
      rw [eq_bot_iff, ← hdisj (Fin.last m)]
      refine inf_le_inf_left _ (iSup_le fun j ↦ ?_)
      exact le_iSup₂ (f := fun a _ ↦ K a) j.castSucc
        (Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, Finset.mem_univ _⟩)
    have hfin_prev : Module.finrank ℚ M = ∏ j : Fin m, Module.finrank ℚ (K' j) :=
      ih K' hdisj'
    have hfd_prev : FiniteDimensional ℚ M :=
      Module.finite_of_finrank_pos (by
        rw [hfin_prev]; exact Finset.prod_pos fun _ _ ↦ Module.finrank_pos)
    have hld : (K (Fin.last m)).LinearDisjoint M :=
      IntermediateField.LinearDisjoint.of_inf_eq_bot hinf_eq
    rw [hsup_eq, hld.finrank_sup, hfin_prev, Fin.prod_univ_castSucc, mul_comm]

private theorem ramifiedPrimes_iSup_sub {Ω : Type*} [Field Ω] [CharZero Ω] {ι : Type*}
    (K : ι → IntermediateField ℚ Ω) [∀ i, NumberField (K i)] [NumberField ↥(⨆ i, K i)] :
    NumberField.ramifiedPrimes ↥(⨆ i, K i) = ⋃ i, NumberField.ramifiedPrimes (K i) := by
  let E : IntermediateField ℚ Ω := ⨆ i, K i
  let Ki : ι → IntermediateField ℚ E :=
    fun i ↦ (IntermediateField.inclusion (le_iSup K i)).fieldRange
  have htop : (⨆ i, Ki i) = (⊤ : IntermediateField ℚ E) := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    let S : IntermediateField ℚ Ω := (⨆ i, Ki i).map E.val
    have hle : E ≤ S := by
      refine iSup_le fun i y hy ↦ ?_
      refine ⟨⟨y, le_iSup K i hy⟩, ?_, rfl⟩
      exact le_iSup Ki i ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨z, hz, hzx⟩ := hle hx
    exact (Subtype.ext hzx : z = ⟨x, hx⟩) ▸ hz
  have h1 := NumberField.ramifiedPrimes_iSup (K := E) Ki
  rw [htop, AlgEquiv.ramifiedPrimes_eq IntermediateField.topEquiv] at h1
  rw [h1]
  ext q
  simp only [Set.mem_iUnion]
  constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩
  · rw [AlgEquiv.ramifiedPrimes_eq (IntermediateField.inclusion (le_iSup K i)).equivFieldRange]
    exact hi
  · rw [← AlgEquiv.ramifiedPrimes_eq (IntermediateField.inclusion (le_iSup K i)).equivFieldRange]
    exact hi

private theorem inf_iSup_eq_bot_of_prime_finrank_of_fresh_ramified {Ω : Type*} [Field Ω]
    [CharZero Ω] {s : ℕ} (K : Fin s → IntermediateField ℚ Ω) [∀ i, NumberField (K i)]
    {p : ℕ} (hp : p.Prime) (hfin : ∀ i, Module.finrank ℚ (K i) = p)
    (hfresh : ∀ i, ∃ q : ℕ, q ∈ NumberField.ramifiedPrimes (K i) ∧
      ∀ j, j ≠ i → q ∉ NumberField.ramifiedPrimes (K j)) :
    ∀ i, K i ⊓ (⨆ j ∈ Finset.univ.erase i, K j) = ⊥ := by
  intro i
  set M : IntermediateField ℚ Ω := ⨆ j : ↥(Finset.univ.erase i), K j.1
  have hM_eq : (⨆ j ∈ Finset.univ.erase i, K j) = M := by
    simp [M, iSup_subtype]
  rw [hM_eq]
  have _ : FiniteDimensional ℚ M := inferInstance
  have _ : NumberField M := {}
  obtain ⟨q, hqi, hq_not⟩ := hfresh i
  have hnot_le : ¬ K i ≤ M := by
    intro hle
    have hqM : q ∈ NumberField.ramifiedPrimes M :=
      ramifiedPrimes_subset_of_algHom (IntermediateField.inclusion hle) hqi
    rw [ramifiedPrimes_iSup_sub (fun j : ↥(Finset.univ.erase i) ↦ K j.1), Set.mem_iUnion] at hqM
    obtain ⟨⟨j, hj⟩, hqj⟩ := hqM
    exact hq_not j (Finset.mem_erase.mp hj).1 hqj
  let _ : Algebra ↥(K i ⊓ M) (K i) := (IntermediateField.inclusion inf_le_left).toAlgebra
  have _ : IsScalarTower ℚ ↥(K i ⊓ M) (K i) := .of_algebraMap_eq' rfl
  have _ : Module.Free ↥(K i ⊓ M) (K i) :=
    Module.Free.of_divisionRing (K := ↥(K i ⊓ M)) (V := K i)
  have hmul : Module.finrank ℚ ↥(K i ⊓ M) ∣ p := by
    rw [← hfin i]
    exact ⟨Module.finrank ↥(K i ⊓ M) (K i), (Module.finrank_mul_finrank ℚ ↥(K i ⊓ M) (K i)).symm⟩
  rcases (Nat.dvd_prime hp).mp hmul with h1 | hp_eq
  · exact IntermediateField.finrank_eq_one_iff.mp h1
  · exfalso
    apply hnot_le
    have heq : K i ⊓ M = K i := IntermediateField.eq_of_le_of_finrank_eq inf_le_left
      (by rw [hp_eq, hfin i])
    exact heq ▸ inf_le_right

private structure PrimeDegSubfield (p : ℕ) where
  field : IntermediateField ℚ (AlgebraicClosure ℚ)
  nf : NumberField field
  ab : IsAbelianGalois ℚ field
  real : IsTotallyReal field
  finrank_eq : Module.finrank ℚ field = p

private noncomputable def PrimeDegSubfield.ramPrimes {p : ℕ} (d : PrimeDegSubfield p) : Set ℕ :=
  let _ := d.nf
  NumberField.ramifiedPrimes d.field

private def PrimeDegSubfield.hasClassOrder {p : ℕ} (d : PrimeDegSubfield p) (r : ℕ) : Prop :=
  let _ := d.nf
  ∃ c : ClassGroup (𝓞 d.field), orderOf c = r

private theorem exists_prime_degree_compositum (s p : ℕ) (hp : p.Prime)
    (r : Fin s → ℕ) (hcop : ∀ i, Nat.Coprime p (r i)) (S : Finset ℕ)
    (hgen : ∀ (i : Fin s) (T : Finset ℕ),
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsAbelianGalois ℚ K),
        Module.finrank ℚ K = p ∧ NumberField.IsTotallyReal K ∧
        (∃ q : ℕ, q.Prime ∧ q ∉ T ∧ q ∈ NumberField.ramifiedPrimes K) ∧
        (∀ l ∈ T, l ∉ NumberField.ramifiedPrimes K) ∧
        (∃ c : ClassGroup (𝓞 K), orderOf c = r i)) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsAbelianGalois ℚ E)
      (_ : IsTotallyReal E),
      Module.finrank ℚ E = p ^ s ∧
      (∀ l ∈ S, l ∉ NumberField.ramifiedPrimes E) ∧
      (∃ H : Subgroup (ClassGroup (𝓞 E)),
        Nonempty (H ≃* ∀ i : Fin s, Multiplicative (ZMod (r i)))) := by
  classical
  let Ω := AlgebraicClosure ℚ
  suffices hbuild : ∀ (m : ℕ) (hm : m ≤ s),
      ∃ D : Fin m → PrimeDegSubfield p,
        (∀ i, ∀ l ∈ S, l ∉ (D i).ramPrimes) ∧
        (∀ i, ∃ q : ℕ, q ∈ (D i).ramPrimes ∧ ∀ j, j ≠ i → q ∉ (D j).ramPrimes) ∧
        (∀ i, (D i).hasClassOrder (r ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩)) by
    obtain ⟨D, hS_unr, hfresh, hord_ex⟩ := hbuild s le_rfl
    let K : Fin s → IntermediateField ℚ Ω := fun i ↦ (D i).field
    have _ : ∀ i, NumberField (K i) := fun i ↦ (D i).nf
    have _ : ∀ i, IsAbelianGalois ℚ (K i) := fun i ↦ (D i).ab
    have _ : ∀ i, IsTotallyReal (K i) := fun i ↦ (D i).real
    have hfin : ∀ i, Module.finrank ℚ (K i) = p := fun i ↦ (D i).finrank_eq
    have hdisj : ∀ i : Fin s, K i ⊓ (⨆ j ∈ Finset.univ.erase i, K j) = ⊥ :=
      inf_iSup_eq_bot_of_prime_finrank_of_fresh_ramified K hp hfin hfresh
    choose c hc using hord_ex
    have hord_pow : ∀ i : Fin s,
        orderOf ((c i) ^ (∏ j ∈ Finset.univ.erase i, Module.finrank ℚ (K j))) = r i := by
      intro i
      have hprod : ∏ j ∈ Finset.univ.erase i, Module.finrank ℚ (K j) = p ^ (s - 1) := by
        rw [Finset.prod_congr rfl fun j _ ↦ hfin j, Finset.prod_const, Finset.card_erase_of_mem
          (Finset.mem_univ i), Finset.card_fin]
      rw [hprod]
      have hcop_ord : (orderOf (c i)).Coprime (p ^ (s - 1)) := by
        rw [hc i]
        exact ((hcop i).pow_left (s - 1)).symm
      rw [hcop_ord.orderOf_pow, hc i]
    have hE_fin_eq : Module.finrank ℚ ↥(⨆ i, K i) = p ^ s := by
      have hprod := finrank_iSup_eq_prod_aux s K hdisj
      rw [hprod, Finset.prod_congr rfl fun i _ ↦ hfin i, Finset.prod_const, Finset.card_fin]
    have hE_fd : FiniteDimensional ℚ ↥(⨆ i, K i) :=
      Module.finite_of_finrank_pos (by rw [hE_fin_eq]; exact pow_pos hp.pos s)
    have hE_nf : NumberField ↥(⨆ i, K i) := {}
    have hE_ab : IsAbelianGalois ℚ ↥(⨆ i, K i) := IntermediateField.isAbelianGalois_iSup K
    have hE_real : IsTotallyReal ↥(⨆ i, K i) := isTotallyReal_iSup K
    obtain ⟨H, ⟨eH⟩⟩ := exists_compositum_subgroup_pi_zmod s K hdisj c r hord_pow
    refine ⟨↥(⨆ i, K i), inferInstance, hE_nf, hE_ab, hE_real, hE_fin_eq, ?_, ⟨H, ⟨eH⟩⟩⟩
    intro l hl hram
    rw [ramifiedPrimes_iSup_sub K, Set.mem_iUnion] at hram
    obtain ⟨i, hi⟩ := hram
    exact hS_unr i l hl hi
  intro m hm
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨Dprev, hS_p, hfresh_p, hord_p⟩ := ih (Nat.le_of_succ_le hm)
    let T : Finset ℕ := S ∪ Finset.univ.biUnion fun i : Fin m ↦
      have _ := (Dprev i).nf
      (NumberField.finite_ramifiedPrimes (K := (Dprev i).field)).toFinset
    obtain ⟨L, _, _, _, hL_fin, hL_real, ⟨qL, hqL_p, hqL_notT, hqL_ram⟩, hL_unr, ⟨cL, hcL⟩⟩ :=
      hgen ⟨m, hm⟩ T
    let emb : L →ₐ[ℚ] Ω := IsAlgClosed.lift
    let KL : IntermediateField ℚ Ω := emb.fieldRange
    let eL : L ≃ₐ[ℚ] KL := emb.equivFieldRange
    have hKL_fd : FiniteDimensional ℚ KL :=
      LinearEquiv.finiteDimensional eL.toLinearEquiv
    have hKL_nf : NumberField KL := NumberField.of_module_finite ℚ KL
    have hKL_ab : IsAbelianGalois ℚ KL := IsAbelianGalois.of_algHom eL.symm.toAlgHom
    have hKL_real : IsTotallyReal KL := IsTotallyReal.ofRingEquiv eL.toRingEquiv
    have hKL_fin : Module.finrank ℚ KL = p := by
      rw [← LinearEquiv.finrank_eq eL.toLinearEquiv, hL_fin]
    let DL : PrimeDegSubfield p := ⟨KL, hKL_nf, hKL_ab, hKL_real, hKL_fin⟩
    have hDL_ram : DL.ramPrimes = NumberField.ramifiedPrimes L :=
      (AlgEquiv.ramifiedPrimes_eq eL).symm
    let Dnew : Fin (m + 1) → PrimeDegSubfield p := Fin.snoc Dprev DL
    refine ⟨Dnew, ?_, ?_, ?_⟩
    · intro i l hl
      refine Fin.lastCases ?_ ?_ i
      · simp only [Dnew, Fin.snoc_last, hDL_ram]
        exact hL_unr l (Finset.mem_union_left _ hl)
      · intro j
        simp only [Dnew, Fin.snoc_castSucc]
        exact hS_p j l hl
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · refine ⟨qL, ?_, fun j hj ↦ ?_⟩
        · simp only [Dnew, Fin.snoc_last, hDL_ram]
          exact hqL_ram
        · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
          simp only [Dnew, Fin.snoc_castSucc]
          intro hmem
          apply hqL_notT
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨j', Finset.mem_univ j', by
              have _ := (Dprev j').nf
              exact (Set.Finite.mem_toFinset _).mpr hmem⟩)
      · intro j
        obtain ⟨q, hqj, hq_other⟩ := hfresh_p j
        refine ⟨q, ?_, fun l hl ↦ ?_⟩
        · simp only [Dnew, Fin.snoc_castSucc]
          exact hqj
        · refine Fin.lastCases ?_ ?_ l hl
          · intro _
            simp only [Dnew, Fin.snoc_last, hDL_ram]
            exact hL_unr q (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨j, Finset.mem_univ j, by
                have _ := (Dprev j).nf
                exact (Set.Finite.mem_toFinset _).mpr hqj⟩))
          · intro l' hl'
            simp only [Dnew, Fin.snoc_castSucc]
            exact hq_other l' (fun h ↦ hl' (congrArg Fin.castSucc h))
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Dnew, Fin.snoc_last]
        let eO : 𝓞 L ≃+* 𝓞 KL := NumberField.RingOfIntegers.mapRingEquiv eL.toRingEquiv
        let eCl : ClassGroup (𝓞 L) ≃* ClassGroup (𝓞 KL) := ClassGroup.mulEquiv eO
        exact ⟨eCl cL, by rw [MulEquiv.orderOf_eq, hcL]; rfl⟩
      · intro j
        simp only [Dnew, Fin.snoc_castSucc]
        exact hord_p j

private theorem relNorm_comp_realCyclotomic (n : ℕ) [NeZero n] (F : Type) [Field F] [NumberField F]
    (f : F →ₐ[ℚ] realCyclotomicField n) :
    let _ : Algebra F (realCyclotomicField n) := f.toRingHom.toAlgebra
    let _ : Algebra F (CyclotomicField n ℚ) :=
      ((realCyclotomicField n).val.comp f).toRingHom.toAlgebra
    have _ : IsScalarTower ℚ F (realCyclotomicField n) :=
      .of_algebraMap_eq' f.comp_algebraMap.symm
    have _ : IsScalarTower ℚ F (CyclotomicField n ℚ) :=
      .of_algebraMap_eq' ((realCyclotomicField n).val.comp f).comp_algebraMap.symm
    have _ : IsScalarTower F (realCyclotomicField n) (CyclotomicField n ℚ) :=
      .of_algebraMap_eq' rfl
    ∀ x : ClassGroup (𝓞 (CyclotomicField n ℚ)),
      (ClassGroup.relNorm (𝓞 F) : ClassGroup (𝓞 (realCyclotomicField n)) →* ClassGroup (𝓞 F))
        ((ClassGroup.relNorm (𝓞 (realCyclotomicField n)) :
          ClassGroup (𝓞 (CyclotomicField n ℚ)) →* ClassGroup (𝓞 (realCyclotomicField n))) x) =
      (ClassGroup.relNorm (𝓞 F) :
        ClassGroup (𝓞 (CyclotomicField n ℚ)) →* ClassGroup (𝓞 F)) x := by
  intro _ _ _ _ _ x
  have _ : Module.Finite (𝓞 F) (𝓞 (realCyclotomicField n)) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 F) (𝓞 (realCyclotomicField n))
  have _ : Module.Finite (𝓞 (realCyclotomicField n)) (𝓞 (CyclotomicField n ℚ)) :=
    Module.Finite.of_restrictScalars_finite ℤ
      (𝓞 (realCyclotomicField n)) (𝓞 (CyclotomicField n ℚ))
  have _ : Module.Finite (𝓞 F) (𝓞 (CyclotomicField n ℚ)) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 F) (𝓞 (CyclotomicField n ℚ))
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective x
  rw [ClassGroup.relNorm_mk0, ClassGroup.relNorm_mk0, ClassGroup.relNorm_mk0]
  congr 1
  apply Subtype.ext
  simp only [Ideal.coe_relNorm0]
  exact Ideal.relNorm_relNorm (R := 𝓞 F) (S := 𝓞 (CyclotomicField n ℚ))
    (𝓞 (realCyclotomicField n)) (I : Ideal (𝓞 (CyclotomicField n ℚ)))

private theorem thm4_relNorm_realCyclotomic (n : ℕ) [NeZero n] (F : Type) [Field F] [NumberField F]
    (f : F →ₐ[ℚ] realCyclotomicField n) :
    let _ : Algebra F (realCyclotomicField n) := f.toRingHom.toAlgebra
    have _ : IsScalarTower ℚ F (realCyclotomicField n) :=
      .of_algebraMap_eq' f.comp_algebraMap.symm
    ∀ c : ClassGroup (𝓞 F),
      c ^ Module.finrank ℚ F ∈
        (ClassGroup.relNorm (𝓞 F) :
          ClassGroup (𝓞 (realCyclotomicField n)) →* ClassGroup (𝓞 F)).range := by
  intro _ _ c
  let _ : Algebra F (CyclotomicField n ℚ) :=
    ((realCyclotomicField n).val.comp f).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ F (CyclotomicField n ℚ) :=
    .of_algebraMap_eq' ((realCyclotomicField n).val.comp f).comp_algebraMap.symm
  have _ : IsScalarTower F (realCyclotomicField n) (CyclotomicField n ℚ) :=
    .of_algebraMap_eq' rfl
  have _ : IsCyclotomicExtension {1} ℚ (CyclotomicField 1 ℚ) :=
    CyclotomicField.isCyclotomicExtension 1 ℚ
  have hfin1 : Module.finrank ℚ (CyclotomicField 1 ℚ) = 1 := by
    rw [IsCyclotomicExtension.finrank (CyclotomicField 1 ℚ)
      (Polynomial.cyclotomic.irreducible_rat Nat.one_pos), Nat.totient_one]
  let e1 : ℚ ≃ₐ[ℚ] CyclotomicField 1 ℚ :=
    AlgEquiv.ofBijective (Algebra.ofId ℚ (CyclotomicField 1 ℚ))
      ⟨(Algebra.ofId ℚ (CyclotomicField 1 ℚ)).injective,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := (Algebra.ofId ℚ (CyclotomicField 1 ℚ)).toLinearMap)
          (by rw [Module.finrank_self, hfin1])).mp
          (Algebra.ofId ℚ (CyclotomicField 1 ℚ)).injective⟩
  let _ : Algebra (CyclotomicField 1 ℚ) F :=
    ((Algebra.ofId ℚ F).comp e1.symm.toAlgHom).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ (CyclotomicField 1 ℚ) F :=
    .of_algebraMap_eq fun q ↦ by
      change algebraMap ℚ F q = algebraMap ℚ F (e1.symm (algebraMap ℚ (CyclotomicField 1 ℚ) q))
      rw [show algebraMap ℚ (CyclotomicField 1 ℚ) q = e1 q from rfl, e1.symm_apply_apply]
  have hfin_eq : Module.finrank (CyclotomicField 1 ℚ) F = Module.finrank ℚ F := by
    have hmul := Module.finrank_mul_finrank ℚ (CyclotomicField 1 ℚ) F
    rw [hfin1, one_mul] at hmul
    exact hmul
  have hmem := thm4_pow_finrank_mem_range_relNorm 1 n F c
  rw [hfin_eq] at hmem
  obtain ⟨x, hx⟩ := hmem
  refine ⟨ClassGroup.relNorm (𝓞 (realCyclotomicField n)) x, ?_⟩
  rw [relNorm_comp_realCyclotomic n F f x]
  exact hx

private theorem exists_subgroup_realCyclotomic_of_coprime_finrank (n : ℕ) [NeZero n]
    (F : Type) [Field F] [NumberField F] (f : F →ₐ[ℚ] realCyclotomicField n)
    (H : Subgroup (ClassGroup (𝓞 F)))
    (hcop : Nat.Coprime (Module.finrank ℚ F) (Nat.card H)) :
    ∃ K : Subgroup (ClassGroup (𝓞 (realCyclotomicField n))), Nonempty (K ≃* H) := by
  let _ : Algebra F (realCyclotomicField n) := f.toRingHom.toAlgebra
  have _ : IsScalarTower ℚ F (realCyclotomicField n) :=
    .of_algebraMap_eq' f.comp_algebraMap.symm
  have _ : Fintype H := Fintype.ofFinite H
  refine exists_subgroup_mulEquiv_of_surj_on_subgroup
    (ClassGroup.relNorm (𝓞 F) : ClassGroup (𝓞 (realCyclotomicField n)) →* ClassGroup (𝓞 F))
    H ?_
  intro c hc
  set d := Module.finrank ℚ F
  have hpow : c ^ d ∈ (ClassGroup.relNorm (𝓞 F) :
      ClassGroup (𝓞 (realCyclotomicField n)) →* ClassGroup (𝓞 F)).range :=
    thm4_relNorm_realCyclotomic n F f c
  obtain ⟨x, hx⟩ := hpow
  have hord_dvd : orderOf c ∣ Nat.card H := by
    have hpow1 : (⟨c, hc⟩ : H) ^ Nat.card H = 1 := by
      rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    rw [orderOf_dvd_iff_pow_eq_one]
    exact congrArg Subtype.val hpow1
  have hcop_c : Nat.Coprime d (orderOf c) := hcop.coprime_dvd_right hord_dvd
  have hbez : (1 : ℤ) = (d : ℤ) * d.gcdA (orderOf c) + (orderOf c : ℤ) * d.gcdB (orderOf c) := by
    have h := Nat.gcd_eq_gcd_ab d (orderOf c)
    rwa [hcop_c.gcd_eq_one, Nat.cast_one] at h
  refine ⟨x ^ d.gcdA (orderOf c), ?_⟩
  rw [map_zpow, hx]
  have h1 := congrArg (c ^ ·) hbez
  rw [zpow_one, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, pow_orderOf_eq_one,
    one_zpow, mul_one] at h1
  exact h1.symm

private theorem odd_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, Odd (f i)) : Odd (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem prime_dvd_lcm_iff {p a b : ℕ} (hp : p.Prime) :
    p ∣ Nat.lcm a b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro h
    exact hp.dvd_mul.mp (h.trans (Nat.lcm_dvd_mul a b))
  · rintro (h | h)
    · exact h.trans (Nat.dvd_lcm_left a b)
    · exact h.trans (Nat.dvd_lcm_right a b)

private theorem thm1_section3_step (G : Type*) [CommGroup G] [Finite G] (S : Finset ℕ) :
    ∃ (n : ℕ) (_ : NeZero n),
      (∃ H : Subgroup (ClassGroup (𝓞 (realCyclotomicField n))), Nonempty (H ≃* G)) ∧
      (∀ p ∈ S, p.Prime → ¬ p ∣ n) ∧
      (∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∉ S ∧ q ∣ n) := by
  obtain ⟨s₂, sOdd, k, r, hk, hr, ⟨eG⟩⟩ := exists_mulEquiv_prod_two_odd G
  let S' : Finset ℕ := S ∪ {2, 3}
  have hgen_quad : ∀ (i : Fin sOdd) (T : Finset ℕ),
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsAbelianGalois ℚ K),
        Module.finrank ℚ K = 2 ∧ NumberField.IsTotallyReal K ∧
        (∃ q : ℕ, q.Prime ∧ q ∉ T ∧ q ∈ NumberField.ramifiedPrimes K) ∧
        (∀ l ∈ T, l ∉ NumberField.ramifiedPrimes K) ∧
        (∃ c : ClassGroup (𝓞 K), orderOf c = r i) := by
    intro i T
    obtain ⟨d, hnsq, _, _, _, hq, hT, hc⟩ :=
      exists_infinitely_many_realQuadratic_classGroup_element_order (r i) (hr i) T
    have _ : Fact (¬ IsSquare (d : ℚ)) := hnsq
    have _ : Fact (∀ x : ℚ, x ^ 2 ≠ (d : ℚ) + 0 * x) := ⟨fun x hx ↦
      hnsq.out ⟨x, by linarith [show x * x = x ^ 2 from (sq x).symm]⟩⟩
    exact ⟨QuadraticAlgebra ℚ (d : ℚ) 0, inferInstance, inferInstance,
      isAbelianGalois_quadraticAlgebra_rat d, QuadraticAlgebra.finrank_eq_two (d : ℚ) 0,
      isTotallyReal_quadraticAlgebra_rat d, hq, hT, hc⟩
  obtain ⟨F', _, _, _, _, hF'_fin, hF'_unr, ⟨H', ⟨eH'⟩⟩⟩ :=
    exists_prime_degree_compositum sOdd 2 Nat.prime_two r
      (fun j ↦ Nat.coprime_two_left.mpr (hr j)) S' hgen_quad
  have hgen_cubic : ∀ (i : Fin s₂) (T : Finset ℕ),
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsAbelianGalois ℚ K),
        Module.finrank ℚ K = 3 ∧ NumberField.IsTotallyReal K ∧
        (∃ q : ℕ, q.Prime ∧ q ∉ T ∧ q ∈ NumberField.ramifiedPrimes K) ∧
        (∀ l ∈ T, l ∉ NumberField.ramifiedPrimes K) ∧
        (∃ c : ClassGroup (𝓞 K), orderOf c = 2 ^ k i) :=
    fun i T ↦ exists_infinitely_many_cyclicCubic_classGroup_element_order_pow_two (k i) (hk i) T
  obtain ⟨F, _, _, _, _, hF_fin, hF_unr, ⟨H, ⟨eH⟩⟩⟩ :=
    exists_prime_degree_compositum s₂ 3 Nat.prime_three (fun i ↦ 2 ^ k i)
      (fun i ↦ (by decide : Nat.Coprime 3 2).pow_right (k i)) S' hgen_cubic
  obtain ⟨n₁, _, ⟨f₁⟩, hn₁_ram⟩ := exists_conductor_algHom_realCyclotomicField F'
  obtain ⟨n₂, _, ⟨f₂⟩, hn₂_ram⟩ := exists_conductor_algHom_realCyclotomicField F
  obtain ⟨q₀, hq₀_gt, hq₀_prime, _⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max 4 (S'.sup id)) (q := 1) one_ne_zero
      (Nat.coprime_one_right 1)
  have hq₀_ge5 : 5 ≤ q₀ := by omega
  have hq₀_notS' : q₀ ∉ S' := fun hmem ↦ by
    have hle : q₀ ≤ S'.sup id := Finset.le_sup (f := id) hmem
    omega
  have hq₀_notS : q₀ ∉ S := fun hmem ↦ hq₀_notS' (Finset.mem_union_left _ hmem)
  let n : ℕ := Nat.lcm (Nat.lcm n₁ n₂) q₀
  have hn_pos : 0 < n := Nat.lcm_pos (Nat.lcm_pos (NeZero.pos n₁) (NeZero.pos n₂)) hq₀_prime.pos
  have _ : NeZero n := ⟨hn_pos.ne'⟩
  have hn₁_dvd : n₁ ∣ n := (Nat.dvd_lcm_left n₁ n₂).trans (Nat.dvd_lcm_left _ q₀)
  have hn₂_dvd : n₂ ∣ n := (Nat.dvd_lcm_right n₁ n₂).trans (Nat.dvd_lcm_left _ q₀)
  have hq₀_dvd : q₀ ∣ n := Nat.dvd_lcm_right _ q₀
  obtain ⟨ι₁⟩ := nonempty_algHom_realCyclotomicField_of_dvd hn₁_dvd
  obtain ⟨ι₂⟩ := nonempty_algHom_realCyclotomicField_of_dvd hn₂_dvd
  have hcardH' : Odd (Nat.card H') := by
    rw [Nat.card_congr eH'.toEquiv, Nat.card_pi]
    refine odd_finset_prod Finset.univ _ fun j _ ↦ ?_
    have _ : NeZero (r j) := ⟨(hr j).pos.ne'⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    exact hr j
  have hcopH' : Nat.Coprime (Module.finrank ℚ F') (Nat.card H') := by
    rw [hF'_fin]
    exact (Nat.coprime_two_left.mpr hcardH').pow_left sOdd
  obtain ⟨K', ⟨eK'⟩⟩ :=
    exists_subgroup_realCyclotomic_of_coprime_finrank n F' (ι₁.comp f₁) H' hcopH'
  have hcardH : Nat.card H = 2 ^ ∑ i : Fin s₂, k i := by
    rw [Nat.card_congr eH.toEquiv, Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have _ : NeZero (2 ^ k i) := ⟨by positivity⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hcopH : Nat.Coprime (Module.finrank ℚ F) (Nat.card H) := by
    rw [hF_fin, hcardH]
    exact ((by decide : Nat.Coprime 3 2).pow_left s₂).pow_right _
  obtain ⟨K, ⟨eK⟩⟩ := exists_subgroup_realCyclotomic_of_coprime_finrank n F (ι₂.comp f₂) H hcopH
  have hcop_KK' : Nat.Coprime (Nat.card K) (Nat.card K') := by
    rw [Nat.card_congr eK.toEquiv, Nat.card_congr eK'.toEquiv, hcardH]
    exact (Nat.coprime_two_left.mpr hcardH').pow_left _
  obtain ⟨Ktot, ⟨eTot⟩⟩ := exists_subgroup_prod_of_coprime_cards K K' hcop_KK'
  refine ⟨n, inferInstance,
    ⟨Ktot, ⟨eTot.trans ((eK.trans eH).prodCongr (eK'.trans eH') |>.trans eG.symm)⟩⟩,
    ?_, ⟨q₀, hq₀_prime, hq₀_ge5, hq₀_notS, hq₀_dvd⟩⟩
  intro p hpS hp_prime hp_dvd
  have hpS' : p ∈ S' := Finset.mem_union_left _ hpS
  rcases (prime_dvd_lcm_iff hp_prime).mp hp_dvd with hp12 | hpq₀
  · rcases (prime_dvd_lcm_iff hp_prime).mp hp12 with hp1 | hp2
    · exact hF'_unr p hpS' ((hn₁_ram p hp_prime).mp hp1)
    · exact hF_unr p hpS' ((hn₂_ram p hp_prime).mp hp2)
  · rcases (Nat.dvd_prime hq₀_prime).mp hpq₀ with h1 | rfl
    · exact hp_prime.ne_one h1
    · exact hq₀_notS hpS

/-- **Section 1, Theorem 1 & Section 3 (First Proof)**: for every finite abelian
group $G$, there exists an infinite sequence of real cyclotomic fields $\mathbb{Q}(\zeta_{n_k})^+$
with no containment relations among them such that $G$ occurs as a subgroup of
$\mathrm{Cl}(\mathcal{O}_{\mathbb{Q}(\zeta_{n_k})^+})$ for every $k \in \mathbb{N}$. -/
theorem thm1_first_proof (G : Type*) [CommGroup G] [Finite G] :
    ∃ (n : ℕ → ℕ) (hn : ∀ k, 0 < n k),
      (∀ k,
        have _ : NeZero (n k) := ⟨(hn k).ne'⟩
        ∃ H : Subgroup (ClassGroup (𝓞 (realCyclotomicField (n k)))), Nonempty (H ≃* G)) ∧
      (∀ i j, i ≠ j →
        have _ : NeZero (n i) := ⟨(hn i).ne'⟩
        have _ : NeZero (n j) := ⟨(hn j).ne'⟩
        IsEmpty (realCyclotomicField (n i) →ₐ[ℚ] realCyclotomicField (n j))) :=
  exists_pairwise_noncontaining_sequence
    (fun n _ ↦ ∃ H : Subgroup (ClassGroup (𝓞 (realCyclotomicField n))), Nonempty (H ≃* G))
    (thm1_section3_step G)

end FirstProof

/-! ### Part 4: Section 6 — Second Proof of Theorem 1 (Cohomological Approach) -/

section SecondProof

private theorem exists_strictMono_primes_modEq (t M B : ℕ) (hM : 2 ≤ M) :
    ∃ p : Fin t → ℕ, StrictMono p ∧ (∀ i, (p i).Prime) ∧ (∀ i, B < p i) ∧
      (∀ i, p i ≡ 1 [MOD (2 * M)]) := by
  induction t with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ t ih =>
    obtain ⟨p, hmono, hprime, hgt, hmod⟩ := ih
    let bound : ℕ := max B (Finset.univ.sup p)
    obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq bound (q := 2 * M) (by omega)
        (Nat.coprime_one_left (2 * M))
    refine ⟨Fin.snoc p q, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      refine Fin.lastCases ?_ ?_ j hij
      · refine Fin.lastCases (fun h ↦ absurd h (lt_irrefl _)) (fun i' _ ↦ ?_) i
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hle : p i' ≤ Finset.univ.sup p := Finset.le_sup (Finset.mem_univ i')
        exact lt_of_le_of_lt (le_trans hle (le_max_right B _)) hq_gt
      · intro j'
        refine Fin.lastCases (fun h ↦ absurd h (not_lt.mpr (Fin.le_last _))) (fun i' hij' ↦ ?_) i
        simp only [Fin.snoc_castSucc]
        exact hmono (Fin.castSucc_lt_castSucc_iff.mp hij')
    · intro i
      exact Fin.lastCases (by simpa using hq_prime) (fun j ↦ by simpa using hprime j) i
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ by simpa using hgt j) i
      simp only [Fin.snoc_last]
      exact lt_of_le_of_lt (le_max_left B _) hq_gt
    · intro i
      exact Fin.lastCases (by simpa using hq_mod) (fun j ↦ by simpa using hmod j) i

private theorem thm1_section6_step (G : Type*) [CommGroup G] [Finite G] (S : Finset ℕ) :
    ∃ (n : ℕ) (_ : NeZero n),
      (∃ H : Subgroup (ClassGroup (𝓞 (realCyclotomicField n))), Nonempty (H ≃* G)) ∧
      (∀ p ∈ S, p.Prime → ¬ p ∣ n) ∧
      (∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∉ S ∧ q ∣ n) := by
  obtain ⟨r, M, hM, φ, hφ_surj⟩ := exists_surj_pi_zmod G
  let t : ℕ := r + 4
  have ht : 4 ≤ t := by omega
  let T : ℕ := (t ^ 2 - 3 * t - 2) / 2
  have hrT : r ≤ T := by
    have h2 : 2 * r + 3 * (r + 4) + 2 ≤ (r + 4) ^ 2 := by nlinarith
    dsimp only [T, t]
    omega
  let B : ℕ := max 4 (S.sup id)
  obtain ⟨p, hmono, hprime, hgt, hmod⟩ := exists_strictMono_primes_modEq t M B hM
  let f : ℕ := ∏ i : Fin t, p i
  have hf_pos : 0 < f := Finset.prod_pos fun i _ ↦ (hprime i).pos
  have _ : NeZero f := ⟨hf_pos.ne'⟩
  obtain ⟨H₀, ⟨eH₀⟩⟩ := cor9_classGroup_realCyclotomicField_subgroup ht hM p hmono.injective
    hprime hmod
  let proj : (Fin T → Multiplicative (ZMod M)) →* (Fin r → Multiplicative (ZMod M)) :=
    { toFun := fun g i ↦ g ⟨i.1, lt_of_lt_of_le i.2 hrT⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hproj_surj : Function.Surjective proj := by
    intro y
    refine ⟨fun j ↦ if h : j.1 < r then y ⟨j.1, h⟩ else 1, funext fun i ↦ ?_⟩
    simp [proj, i.2]
  let ψ : H₀ →* G := φ.comp (proj.comp eH₀.toMonoidHom)
  have hψ_surj : Function.Surjective ψ :=
    hφ_surj.comp (hproj_surj.comp eH₀.surjective)
  obtain ⟨K₀, ⟨eK₀⟩⟩ := exists_subgroup_equiv_of_surjective H₀ ψ hψ_surj
  refine ⟨f, inferInstance, ⟨K₀, ⟨eK₀⟩⟩, ?_, ?_⟩
  · intro l hl hl_prime hl_dvd
    have hl_le : l ≤ B := le_trans (Finset.le_sup (f := id) hl) (le_max_right 4 _)
    have hfac : ∃ i : Fin t, l ∣ p i := by
      have : ∀ s : Finset (Fin t), l ∣ ∏ i ∈ s, p i → ∃ i ∈ s, l ∣ p i := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro h
          rw [Finset.prod_empty] at h
          exact absurd (Nat.dvd_one.mp h) hl_prime.ne_one
        | insert a s ha ih =>
          intro h
          rw [Finset.prod_insert ha] at h
          rcases hl_prime.dvd_mul.mp h with h1 | h2
          · exact ⟨a, Finset.mem_insert_self a s, h1⟩
          · obtain ⟨i, hi, hidvd⟩ := ih h2
            exact ⟨i, Finset.mem_insert_of_mem hi, hidvd⟩
      obtain ⟨i, _, hi⟩ := this Finset.univ hl_dvd
      exact ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hfac
    rcases (Nat.dvd_prime (hprime i)).mp hi with h1 | heq
    · exact hl_prime.ne_one h1
    · have := hgt i
      omega
  · let i₀ : Fin t := ⟨0, by omega⟩
    refine ⟨p i₀, hprime i₀, ?_, ?_, Finset.dvd_prod_of_mem p (Finset.mem_univ i₀)⟩
    · have := lt_of_le_of_lt (le_max_left 4 _) (hgt i₀)
      omega
    · intro hmem
      have hle : p i₀ ≤ B := le_trans (Finset.le_sup (f := id) hmem) (le_max_right 4 _)
      have := hgt i₀
      omega

/-- **Section 1 (`lines 75–77`) & Section 6**: for every finite abelian group $G$ and every finite
set $S$ of primes, there exists a positive integer $n$ such that
$\mathrm{Cl}(\mathcal{O}_{\mathbb{Q}(\zeta_n)^+})$ contains a subgroup isomorphic to $G$ and
$\mathbb{Q}(\zeta_n)^+ / \mathbb{Q}$ is unramified at every prime in $S$. -/
theorem thm1_second_proof_unramified_at (G : Type*) [CommGroup G] [Finite G] (S : Finset ℕ) :
    ∃ (n : ℕ) (_ : NeZero n),
      (∃ H : Subgroup (ClassGroup (𝓞 (realCyclotomicField n))), Nonempty (H ≃* G)) ∧
      (∀ p ∈ S, p.Prime → p ∉ NumberField.ramifiedPrimes (realCyclotomicField n)) := by
  obtain ⟨n, hn, hH, hS, _⟩ := thm1_section6_step G S
  exact ⟨n, hn, hH, fun p hpS hp_prime ↦
    not_mem_ramifiedPrimes_realCyclotomicField_of_not_dvd hp_prime (hS p hpS hp_prime)⟩

/-- **Section 1, Theorem 1 & Section 6 (Second Proof)**: second independent proof
of Theorem 1 via the cohomological approach (Proposition 7 and Corollary 9) and Dirichlet's theorem
on primes in arithmetic progressions, yielding an infinite sequence of pairwise non-containing real
cyclotomic fields whose class groups contain $G$. -/
theorem thm1_second_proof (G : Type*) [CommGroup G] [Finite G] :
    ∃ (n : ℕ → ℕ) (hn : ∀ k, 0 < n k),
      (∀ k,
        have _ : NeZero (n k) := ⟨(hn k).ne'⟩
        ∃ H : Subgroup (ClassGroup (𝓞 (realCyclotomicField (n k)))), Nonempty (H ≃* G)) ∧
      (∀ i j, i ≠ j →
        have _ : NeZero (n i) := ⟨(hn i).ne'⟩
        have _ : NeZero (n j) := ⟨(hn j).ne'⟩
        IsEmpty (realCyclotomicField (n i) →ₐ[ℚ] realCyclotomicField (n j))) :=
  exists_pairwise_noncontaining_sequence
    (fun n _ ↦ ∃ H : Subgroup (ClassGroup (𝓞 (realCyclotomicField n))), Nonempty (H ≃* G))
    (thm1_section6_step G)

/-- **Section 1, Theorem 1**: every finite abelian group $G$ occurs as a subgroup
of the class group of infinitely many pairwise non-isomorphic (in fact, pairwise non-containing)
real cyclotomic fields $\mathbb{Q}(\zeta_n)^+$. -/
theorem thm1 (G : Type*) [CommGroup G] [Finite G] :
    ∃ (n : ℕ → ℕ) (hn : ∀ k, 0 < n k),
      (∀ k,
        have _ : NeZero (n k) := ⟨(hn k).ne'⟩
        ∃ H : Subgroup (ClassGroup (𝓞 (realCyclotomicField (n k)))), Nonempty (H ≃* G)) ∧
      (∀ i j, i ≠ j →
        have _ : NeZero (n i) := ⟨(hn i).ne'⟩
        have _ : NeZero (n j) := ⟨(hn j).ne'⟩
        IsEmpty (realCyclotomicField (n i) →ₐ[ℚ] realCyclotomicField (n j))) :=
  thm1_first_proof G

end SecondProof

end Papers.arxiv_2011_07409
