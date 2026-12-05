module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suryajith Chillara, "On Computing
   Multilinear Polynomials Using Multi-r-ic Depth Four Circuits", lipics-stacs-2020-47, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.47. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_47.Combinatorics
public import Papers.lipics_stacs_2020_47.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fintype.Basic

import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Derivation.Basic

/-!
# Upper Bound on `Γ_{k, ℓ}` for Multi-r-ic Depth Four Circuits of Low Bottom Support

This module formalizes Section 3.1 of Suryajith Chillara, *On Computing Multilinear Polynomials
Using Multi-r-ic Depth Four Circuits* (LIPIcs STACS 2020, `doi:10.4230/LIPIcs.STACS.2020.47`):

* Greedy pair-merging preprocessing for syntactically multi-`r`-ic products, reducing the number
  of `Z`-dependent factors to at most `⌊2 m r / μ⌋` without increasing `Z`-monomial support above
  `μ`.
* **Lemma 8** (`lemma8_gammaMeasure_prod_le`, together with the unconditional `min t k` form
  `gammaMeasure_prod_le_sum_choose` and the counterexample `lemma8_counterexample_t_lt_k` when
  `t < k`).
* **Lemma 9** (`lemma9_gammaMeasure_circuit_le` and the tighter prefix-binomial-sum variant
  `gammaMeasure_circuit_le_sum_choose`).
-/

public section

namespace Papers.lipics_stacs_2020_47

open MvPolynomial

/-! ### Splitting Monomials into `Y`-Parts and `Z`-Parts -/

section YZSplit

variable {F Y Z : Type*} [CommSemiring F]

/-- The `Y`-exponent part of a monomial over `Y ⊕ Z`. -/
@[expose] noncomputable def yPart (m : Y ⊕ Z →₀ ℕ) : Y →₀ ℕ :=
  m.comapDomain Sum.inl Sum.inl_injective.injOn

/-- The `Z`-exponent part of a monomial over `Y ⊕ Z`. -/
@[expose] noncomputable def zPart (m : Y ⊕ Z →₀ ℕ) : Z →₀ ℕ :=
  m.comapDomain Sum.inr Sum.inr_injective.injOn

/-- Number of distinct `Z`-variables appearing in a monomial `m : Y ⊕ Z →₀ ℕ`. -/
@[expose] noncomputable def zMonomSupportCard (m : Y ⊕ Z →₀ ℕ) : ℕ :=
  (zPart m).support.card

/-- Maximum `Z`-variable support size over all monomials of `f : MvPolynomial (Y ⊕ Z) F`. -/
@[expose] noncomputable def zPolyMonomialSupport (f : MvPolynomial (Y ⊕ Z) F) : ℕ :=
  f.support.sup zMonomSupportCard

theorem yPart_apply (m : Y ⊕ Z →₀ ℕ) (y : Y) : yPart m y = m (Sum.inl y) :=
  Finsupp.comapDomain_apply _ _ _ y

theorem zPart_apply (m : Y ⊕ Z →₀ ℕ) (z : Z) : zPart m z = m (Sum.inr z) :=
  Finsupp.comapDomain_apply _ _ _ z

theorem yPart_add (m₁ m₂ : Y ⊕ Z →₀ ℕ) : yPart (m₁ + m₂) = yPart m₁ + yPart m₂ :=
  Finsupp.comapDomain_add_of_injective Sum.inl_injective m₁ m₂

theorem zPart_add (m₁ m₂ : Y ⊕ Z →₀ ℕ) : zPart (m₁ + m₂) = zPart m₁ + zPart m₂ :=
  Finsupp.comapDomain_add_of_injective Sum.inr_injective m₁ m₂

theorem mapDomain_yPart_add_zPart (m : Y ⊕ Z →₀ ℕ) :
    (yPart m).mapDomain Sum.inl + (zPart m).mapDomain Sum.inr = m := by
  ext x
  cases x with
  | inl y =>
    simp only [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      yPart_apply]
    rw [Finsupp.mapDomain_of_notMem_range]
    · simp
    · rintro ⟨z, hz⟩; cases hz
  | inr z =>
    simp only [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
      zPart_apply]
    rw [Finsupp.mapDomain_of_notMem_range]
    · simp
    · rintro ⟨y, hy⟩; cases hy

theorem monomial_eq_rename_mul_rename (m : Y ⊕ Z →₀ ℕ) (c : F) :
    monomial m c =
      rename (Sum.inr : Z → Y ⊕ Z) (monomial (zPart m) (1 : F)) *
        rename (Sum.inl : Y → Y ⊕ Z) (monomial (yPart m) c) := by
  rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, add_comm, mapDomain_yPart_add_zPart]

theorem zMonomSupportCard_le_monomialSupportCard (m : Y ⊕ Z →₀ ℕ) :
    zMonomSupportCard m ≤ monomialSupportCard m := by
  classical
  rw [monomialSupportCard_eq_card_support]
  simp only [zMonomSupportCard]
  have hsub : (zPart m).support.image (Sum.inr : Z → Y ⊕ Z) ⊆ m.support := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    rw [Finsupp.mem_support_iff] at hz ⊢
    simpa [zPart_apply] using hz
  calc
    (zPart m).support.card = ((zPart m).support.image (Sum.inr : Z → Y ⊕ Z)).card :=
      (Finset.card_image_of_injective _ Sum.inr_injective).symm
    _ ≤ m.support.card := Finset.card_le_card hsub

theorem zPolyMonomialSupport_le_iff {f : MvPolynomial (Y ⊕ Z) F} {μ : ℕ} :
    zPolyMonomialSupport f ≤ μ ↔ ∀ m ∈ f.support, zMonomSupportCard m ≤ μ :=
  Finset.sup_le_iff

theorem zPolyMonomialSupport_le_polyMonomialSupport (f : MvPolynomial (Y ⊕ Z) F) :
    zPolyMonomialSupport f ≤ polyMonomialSupport f := by
  rw [zPolyMonomialSupport_le_iff]
  intro m hm
  exact le_trans (zMonomSupportCard_le_monomialSupportCard m)
    (Finset.le_sup (f := monomialSupportCard) hm)

theorem zPolyMonomialSupport_mul_le (f g : MvPolynomial (Y ⊕ Z) F) :
    zPolyMonomialSupport (f * g) ≤ zPolyMonomialSupport f + zPolyMonomialSupport g := by
  classical
  rw [zPolyMonomialSupport_le_iff]
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul f g hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  have hcard : zMonomSupportCard (m₁ + m₂) ≤ zMonomSupportCard m₁ + zMonomSupportCard m₂ := by
    simp only [zMonomSupportCard, zPart_add]
    exact le_trans (Finset.card_le_card Finsupp.support_add) (Finset.card_union_le _ _)
  exact le_trans hcard
    (Nat.add_le_add (Finset.le_sup (f := zMonomSupportCard) hm₁)
      (Finset.le_sup (f := zMonomSupportCard) hm₂))

theorem zPolyMonomialSupport_pderiv_inl_le (y : Y) (f : MvPolynomial (Y ⊕ Z) F) :
    zPolyMonomialSupport (pderiv (Sum.inl y) f) ≤ zPolyMonomialSupport f := by
  classical
  rw [zPolyMonomialSupport_le_iff]
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hmem : m + Finsupp.single (Sum.inl y) 1 ∈ f.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    apply hm
    rw [h0, zero_mul]
  have hz : zPart (m + Finsupp.single (Sum.inl y) 1) = zPart m := by
    ext z
    simp [zPart_apply]
  have hle : zMonomSupportCard (m + Finsupp.single (Sum.inl y) 1) ≤ zPolyMonomialSupport f :=
    Finset.le_sup (f := zMonomSupportCard) hmem
  simpa only [zMonomSupportCard, hz] using hle

/-- If `zPolyMonomialSupport f = 0`, then `f` depends only on the `Y` variables. -/
theorem exists_rename_inl_of_zPolyMonomialSupport_eq_zero {f : MvPolynomial (Y ⊕ Z) F}
    (hf : zPolyMonomialSupport f = 0) :
    ∃ R : MvPolynomial Y F, f = rename (Sum.inl : Y → Y ⊕ Z) R := by
  refine ⟨∑ m ∈ f.support, monomial (yPart m) (f.coeff m), ?_⟩
  rw [map_sum]
  conv_lhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MvPolynomial.rename_monomial]
  have hzc : zMonomSupportCard m = 0 :=
    Nat.eq_zero_of_le_zero (hf ▸ Finset.le_sup (f := zMonomSupportCard) hm)
  have hz0 : zPart m = 0 := by
    rw [zMonomSupportCard, Finset.card_eq_zero, Finsupp.support_eq_empty] at hzc
    exact hzc
  have hm_eq : (yPart m).mapDomain Sum.inl = m := by
    have := mapDomain_yPart_add_zPart m
    rw [hz0, Finsupp.mapDomain_zero, add_zero] at this
    exact this
  rw [hm_eq]

/-- `zPolyMonomialSupport f` is bounded by the number of `Z`-variables appearing in `f`. -/
theorem zPolyMonomialSupport_le_card_zVars [Fintype Z] (f : MvPolynomial (Y ⊕ Z) F) :
    zPolyMonomialSupport f ≤
      (Finset.univ.filter fun z : Z ↦ 0 < f.degreeOf (Sum.inr z)).card := by
  classical
  rw [zPolyMonomialSupport_le_iff]
  intro m hm
  refine Finset.card_le_card fun z hz ↦ ?_
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ z, ?_⟩
  rw [Finsupp.mem_support_iff, zPart_apply] at hz
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hz) (MvPolynomial.le_degreeOf_of_mem_support _ hm)

end YZSplit

/-! ### Preprocessing a Syntactically Multi-r-ic Product (Section 3.1) -/

section Preprocessing

variable {F Y Z : Type*} [CommSemiring F]

private lemma perm_cons_eraseIdx {α : Type*} :
    ∀ (L : List α) {i : ℕ} (hi : i < L.length), (L[i]'hi :: L.eraseIdx i).Perm L
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: t, 0, _ => by simp
  | a :: t, i + 1, hi => by
    have hi' : i < t.length := Nat.lt_of_succ_lt_succ hi
    have ih := perm_cons_eraseIdx t hi'
    simpa [List.eraseIdx_cons_succ] using (List.Perm.swap a (t[i]'hi') (t.eraseIdx i)).trans
      (ih.cons a)

private lemma sum_fin_get {α : Type*} [AddCommMonoid α] (L : List α) :
    ∑ i : Fin L.length, L.get i = L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    change ∑ i : Fin (t.length + 1), (a :: t).get i = a + t.sum
    rw [Fin.sum_univ_succ]
    simp

private lemma prod_fin_get {α : Type*} [CommMonoid α] (L : List α) :
    ∏ i : Fin L.length, L.get i = L.prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    change ∏ i : Fin (t.length + 1), (a :: t).get i = a * t.prod
    rw [Fin.prod_univ_succ]
    simp

private lemma merge_factors_aux {μ r : ℕ} :
    ∀ (n : ℕ) (L : List (MvPolynomial (Y ⊕ Z) F)) (R : MvPolynomial Y F),
      L.length ≤ n →
      (∀ Q ∈ L, 0 < zPolyMonomialSupport Q ∧ zPolyMonomialSupport Q ≤ μ) →
      (∀ z : Z, (L.map fun Q ↦ Q.degreeOf (Sum.inr z)).sum ≤ r) →
      ∃ (L' : List (MvPolynomial (Y ⊕ Z) F)) (R' : MvPolynomial Y F),
        L'.prod * rename (Sum.inl : Y → Y ⊕ Z) R' = L.prod * rename (Sum.inl : Y → Y ⊕ Z) R ∧
        (∀ Q ∈ L', 0 < zPolyMonomialSupport Q ∧ zPolyMonomialSupport Q ≤ μ) ∧
        (∀ z : Z, (L'.map fun Q ↦ Q.degreeOf (Sum.inr z)).sum ≤ r) ∧
        (∀ i j : Fin L'.length, i ≠ j →
          μ < zPolyMonomialSupport (L'.get i) + zPolyMonomialSupport (L'.get j)) := by
  intro n
  induction n with
  | zero =>
    intro L R hlen hsupp hdeg
    have hL : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hL
    exact ⟨[], R, rfl, hsupp, hdeg, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    intro L R hlen hsupp hdeg
    classical
    by_cases hpair : ∃ i j : Fin L.length, i < j ∧
        zPolyMonomialSupport (L.get i) + zPolyMonomialSupport (L.get j) ≤ μ
    · obtain ⟨i, j, hij, hsum_le⟩ := hpair
      let Q₁ := L.get i
      let Q₂ := L.get j
      let L_rest := (L.eraseIdx j.1).eraseIdx i.1
      have hlen_j : (L.eraseIdx j.1).length = L.length - 1 :=
        List.length_eraseIdx_of_lt j.2
      have hi_lt : i.1 < (L.eraseIdx j.1).length := by omega
      have hlen_rest : L_rest.length = L.length - 2 := by
        rw [List.length_eraseIdx_of_lt hi_lt, hlen_j]
        omega
      have hperm : (Q₁ :: Q₂ :: L_rest).Perm L := by
        have hp1 : (Q₂ :: L.eraseIdx j.1).Perm L := by
          simpa [Q₂] using perm_cons_eraseIdx L j.2
        have hget_i : (L.eraseIdx j.1)[i.1]'hi_lt = Q₁ := by
          rw [List.getElem_eraseIdx_of_lt hi_lt hij]
          rfl
        have hp2 : (Q₁ :: L_rest).Perm (L.eraseIdx j.1) := by
          simpa [L_rest, hget_i] using perm_cons_eraseIdx (L.eraseIdx j.1) hi_lt
        exact (List.Perm.swap Q₂ Q₁ L_rest).trans ((hp2.cons Q₂).trans hp1)
      have hprod_eq : (Q₁ * Q₂) * L_rest.prod = L.prod := by
        have hp := hperm.prod_eq
        simpa [List.prod_cons, mul_assoc] using hp
      have hdeg_rest : ∀ z : Z,
          (Q₁ * Q₂).degreeOf (Sum.inr z) + (L_rest.map fun Q ↦ Q.degreeOf (Sum.inr z)).sum ≤ r := by
        intro z
        have hp := (hperm.map fun Q ↦ Q.degreeOf (Sum.inr z)).sum_eq
        have hmul_deg : (Q₁ * Q₂).degreeOf (Sum.inr z) ≤
            Q₁.degreeOf (Sum.inr z) + Q₂.degreeOf (Sum.inr z) :=
          MvPolynomial.degreeOf_mul_le _ _ _
        simp only [List.map_cons, List.sum_cons] at hp
        have hz := hdeg z
        omega
      have hsupp_rest : ∀ Q ∈ L_rest, 0 < zPolyMonomialSupport Q ∧ zPolyMonomialSupport Q ≤ μ :=
        fun Q hQ ↦ hsupp Q (hperm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQ)))
      have hsupp_mul : zPolyMonomialSupport (Q₁ * Q₂) ≤ μ :=
        le_trans (zPolyMonomialSupport_mul_le Q₁ Q₂) hsum_le
      rcases Nat.eq_zero_or_pos (zPolyMonomialSupport (Q₁ * Q₂)) with hz0 | hzpos
      · obtain ⟨R₀, hR₀⟩ := exists_rename_inl_of_zPolyMonomialSupport_eq_zero hz0
        obtain ⟨L', R', hprod', hsupp', hdeg', hpair'⟩ :=
          ih L_rest (R₀ * R) (by omega) hsupp_rest (fun z ↦ by have := hdeg_rest z; omega)
        refine ⟨L', R', ?_, hsupp', hdeg', hpair'⟩
        rw [hprod', map_mul, ← hR₀]
        calc
          L_rest.prod * (Q₁ * Q₂ * rename (Sum.inl : Y → Y ⊕ Z) R)
            = (Q₁ * Q₂ * L_rest.prod) * rename (Sum.inl : Y → Y ⊕ Z) R := by ring
          _ = L.prod * rename (Sum.inl : Y → Y ⊕ Z) R := by rw [hprod_eq]
      · obtain ⟨L', R', hprod', hsupp', hdeg', hpair'⟩ :=
          ih ((Q₁ * Q₂) :: L_rest) R (by simp [hlen_rest]; omega)
            (fun Q hQ ↦ by
              rcases List.mem_cons.mp hQ with rfl | hQr
              · exact ⟨hzpos, hsupp_mul⟩
              · exact hsupp_rest Q hQr)
            (fun z ↦ by simpa [List.map_cons, List.sum_cons] using hdeg_rest z)
        refine ⟨L', R', ?_, hsupp', hdeg', hpair'⟩
        rw [hprod', List.prod_cons, hprod_eq]
    · push Not at hpair
      refine ⟨L, R, rfl, hsupp, hdeg, fun i j hij ↦ ?_⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hpair i j hlt
      · rw [add_comm]
        exact hpair j i hgt

/-- **Preprocessing (Section 3.1).** Any syntactically multi-`r`-ic product of factors of
`Z`-monomial support at most `μ` can be rewritten as `(∏_{i : Fin t} Q_i) * R(Y)` where each `Q_i`
has `Z`-monomial support at most `μ` and `t ≤ ⌊2 m r / μ⌋` (whenever `μ ≤ 2 m r` and `0 < μ`). -/
theorem exists_processed_factorization [Fintype Z] {D μ r : ℕ}
    (Qtilde : Fin D → MvPolynomial (Y ⊕ Z) F)
    (hμ_pos : 0 < μ)
    (hsupp : ∀ i : Fin D, zPolyMonomialSupport (Qtilde i) ≤ μ)
    (hdeg : ∀ z : Z, ∑ i : Fin D, (Qtilde i).degreeOf (Sum.inr z) ≤ r)
    (hsmall : μ ≤ 2 * Fintype.card Z * r) :
    ∃ (t : ℕ) (Q : Fin t → MvPolynomial (Y ⊕ Z) F) (R : MvPolynomial Y F),
      t ≤ (2 * Fintype.card Z * r) / μ ∧
      (∏ i : Fin t, Q i) * rename (Sum.inl : Y → Y ⊕ Z) R = ∏ i : Fin D, Qtilde i ∧
      ∀ i : Fin t, zPolyMonomialSupport (Q i) ≤ μ := by
  classical
  -- Split `Fin D` into factors with `zPolyMonomialSupport > 0` and `Y`-only factors.
  let posIdx : Finset (Fin D) := Finset.univ.filter fun i ↦ 0 < zPolyMonomialSupport (Qtilde i)
  let zeroIdx : Finset (Fin D) := Finset.univ.filter fun i ↦ zPolyMonomialSupport (Qtilde i) = 0
  have hdisj : Disjoint posIdx zeroIdx := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [posIdx, zeroIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega
  have hunion : posIdx ∪ zeroIdx = Finset.univ := by
    ext i
    simp only [posIdx, zeroIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    omega
  have hR_exists : ∃ R₀ : MvPolynomial Y F,
      ∏ i ∈ zeroIdx, Qtilde i = rename (Sum.inl : Y → Y ⊕ Z) R₀ := by
    have hmem : ∀ i ∈ zeroIdx, ∃ r_i : MvPolynomial Y F,
        Qtilde i = rename (Sum.inl : Y → Y ⊕ Z) r_i := fun i hi ↦
      exists_rename_inl_of_zPolyMonomialSupport_eq_zero (Finset.mem_filter.mp hi).2
    choose r_fn hr_fn using hmem
    refine ⟨∏ i ∈ zeroIdx.attach, r_fn i.1 i.2, ?_⟩
    rw [map_prod, ← Finset.prod_attach zeroIdx Qtilde]
    exact Finset.prod_congr rfl fun i _ ↦ hr_fn i.1 i.2
  obtain ⟨R₀, hR₀⟩ := hR_exists
  let L₀ : List (MvPolynomial (Y ⊕ Z) F) := posIdx.toList.map Qtilde
  have hL₀_prod : L₀.prod = ∏ i ∈ posIdx, Qtilde i := by
    change (Multiset.ofList (posIdx.toList.map Qtilde)).prod = (posIdx.val.map Qtilde).prod
    rw [← Multiset.map_coe, Finset.coe_toList]
  have hL₀_supp : ∀ Q ∈ L₀, 0 < zPolyMonomialSupport Q ∧ zPolyMonomialSupport Q ≤ μ := by
    intro Q hQ
    rcases List.mem_map.mp hQ with ⟨i, hi, rfl⟩
    have hi' : i ∈ posIdx := Finset.mem_toList.mp hi
    exact ⟨(Finset.mem_filter.mp hi').2, hsupp i⟩
  have hL₀_deg : ∀ z : Z, (L₀.map fun Q ↦ Q.degreeOf (Sum.inr z)).sum ≤ r := by
    intro z
    have hsum_eq : (L₀.map fun Q ↦ Q.degreeOf (Sum.inr z)).sum =
        ∑ i ∈ posIdx, (Qtilde i).degreeOf (Sum.inr z) := by
      have hmap : (L₀.map fun Q ↦ Q.degreeOf (Sum.inr z)) =
          posIdx.toList.map (fun i ↦ (Qtilde i).degreeOf (Sum.inr z)) := by
        simp [L₀, List.map_map, Function.comp_def]
      rw [hmap]
      change (Multiset.ofList (posIdx.toList.map fun i ↦ (Qtilde i).degreeOf (Sum.inr z))).sum =
        (posIdx.val.map fun i ↦ (Qtilde i).degreeOf (Sum.inr z)).sum
      rw [← Multiset.map_coe, Finset.coe_toList]
    rw [hsum_eq]
    exact le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _) (hdeg z)
  obtain ⟨L', R', hprod', hsupp', hdeg', hpair'⟩ :=
    merge_factors_aux L₀.length L₀ R₀ le_rfl hL₀_supp hL₀_deg
  refine ⟨L'.length, fun i ↦ L'.get i, R', ?_, ?_, fun i ↦ (hsupp' (L'.get i) (List.get_mem _ _)).2⟩
  · -- Bound `L'.length ≤ (2 * |Z| * r) / μ`.
    rw [Nat.le_div_iff_mul_le hμ_pos]
    by_cases hlen2 : L'.length < 2
    · have hlen01 : L'.length = 0 ∨ L'.length = 1 := by omega
      rcases hlen01 with h0 | h1
      · rw [h0, zero_mul]; exact Nat.zero_le _
      · rw [h1, one_mul]; exact hsmall
    · push Not at hlen2
      have hsum_pair :
          L'.length * (μ + 1) ≤ 2 * ∑ i : Fin L'.length, zPolyMonomialSupport (L'.get i) := by
        let next : Fin L'.length ≃ Fin L'.length :=
          { toFun := fun i ↦ ⟨(i.1 + 1) % L'.length, Nat.mod_lt _ (by omega)⟩
            invFun := fun i ↦ ⟨(i.1 + L'.length - 1) % L'.length, Nat.mod_lt _ (by omega)⟩
            left_inv := fun i ↦ by
              ext
              dsimp only
              have hi : i.1 < L'.length := i.2
              by_cases h : i.1 + 1 < L'.length
              · rw [Nat.mod_eq_of_lt h,
                  show i.1 + 1 + L'.length - 1 = i.1 + L'.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hi]
              · have heq : i.1 + 1 = L'.length := by omega
                rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
                omega
            right_inv := fun i ↦ by
              ext
              dsimp only
              have hi : i.1 < L'.length := i.2
              by_cases h0 : i.1 = 0
              · rw [h0, zero_add, Nat.mod_eq_of_lt (show L'.length - 1 < L'.length by omega),
                  Nat.sub_add_cancel (by omega), Nat.mod_self]
              · have h1 : i.1 + L'.length - 1 = (i.1 - 1) + L'.length := by omega
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (show i.1 - 1 < L'.length by omega),
                  Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi] }
        have hne_next : ∀ i : Fin L'.length, i ≠ next i := by
          intro i heq
          have hv : i.1 = (i.1 + 1) % L'.length := congrArg Fin.val heq
          have hi : i.1 < L'.length := i.2
          by_cases h : i.1 + 1 < L'.length
          · rw [Nat.mod_eq_of_lt h] at hv; omega
          · have heq' : i.1 + 1 = L'.length := by omega
            rw [heq', Nat.mod_self] at hv; omega
        have h1 : L'.length * (μ + 1) ≤
            ∑ i : Fin L'.length,
              (zPolyMonomialSupport (L'.get i) + zPolyMonomialSupport (L'.get (next i))) := by
          calc
            L'.length * (μ + 1) = ∑ _i : Fin L'.length, (μ + 1) := by simp
            _ ≤ ∑ i : Fin L'.length,
                  (zPolyMonomialSupport (L'.get i) + zPolyMonomialSupport (L'.get (next i))) :=
                Finset.sum_le_sum fun i _ ↦ hpair' i (next i) (hne_next i)
        have h2 : (∑ i : Fin L'.length, zPolyMonomialSupport (L'.get (next i))) =
            ∑ i : Fin L'.length, zPolyMonomialSupport (L'.get i) :=
          Fintype.sum_equiv next _ _ fun _ ↦ rfl
        rw [Finset.sum_add_distrib, h2, ← two_mul] at h1
        exact h1
      have hsum_le_mr : ∑ i : Fin L'.length, zPolyMonomialSupport (L'.get i) ≤
          Fintype.card Z * r := by
        calc
          ∑ i : Fin L'.length, zPolyMonomialSupport (L'.get i)
            ≤ ∑ i : Fin L'.length,
                (Finset.univ.filter fun z : Z ↦ 0 < (L'.get i).degreeOf (Sum.inr z)).card :=
              Finset.sum_le_sum fun i _ ↦ zPolyMonomialSupport_le_card_zVars (L'.get i)
          _ = ∑ i : Fin L'.length,
                ∑ z : Z, if 0 < (L'.get i).degreeOf (Sum.inr z) then 1 else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.card_filter]
          _ = ∑ z : Z, ∑ i : Fin L'.length,
                if 0 < (L'.get i).degreeOf (Sum.inr z) then 1 else 0 := Finset.sum_comm
          _ ≤ ∑ z : Z, ∑ i : Fin L'.length, (L'.get i).degreeOf (Sum.inr z) := by
              refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
              split_ifs with hpos
              · exact hpos
              · exact Nat.zero_le _
          _ = ∑ z : Z, (L'.map fun Q ↦ Q.degreeOf (Sum.inr z)).sum := by
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              have h := sum_fin_get (L'.map fun Q ↦ Q.degreeOf (Sum.inr z))
              rw [← h]
              refine Fintype.sum_equiv (finCongr (List.length_map _)).symm _ _ fun i ↦ ?_
              simp
          _ ≤ ∑ _z : Z, r := Finset.sum_le_sum fun z _ ↦ hdeg' z
          _ = Fintype.card Z * r := by simp
      have hle_mul : L'.length * μ ≤ L'.length * (μ + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ μ)
      calc
        L'.length * μ ≤ L'.length * (μ + 1) := hle_mul
        _ ≤ 2 * ∑ i : Fin L'.length, zPolyMonomialSupport (L'.get i) := hsum_pair
        _ ≤ 2 * (Fintype.card Z * r) := Nat.mul_le_mul_left 2 hsum_le_mr
        _ = 2 * Fintype.card Z * r := by ring
  · -- Product equality.
    have hprod_fin : ∏ i : Fin L'.length, L'.get i = L'.prod := prod_fin_get L'
    rw [hprod_fin, hprod', hL₀_prod, ← hR₀, ← Finset.prod_union hdisj, hunion]

end Preprocessing

/-! ### Lemma 8 and Lemma 9: Upper Bounds on `Γ_{k, ℓ}` -/

section UpperBoundLemmas

/-- The inductive spanning subspace used in the proof of Lemma 8:
span of `(∏_{i ∈ S} Q_i) · m_Z · h(Y)` with `#S = t - min t k` and either `m_Z` multilinear of
degree at most `k μ` or `m_Z` non-multilinear. -/
private noncomputable def derivSpan (F : Type*) [Field F] {Y Z : Type*} {t : ℕ}
    (Q : Fin t → MvPolynomial (Y ⊕ Z) F) (k μ : ℕ) : Submodule F (MvPolynomial (Y ⊕ Z) F) :=
  Submodule.span F
    { g : MvPolynomial (Y ⊕ Z) F |
      ∃ (S : Finset (Fin t)) (m : Z →₀ ℕ) (h : MvPolynomial Y F),
        S.card = t - min t k ∧
        ((isMultilinearMonom m ∧ monomialDegree m ≤ k * μ) ∨ ¬ isMultilinearMonom m) ∧
        g = (∏ i ∈ S, Q i) * rename (Sum.inr : Z → Y ⊕ Z) (monomial m 1) *
              rename (Sum.inl : Y → Y ⊕ Z) h }

variable {F Y Z : Type*} [Field F]

private lemma pderiv_inl_rename_inr (y : Y) (g : MvPolynomial Z F) :
    pderiv (Sum.inl y) (rename (Sum.inr : Z → Y ⊕ Z) g) = 0 := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p z hp =>
    rw [map_mul, MvPolynomial.rename_X, Derivation.leibniz, hp]
    simp [MvPolynomial.pderiv_X_of_ne]

private lemma pderiv_inl_rename_inl (y : Y) (h : MvPolynomial Y F) :
    pderiv (Sum.inl y) (rename (Sum.inl : Y → Y ⊕ Z) h) =
      rename (Sum.inl : Y → Y ⊕ Z) (pderiv y h) := by
  classical
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p y' hp =>
    rw [map_mul, MvPolynomial.rename_X, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.rename_X, hp]
    congr 1
    by_cases hy : y' = y
    · subst hy; simp
    · have hne : (Sum.inl y' : Y ⊕ Z) ≠ Sum.inl y := fun h1 ↦ hy (Sum.inl.inj h1)
      simp [MvPolynomial.pderiv_X_of_ne hy, MvPolynomial.pderiv_X_of_ne hne]

private lemma prod_mul_poly_mem_derivSpan {t k μ : ℕ}
    {Q : Fin t → MvPolynomial (Y ⊕ Z) F}
    {S' : Finset (Fin t)} (hS' : S'.card = t - min t (k + 1))
    {P : MvPolynomial (Y ⊕ Z) F} (hP : zPolyMonomialSupport P ≤ μ)
    {m : Z →₀ ℕ} (hm : (isMultilinearMonom m ∧ monomialDegree m ≤ k * μ) ∨ ¬ isMultilinearMonom m)
    (h : MvPolynomial Y F) :
    (∏ i ∈ S', Q i) * P * rename (Sum.inr : Z → Y ⊕ Z) (monomial m 1) *
      rename (Sum.inl : Y → Y ⊕ Z) h ∈ derivSpan F Q (k + 1) μ := by
  classical
  have hPsum : (∏ i ∈ S', Q i) * P * rename (Sum.inr : Z → Y ⊕ Z) (monomial m 1) *
      rename (Sum.inl : Y → Y ⊕ Z) h =
      ∑ e ∈ P.support, (∏ i ∈ S', Q i) * monomial e (P.coeff e) *
        rename (Sum.inr : Z → Y ⊕ Z) (monomial m 1) * rename (Sum.inl : Y → Y ⊕ Z) h := by
    conv_lhs => rw [P.as_sum]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  rw [hPsum]
  refine Submodule.sum_mem _ fun e he ↦ ?_
  have he_z : zMonomSupportCard e ≤ μ :=
    le_trans (Finset.le_sup (f := zMonomSupportCard) he) hP
  rw [monomial_eq_rename_mul_rename e (P.coeff e)]
  have hrew :
      (∏ i ∈ S', Q i) *
        (rename (Sum.inr : Z → Y ⊕ Z) (monomial (zPart e) 1) *
          rename (Sum.inl : Y → Y ⊕ Z) (monomial (yPart e) (P.coeff e))) *
        rename (Sum.inr : Z → Y ⊕ Z) (monomial m 1) *
        rename (Sum.inl : Y → Y ⊕ Z) h =
      (∏ i ∈ S', Q i) *
        rename (Sum.inr : Z → Y ⊕ Z) (monomial (zPart e + m) 1) *
        rename (Sum.inl : Y → Y ⊕ Z) (monomial (yPart e) (P.coeff e) * h) := by
    have hmon :
        rename (Sum.inr : Z → Y ⊕ Z) (monomial (zPart e + m) (1 : F)) =
        rename (Sum.inr : Z → Y ⊕ Z) (monomial (zPart e) 1) *
          rename (Sum.inr : Z → Y ⊕ Z) (monomial m 1) := by
      rw [← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmon, map_mul]
    ring
  rw [hrew]
  refine Submodule.subset_span ⟨S', zPart e + m, monomial (yPart e) (P.coeff e) * h, hS', ?_, rfl⟩
  by_cases hml : isMultilinearMonom (zPart e + m)
  · left
    refine ⟨hml, ?_⟩
    have hml_e : isMultilinearMonom (zPart e) := isMultilinearMonom_add_left hml
    have hml_m : isMultilinearMonom m := isMultilinearMonom_add_right hml
    have hdeg_e : monomialDegree (zPart e) ≤ μ := by
      rw [monomialDegree_eq_supportCard_of_isMultilinear hml_e]
      exact he_z
    have hdeg_m : monomialDegree m ≤ k * μ := by
      rcases hm with ⟨_, hdm⟩ | hnot
      · exact hdm
      · exact absurd hml_m hnot
    rw [monomialDegree_add]
    calc
      monomialDegree (zPart e) + monomialDegree m ≤ μ + k * μ := Nat.add_le_add hdeg_e hdeg_m
      _ = (k + 1) * μ := by ring
  · right
    exact hml

private lemma pderivY_mem_derivSpan {t μ : ℕ}
    {Q : Fin t → MvPolynomial (Y ⊕ Z) F} (hQ : ∀ i : Fin t, zPolyMonomialSupport (Q i) ≤ μ)
    (R : MvPolynomial Y F) :
    ∀ (k : ℕ) (α : Fin k → Y),
      pderivY F α ((∏ i : Fin t, Q i) * rename (Sum.inl : Y → Y ⊕ Z) R) ∈ derivSpan F Q k μ := by
  intro k
  induction k with
  | zero =>
    intro α
    rw [pderivY_zero]
    refine Submodule.subset_span ⟨Finset.univ, 0, R, ?_, Or.inl ⟨isMultilinearMonom_zero, by simp⟩,
      ?_⟩
    · simp
    · simp
  | succ k ih =>
    intro α
    rw [pderivY_succ]
    have hmem : pderivY F (Fin.tail α) ((∏ i : Fin t, Q i) * rename (Sum.inl : Y → Y ⊕ Z) R) ∈
        derivSpan F Q k μ := ih (Fin.tail α)
    have hmap : (derivSpan F Q k μ).map (pderiv (Sum.inl (α 0))).toLinearMap ≤
        derivSpan F Q (k + 1) μ := by
      rw [derivSpan, Submodule.map_span_le]
      rintro _ ⟨S, m, h, hScard, hm, rfl⟩
      classical
      rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
      · have ht_le : t ≤ k := by
          simp only [Finset.card_empty] at hScard
          omega
        have hcard' : (∅ : Finset (Fin t)).card = t - min t (k + 1) := by
          simp only [Finset.card_empty]
          omega
        simp only [Finset.prod_empty, one_mul, Derivation.coeFn_coe]
        rw [Derivation.leibniz, pderiv_inl_rename_inr, smul_zero, add_zero, smul_eq_mul,
          pderiv_inl_rename_inl]
        refine Submodule.subset_span ⟨∅, m, pderiv (α 0) h, hcard', ?_, by simp⟩
        rcases hm with ⟨hml, hdeg⟩ | hnot
        · left
          exact ⟨hml, le_trans hdeg (Nat.mul_le_mul_right μ (Nat.le_succ k))⟩
        · exact Or.inr hnot
      · have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
        have hk_lt : k < t := by omega
        have herase_card : ∀ a ∈ S, (S.erase a).card = t - min t (k + 1) := by
          intro a ha
          rw [Finset.card_erase_of_mem ha, hScard]
          omega
        change pderiv (Sum.inl (α 0))
            ((∏ i ∈ S, Q i) * rename (Sum.inr : Z → Y ⊕ Z) (monomial m 1) *
              rename (Sum.inl : Y → Y ⊕ Z) h) ∈ derivSpan F Q (k + 1) μ
        rw [Derivation.leibniz, Derivation.leibniz, pderiv_inl_rename_inr, smul_zero, zero_add,
          Derivation.leibniz_prod, pderiv_inl_rename_inl]
        simp only [smul_eq_mul]
        refine Submodule.add_mem _ ?_ ?_
        · have hrew :
              (∏ i ∈ S, Q i) * rename (Sum.inr : Z → Y ⊕ Z) (monomial m 1) *
                rename (Sum.inl : Y → Y ⊕ Z) (pderiv (α 0) h) =
              (∏ i ∈ S.erase i₀, Q i) * Q i₀ * rename (Sum.inr : Z → Y ⊕ Z) (monomial m 1) *
                rename (Sum.inl : Y → Y ⊕ Z) (pderiv (α 0) h) := by
            rw [← Finset.mul_prod_erase S Q hi₀]
            ring
          rw [hrew]
          exact prod_mul_poly_mem_derivSpan (herase_card i₀ hi₀) (hQ i₀) hm (pderiv (α 0) h)
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Submodule.sum_mem _ fun a ha ↦ ?_
          have hrew :
              rename (Sum.inl : Y → Y ⊕ Z) h *
                (rename (Sum.inr : Z → Y ⊕ Z) (monomial m 1) *
                  ((∏ i ∈ S.erase a, Q i) * pderiv (Sum.inl (α 0)) (Q a))) =
              (∏ i ∈ S.erase a, Q i) * pderiv (Sum.inl (α 0)) (Q a) *
                rename (Sum.inr : Z → Y ⊕ Z) (monomial m 1) *
                rename (Sum.inl : Y → Y ⊕ Z) h := by ring
          rw [hrew]
          exact prod_mul_poly_mem_derivSpan (herase_card a ha)
            (le_trans (zPolyMonomialSupport_pderiv_inl_le (α 0) (Q a)) (hQ a)) hm h
    exact hmap ⟨_, hmem, rfl⟩

/-- The finite set of multilinear monomials in `Z` of degree at most `D`, constructed via subsets
of `Z` of cardinality at most `D`. -/
private noncomputable def multilinearMonomFinset (Z : Type*) [Fintype Z] [DecidableEq Z] (D : ℕ) :
    Finset (Z →₀ ℕ) :=
  (Finset.univ.filter fun A : Finset Z ↦ A.card ≤ D).image
    fun A ↦ ∑ z ∈ A, Finsupp.single z 1

private lemma mem_multilinearMonomFinset_of_isMultilinear {Z : Type*} [Fintype Z] [DecidableEq Z]
    {m : Z →₀ ℕ} {D : ℕ} (hml : isMultilinearMonom m) (hdeg : monomialDegree m ≤ D) :
    m ∈ multilinearMonomFinset Z D := by
  rw [multilinearMonomFinset, Finset.mem_image]
  refine ⟨m.support, ?_, ?_⟩
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change monomialSupportCard m ≤ D
    rwa [← monomialDegree_eq_supportCard_of_isMultilinear hml]
  · ext z
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
    by_cases hz : z ∈ m.support
    · rw [Finset.sum_eq_single z]
      · simp only [↓reduceIte]
        have hpos : 1 ≤ m z := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hz)
        exact (le_antisymm (hml z) hpos).symm
      · intro w _ hw; simp [hw]
      · intro h; exact absurd hz h
    · have hz0 : m z = 0 := Finsupp.notMem_support_iff.mp hz
      rw [hz0]
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hne : w ≠ z := fun h ↦ hz (h ▸ hw)
      simp [hne]

private lemma card_multilinearMonomFinset_le (Z : Type*) [Fintype Z] [DecidableEq Z] (D : ℕ) :
    (multilinearMonomFinset Z D).card ≤ ∑ i ∈ Finset.range (D + 1), (Fintype.card Z).choose i := by
  calc
    (multilinearMonomFinset Z D).card
      ≤ (Finset.univ.filter fun A : Finset Z ↦ A.card ≤ D).card := Finset.card_image_le
    _ = ∑ i ∈ Finset.range (D + 1), (Fintype.card Z).choose i :=
        Finset.card_filter_card_le_eq_sum_choose D

/-- Sharp upper bound on `Γ_{k, ℓ}(T)` for a single product `T = (∏_{i : Fin t} Q_i) * R(Y)`,
valid for ALL `t ≥ 0` (including `t < k`). -/
theorem gammaMeasure_prod_le_sum_choose [Fintype Z] {t k ℓ μ : ℕ}
    (Q : Fin t → MvPolynomial (Y ⊕ Z) F) (R : MvPolynomial Y F)
    (hQ : ∀ i : Fin t, zPolyMonomialSupport (Q i) ≤ μ) :
    gammaMeasure k ℓ ((∏ i : Fin t, Q i) * rename (Sum.inl : Y → Y ⊕ Z) R) ≤
      t.choose (min t k) * ∑ i ∈ Finset.range (ℓ + k * μ + 1), (Fintype.card Z).choose i := by
  classical
  let T : MvPolynomial (Y ⊕ Z) F := (∏ i : Fin t, Q i) * rename (Sum.inl : Y → Y ⊕ Z) R
  let subs : Finset (Finset (Fin t)) := Finset.powersetCard (t - min t k) Finset.univ
  let mons : Finset (Z →₀ ℕ) := multilinearMonomFinset Z (ℓ + k * μ)
  let gens : Finset (MvPolynomial Z F) :=
    (subs ×ˢ mons).image fun p ↦
      multProj F ((∏ i ∈ p.1, evalYZero F (Q i)) * monomial p.2 1)
  have hle : projShiftedSkewSpace F k ℓ T ≤ Submodule.span F (gens : Set (MvPolynomial Z F)) := by
    rw [projShiftedSkewSpace_le_iff]
    intro α m' hm'
    have hmem_deriv : pderivY F α T ∈ derivSpan F Q k μ := pderivY_mem_derivSpan hQ R k α
    let L : MvPolynomial (Y ⊕ Z) F →ₗ[F] MvPolynomial Z F :=
      (multProj F).comp ((LinearMap.mulLeft F (monomial m' 1)).comp (evalYZero F).toLinearMap)
    have hmap : (derivSpan F Q k μ).map L ≤ Submodule.span F (gens : Set (MvPolynomial Z F)) := by
      rw [derivSpan, Submodule.map_span_le]
      rintro _ ⟨S, m, h, hScard, hm, rfl⟩
      change multProj F (monomial m' 1 *
          evalYZero F ((∏ i ∈ S, Q i) * rename (Sum.inr : Z → Y ⊕ Z) (monomial m 1) *
            rename (Sum.inl : Y → Y ⊕ Z) h)) ∈ Submodule.span F (gens : Set (MvPolynomial Z F))
      have heval :
          evalYZero F ((∏ i ∈ S, Q i) * rename (Sum.inr : Z → Y ⊕ Z) (monomial m 1) *
            rename (Sum.inl : Y → Y ⊕ Z) h) =
          (∏ i ∈ S, evalYZero F (Q i)) * monomial m 1 * C (MvPolynomial.eval 0 h) := by
        rw [map_mul, map_mul, map_prod, evalYZero_rename_inr, evalYZero_rename_inl]
      rw [heval]
      have hrew :
          monomial m' 1 *
              ((∏ i ∈ S, evalYZero F (Q i)) * monomial m 1 * C (MvPolynomial.eval 0 h)) =
          MvPolynomial.eval 0 h •
            ((∏ i ∈ S, evalYZero F (Q i)) * monomial (m' + m) 1) := by
        have hmon : monomial (m' + m) (1 : F) = monomial m' 1 * monomial m 1 := by
          rw [MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hmon, ← MvPolynomial.C_mul']
        ring
      rw [hrew, map_smul]
      refine Submodule.smul_mem _ _ ?_
      by_cases hml : isMultilinearMonom (m' + m)
      · have hml_m : isMultilinearMonom m := isMultilinearMonom_add_right hml
        have hdeg_m : monomialDegree m ≤ k * μ := by
          rcases hm with ⟨_, hdm⟩ | hnot
          · exact hdm
          · exact absurd hml_m hnot
        have hdeg_sum : monomialDegree (m' + m) ≤ ℓ + k * μ := by
          rw [monomialDegree_add]
          exact Nat.add_le_add hm' hdeg_m
        refine Submodule.subset_span ?_
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨(S, m' + m), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
        · rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ S, hScard⟩
        · exact mem_multilinearMonomFinset_of_isMultilinear hml hdeg_sum
      · rw [multProj_mul_monomial_of_not_isMultilinear _ hml]
        exact Submodule.zero_mem _
    exact hmap ⟨_, hmem_deriv, rfl⟩
  have hfin : Module.Finite F (Submodule.span F (gens : Set (MvPolynomial Z F))) :=
    Module.Finite.of_fg (Submodule.fg_span (Finset.finite_toSet gens))
  calc
    gammaMeasure k ℓ T = Module.finrank F (projShiftedSkewSpace F k ℓ T) := rfl
    _ ≤ Module.finrank F (Submodule.span F (gens : Set (MvPolynomial Z F))) :=
        Submodule.finrank_mono hle
    _ ≤ gens.card := by
        simpa using finrank_span_le_card (R := F) (gens : Set (MvPolynomial Z F))
    _ ≤ (subs ×ˢ mons).card := Finset.card_image_le
    _ = subs.card * mons.card := Finset.card_product subs mons
    _ = t.choose (t - min t k) * mons.card := by
        simp [subs, Finset.card_powersetCard]
    _ = t.choose (min t k) * mons.card := by
        rw [Nat.choose_symm (Nat.min_le_left t k)]
    _ ≤ t.choose (min t k) * ∑ i ∈ Finset.range (ℓ + k * μ + 1), (Fintype.card Z).choose i :=
        Nat.mul_le_mul_left _ (card_multilinearMonomFinset_le Z (ℓ + k * μ))

/-- **Lemma 8 (Upper bound on `Γ_{k, ℓ}(T)`).** Let `k, ℓ, μ` be positive integers with
`ℓ + k μ < m / 2`, and let `T = Q₁(Y, Z) ⋯ Q_t(Y, Z) · R(Y)` with `k ≤ t` and
`|MonSupp(Q_i)| ≤ μ`. Then `Γ_{k, ℓ}(T) ≤ C(t, k) · C(m, ℓ + k μ) · (ℓ + k μ)`. -/
theorem lemma8_gammaMeasure_prod_le [Fintype Z] {t k ℓ μ : ℕ}
    (hk : 0 < k) (hℓ : 0 < ℓ) (hμ : 0 < μ) (hkt : k ≤ t)
    (hbound : 2 * (ℓ + k * μ) < Fintype.card Z)
    (Q : Fin t → MvPolynomial (Y ⊕ Z) F) (R : MvPolynomial Y F)
    (hQ : ∀ i : Fin t, polyMonomialSupport (Q i) ≤ μ) :
    gammaMeasure k ℓ ((∏ i : Fin t, Q i) * rename (Sum.inl : Y → Y ⊕ Z) R) ≤
      t.choose k * (Fintype.card Z).choose (ℓ + k * μ) * (ℓ + k * μ) := by
  have h1 := gammaMeasure_prod_le_sum_choose (k := k) (ℓ := ℓ) (μ := μ) Q R
    (fun i ↦ le_trans (zPolyMonomialSupport_le_polyMonomialSupport (Q i)) (hQ i))
  rw [min_eq_right hkt] at h1
  have h2 : ∑ i ∈ Finset.range (ℓ + k * μ + 1), (Fintype.card Z).choose i ≤
      (ℓ + k * μ) * (Fintype.card Z).choose (ℓ + k * μ) :=
    sum_choose_le_mul_choose (by nlinarith) hbound
  calc
    gammaMeasure k ℓ ((∏ i : Fin t, Q i) * rename (Sum.inl : Y → Y ⊕ Z) R)
      ≤ t.choose k * ((ℓ + k * μ) * (Fintype.card Z).choose (ℓ + k * μ)) :=
        le_trans h1 (Nat.mul_le_mul_left _ h2)
    _ = t.choose k * (Fintype.card Z).choose (ℓ + k * μ) * (ℓ + k * μ) := by ring

/-- Counterexample showing that the literal hypothesis `k ≤ t` is necessary in Lemma 8:
for `t = 0`, `k = 1`, `ℓ = 1`, `μ = 1`, `m = |Z| = 5` (`ℓ + k μ = 2 < 5 / 2`), and
`T = y₀` (`R(Y) = y₀`), we have `Γ_{1, 1}(T) ≥ 1 > 0 = C(0, 1) · C(5, 2) · 2`. -/
theorem lemma8_counterexample_t_lt_k :
    let T : MvPolynomial (Fin 1 ⊕ Fin 5) ℚ :=
      (∏ i : Fin 0, (Fin.elim0 i : MvPolynomial (Fin 1 ⊕ Fin 5) ℚ)) *
        rename (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 5) (X (0 : Fin 1))
    0 < gammaMeasure 1 1 T ∧
      (0 : ℕ).choose 1 * (Fintype.card (Fin 5)).choose (1 + 1 * 1) * (1 + 1 * 1) = 0 := by
  intro T
  refine ⟨?_, by simp⟩
  have hmem : (1 : MvPolynomial (Fin 5) ℚ) ∈ projShiftedSkewSpace ℚ 1 1 T := by
    have h1 := mem_projShiftedSkewSpace_of_pderiv (F := ℚ) (ℓ := 1) T (fun _ : Fin 1 ↦ (0 : Fin 1))
      0 (by simp)
    have hpd : pderivY ℚ (fun _ : Fin 1 ↦ (0 : Fin 1)) T = 1 := by
      simp [T, pderivY_succ, pderivY_zero]
    have harg : monomial 0 (1 : ℚ) * evalYZero ℚ (pderivY ℚ (fun _ : Fin 1 ↦ (0 : Fin 1)) T) =
        monomial 0 (1 : ℚ) := by
      simp [hpd]
    rw [harg, multProj_monomial_of_isMultilinear isMultilinearMonom_zero] at h1
    simpa [MvPolynomial.monomial_zero'] using h1
  have : Nontrivial (projShiftedSkewSpace ℚ 1 1 T) :=
    ⟨⟨⟨1, hmem⟩, ⟨0, Submodule.zero_mem _⟩, by intro h; exact one_ne_zero (congrArg Subtype.val h)⟩⟩
  have := projShiftedSkewSpace_finiteDimensional (F := ℚ) 1 1 T
  exact Module.finrank_pos

/-- Tighter binomial-sum version of Lemma 9 (used in Theorem 16 to avoid the extra `ℓ + k μ`
factor): for any syntactically multi-`r`-ic depth-four circuit `C` of bottom support `μ` and
size `s`, `Γ_{k, ℓ}(C) ≤ s · C(⌊2 m r / μ⌋, k) · ∑_{i=0}^{ℓ + k μ} C(m, i)`. -/
theorem gammaMeasure_circuit_le_sum_choose [Finite Y] [Fintype Z] {k r ℓ μ : ℕ}
    (hk : 0 < k) (hr : 0 < r) (hμ : 0 < μ) (hbound : 2 * (ℓ + k * μ) < Fintype.card Z)
    (C : DepthFourCircuit F (Y ⊕ Z))
    (hC_ric : C.IsMultiRic r) (hC_supp : C.HasBottomSupport μ) :
    gammaMeasure k ℓ C.eval ≤
      C.size * ((2 * Fintype.card Z * r) / μ).choose k *
        ∑ i ∈ Finset.range (ℓ + k * μ + 1), (Fintype.card Z).choose i := by
  classical
  have hsmall : μ ≤ 2 * Fintype.card Z * r := by
    have : μ ≤ k * μ := Nat.le_mul_of_pos_left μ hk
    nlinarith
  have hk_le_M : k ≤ (2 * Fintype.card Z * r) / μ := by
    rw [Nat.le_div_iff_mul_le hμ]
    nlinarith
  have htop : ∀ i : Fin C.topCount,
      gammaMeasure k ℓ (C.topPoly i) ≤
        ((2 * Fintype.card Z * r) / μ).choose k *
          ∑ j ∈ Finset.range (ℓ + k * μ + 1), (Fintype.card Z).choose j := by
    intro i
    have hsmul : C.topPoly i =
        C.topCoeff i • ∏ u : Fin (C.topFanin i), C.midPoly (C.topInputs i u) :=
      C.topPoly_eq_smul_prod i
    rw [hsmul]
    refine le_trans (gammaMeasure_smul_le k ℓ (C.topCoeff i) _) ?_
    obtain ⟨t, Q, R, ht_le, hprod_eq, hQ_supp⟩ :=
      exists_processed_factorization (Y := Y) (Z := Z) (μ := μ) (r := r)
        (fun u ↦ C.midPoly (C.topInputs i u)) hμ
        (fun u ↦ le_trans (zPolyMonomialSupport_le_polyMonomialSupport _)
          (C.polyMonomialSupport_midPoly_le hC_supp _))
        (fun z ↦ (hC_ric.2 i (Sum.inr z)).2)
        hsmall
    rw [← hprod_eq]
    have hprod_le := gammaMeasure_prod_le_sum_choose (k := k) (ℓ := ℓ) (μ := μ) Q R hQ_supp
    have hchoose_le : t.choose (min t k) ≤ ((2 * Fintype.card Z * r) / μ).choose k := by
      by_cases hkt : k ≤ t
      · rw [min_eq_right hkt]
        exact Nat.choose_le_choose k ht_le
      · have htk : t ≤ k := le_of_lt (Nat.lt_of_not_ge hkt)
        rw [min_eq_left htk, Nat.choose_self]
        exact Nat.choose_pos hk_le_M
    exact le_trans hprod_le (Nat.mul_le_mul_right _ hchoose_le)
  calc
    gammaMeasure k ℓ C.eval
      ≤ ∑ i : Fin C.topCount, gammaMeasure k ℓ (C.topPoly i) :=
        gammaMeasure_sum_le k ℓ Finset.univ C.topPoly
    _ ≤ ∑ _i : Fin C.topCount,
          ((2 * Fintype.card Z * r) / μ).choose k *
            ∑ j ∈ Finset.range (ℓ + k * μ + 1), (Fintype.card Z).choose j :=
        Finset.sum_le_sum fun i _ ↦ htop i
    _ = C.topCount * (((2 * Fintype.card Z * r) / μ).choose k *
          ∑ j ∈ Finset.range (ℓ + k * μ + 1), (Fintype.card Z).choose j) := by simp
    _ ≤ C.size * (((2 * Fintype.card Z * r) / μ).choose k *
          ∑ j ∈ Finset.range (ℓ + k * μ + 1), (Fintype.card Z).choose j) :=
        Nat.mul_le_mul_right _ C.topCount_le_size
    _ = C.size * ((2 * Fintype.card Z * r) / μ).choose k *
          ∑ j ∈ Finset.range (ℓ + k * μ + 1), (Fintype.card Z).choose j := by ring

/-- **Lemma 9 (Upper bound on `Γ_{k, ℓ}(C)`).** Let `k, r, ℓ, μ` be positive integers with
`ℓ + k μ < m / 2`, and let `C` be a syntactically multi-`r`-ic depth-four circuit of bottom
support `μ` and size `s`. Then
`Γ_{k, ℓ}(C) ≤ s · C(⌊2 m r / μ⌋, k) · C(m, ℓ + k μ) · (ℓ + k μ)`. -/
theorem lemma9_gammaMeasure_circuit_le [Finite Y] [Fintype Z] {k r ℓ μ : ℕ}
    (hk : 0 < k) (hr : 0 < r) (hℓ : 0 < ℓ) (hμ : 0 < μ)
    (hbound : 2 * (ℓ + k * μ) < Fintype.card Z)
    (C : DepthFourCircuit F (Y ⊕ Z))
    (hC_ric : C.IsMultiRic r) (hC_supp : C.HasBottomSupport μ) :
    gammaMeasure k ℓ C.eval ≤
      C.size * ((2 * Fintype.card Z * r) / μ).choose k *
        (Fintype.card Z).choose (ℓ + k * μ) * (ℓ + k * μ) := by
  have h1 := gammaMeasure_circuit_le_sum_choose (k := k) (r := r) (ℓ := ℓ) (μ := μ)
    hk hr hμ hbound C hC_ric hC_supp
  have h2 : ∑ i ∈ Finset.range (ℓ + k * μ + 1), (Fintype.card Z).choose i ≤
      (ℓ + k * μ) * (Fintype.card Z).choose (ℓ + k * μ) :=
    sum_choose_le_mul_choose (by nlinarith) hbound
  calc
    gammaMeasure k ℓ C.eval
      ≤ C.size * ((2 * Fintype.card Z * r) / μ).choose k *
          ((ℓ + k * μ) * (Fintype.card Z).choose (ℓ + k * μ)) :=
        le_trans h1 (Nat.mul_le_mul_left _ h2)
    _ = C.size * ((2 * Fintype.card Z * r) / μ).choose k *
          (Fintype.card Z).choose (ℓ + k * μ) * (ℓ + k * μ) := by ring

end UpperBoundLemmas

end Papers.lipics_stacs_2020_47
