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

public import Papers.lipics_stacs_2020_47.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Basic

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Explicit Multilinear Polynomial Families `f_{n, α, k}` and `P_{n, α, k}`

This module defines the variable partitions `Y`, `Z`, `X = Y ⊔ Z`, and `X̂ = X × Fin t`, together
with the explicit multilinear polynomial families `f_{n, α, k}` and `P_{n, α, k}` from Section 2
of Suryajith Chillara, *On Computing Multilinear Polynomials Using Multi-r-ic Depth Four Circuits*
(LIPIcs STACS 2020, `doi:10.4230/LIPIcs.STACS.2020.47`).

## Main definitions

* `YVar`, `ZVar`, `XVar`, `XHatVar`: finite variable types of sizes `k n²`, `2 α n k`,
  `k (n² + 2 α n)`, and `k (n² + 2 α n) t`.
* `gBlock`, `fPoly`: the base family `f_{n, α, k} = ∏_{i ∈ [k]} g_i(Y_i, Z_i)`.
* `linMap`, `pPoly`: the lifted family `P_{n, α, k} = f_{n, α, k} ∘ Lin_p`.
* `zMonom`, `fMonom`: explicit exponent vectors for monomials of `f_{n, α, k}` and its
  order-`k` `Y`-partial derivatives.

## Main results

* `fPoly_eq_sum_monomial`, `fMonom_injective`: canonical monomial expansion of `f_{n, α, k}`.
* `isMultilinearPoly_fPoly`, `totalDegree_fPoly`: `f_{n, α, k}` is multilinear of exact degree
  `k (2 α + 1)`.
* `isMultilinearPoly_pPoly`, `totalDegree_pPoly`: `P_{n, α, k}` is multilinear of exact degree
  `k (2 α + 1)`.
-/

public section

namespace Papers.lipics_stacs_2020_47

open MvPolynomial

/-- The `Y`-variable index set `{(i, a, b) | i ∈ [k], a, b ∈ [n]}` of cardinality `k · n²`. -/
abbrev YVar (n k : ℕ) : Type :=
  Fin k × Fin n × Fin n

/-- The `Z`-variable index set `{(i, side, a, c) | i ∈ [k], side ∈ {1, 2}, a ∈ [n], c ∈ [α]}`
of cardinality `2 · α · n · k`. Here `side = false` indexes `z^{(i, 1)}_{a, c}` and
`side = true` indexes `z^{(i, 2)}_{c + α, b}`. -/
abbrev ZVar (n α k : ℕ) : Type :=
  Fin k × Bool × Fin n × Fin α

/-- The base variable set `X = Y ⊔ Z` of cardinality `N₀ = k · (n² + 2 α n)`. -/
abbrev XVar (n α k : ℕ) : Type :=
  YVar n k ⊕ ZVar n α k

/-- The lifted variable set `X̂ = X × Fin t` of cardinality `N = N₀ · t`. -/
abbrev XHatVar (n α k t : ℕ) : Type :=
  XVar n α k × Fin t

theorem card_YVar (n k : ℕ) : Fintype.card (YVar n k) = k * n ^ 2 := by
  simp [YVar, sq]

theorem card_ZVar (n α k : ℕ) : Fintype.card (ZVar n α k) = 2 * α * n * k := by
  simp [ZVar]
  ring

theorem card_XVar (n α k : ℕ) : Fintype.card (XVar n α k) = k * (n ^ 2 + 2 * α * n) := by
  simp only [Fintype.card_sum, card_YVar, card_ZVar]
  ring

theorem card_XHatVar (n α k t : ℕ) :
    Fintype.card (XHatVar n α k t) = k * (n ^ 2 + 2 * α * n) * t := by
  simp only [Fintype.card_prod, card_XVar, Fintype.card_fin]

theorem card_XHatVar_eq_mul (n α k t : ℕ) :
    Fintype.card (XHatVar n α k t) = Fintype.card (XVar n α k) * t := by
  simp only [Fintype.card_prod, Fintype.card_fin]

/-- The `i`-th block polynomial
`g_i(Y_i, Z_i) = ∑_{a, b} y^{(i)}_{a, b} ∏_c z^{(i, 1)}_{a, c} z^{(i, 2)}_{c+α, b}`. -/
@[expose] noncomputable def gBlock (F : Type*) [CommSemiring F] (n α k : ℕ) (i : Fin k) :
    MvPolynomial (XVar n α k) F :=
  ∑ a : Fin n, ∑ b : Fin n,
    X (Sum.inl (i, a, b)) *
      ∏ c : Fin α, (X (Sum.inr (i, false, a, c)) * X (Sum.inr (i, true, b, c)))

/-- The base multilinear polynomial family `f_{n, α, k}(Y, Z) = ∏_{i ∈ [k]} g_i(Y_i, Z_i)`. -/
@[expose] noncomputable def fPoly (F : Type*) [CommSemiring F] (n α k : ℕ) :
    MvPolynomial (XVar n α k) F :=
  ∏ i : Fin k, gBlock F n α k i

/-- The linear substitution `Lin_p : F[X] →ₐ[F] F[X̂]` mapping `x_i ↦ ∑_{j ∈ [t]} x̂_{i, j}`. -/
@[expose] noncomputable def linMap (F : Type*) [CommSemiring F] (n α k t : ℕ) :
    MvPolynomial (XVar n α k) F →ₐ[F] MvPolynomial (XHatVar n α k t) F :=
  MvPolynomial.aeval fun x ↦ ∑ j : Fin t, X (x, j)

theorem linMap_X (F : Type*) [CommSemiring F] (n α k t : ℕ) (x : XVar n α k) :
    linMap F n α k t (X x) = ∑ j : Fin t, X (x, j) := by
  simp [linMap]

theorem linMap_monomial (F : Type*) [CommSemiring F] (n α k t : ℕ)
    (m : XVar n α k →₀ ℕ) (c : F) :
    linMap F n α k t (monomial m c) =
      C c * m.prod fun x e ↦ (∑ j : Fin t, (X (x, j) : MvPolynomial (XHatVar n α k t) F)) ^ e := by
  simp [linMap, MvPolynomial.aeval_monomial]

/-- The lifted explicit multilinear polynomial family `P_{n, α, k} = f_{n, α, k} ∘ Lin_p`. -/
@[expose] noncomputable def pPoly (F : Type*) [CommSemiring F] (n α k t : ℕ) :
    MvPolynomial (XHatVar n α k t) F :=
  linMap F n α k t (fPoly F n α k)

theorem pPoly_eq_linMap_fPoly (F : Type*) [CommSemiring F] (n α k t : ℕ) :
    pPoly F n α k t = linMap F n α k t (fPoly F n α k) := rfl

/-- The `Z`-monomial associated with `(a, b) : Fin k → Fin n × Fin n`, namely
`∏_{i ∈ [k]} ∏_{c ∈ [α]} z^{(i, 1)}_{a_i, c} z^{(i, 2)}_{c+α, b_i}`. -/
@[expose] noncomputable def zMonom (n α k : ℕ) (ab : Fin k → Fin n × Fin n) : ZVar n α k →₀ ℕ :=
  ∑ i : Fin k, ∑ c : Fin α,
    (Finsupp.single (i, false, (ab i).1, c) 1 + Finsupp.single (i, true, (ab i).2, c) 1)

private lemma monomialDegree_finset_sum {ι σ : Type*} (s : Finset ι) (g : ι → σ →₀ ℕ) :
    monomialDegree (∑ i ∈ s, g i) = ∑ i ∈ s, monomialDegree (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, monomialDegree_add, ih]

private lemma mapDomain_finset_sum {ι σ τ : Type*} (f : σ → τ) (s : Finset ι) (g : ι → σ →₀ ℕ) :
    (∑ i ∈ s, g i).mapDomain f = ∑ i ∈ s, (g i).mapDomain f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.mapDomain_add, ih]

theorem zMonom_apply (n α k : ℕ) (ab : Fin k → Fin n × Fin n) (z : ZVar n α k) :
    zMonom n α k ab z =
      match z with
      | (i, false, a, _) => if a = (ab i).1 then 1 else 0
      | (i, true, b, _) => if b = (ab i).2 then 1 else 0 := by
  rcases z with ⟨i₀, side, x, c₀⟩
  simp only [zMonom, Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply]
  cases side
  · have hfalse : ∀ (i : Fin k) (c : Fin α),
        (if (i, true, (ab i).2, c) = (i₀, false, x, c₀) then 1 else 0) = 0 := by
      intro i c; simp
    simp only [hfalse, add_zero]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single c₀]
      · by_cases hax : x = (ab i₀).1
        · simp [hax]
        · have hne : (i₀, false, (ab i₀).1, c₀) ≠ (i₀, false, x, c₀) := by
            intro h; exact hax (congrArg (fun t ↦ t.2.2.1) h).symm
          simp [hax, hne]
      · intro c _ hc
        have hne : (i₀, false, (ab i₀).1, c) ≠ (i₀, false, x, c₀) := by
          intro h; exact hc (congrArg (fun t ↦ t.2.2.2) h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ c₀) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hne : (i, false, (ab i).1, c) ≠ (i₀, false, x, c₀) := by
        intro h; exact hi (congrArg Prod.fst h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · have hfalse : ∀ (i : Fin k) (c : Fin α),
        (if (i, false, (ab i).1, c) = (i₀, true, x, c₀) then 1 else 0) = 0 := by
      intro i c; simp
    simp only [hfalse, zero_add]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single c₀]
      · by_cases hbx : x = (ab i₀).2
        · simp [hbx]
        · have hne : (i₀, true, (ab i₀).2, c₀) ≠ (i₀, true, x, c₀) := by
            intro h; exact hbx (congrArg (fun t ↦ t.2.2.1) h).symm
          simp [hbx, hne]
      · intro c _ hc
        have hne : (i₀, true, (ab i₀).2, c) ≠ (i₀, true, x, c₀) := by
          intro h; exact hc (congrArg (fun t ↦ t.2.2.2) h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ c₀) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hne : (i, true, (ab i).2, c) ≠ (i₀, true, x, c₀) := by
        intro h; exact hi (congrArg Prod.fst h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h

theorem isMultilinearMonom_zMonom (n α k : ℕ) (ab : Fin k → Fin n × Fin n) :
    isMultilinearMonom (zMonom n α k ab) := by
  intro z
  rw [zMonom_apply]
  rcases z with ⟨i, side, x, c⟩
  cases side <;> dsimp only <;> split_ifs <;> omega

theorem monomialDegree_zMonom (n α k : ℕ) (ab : Fin k → Fin n × Fin n) :
    monomialDegree (zMonom n α k ab) = 2 * α * k := by
  simp only [zMonom, monomialDegree_finset_sum, monomialDegree_add, monomialDegree_single]
  simp
  ring

theorem card_support_zMonom (n α k : ℕ) (ab : Fin k → Fin n × Fin n) :
    (zMonom n α k ab).support.card = 2 * α * k := by
  have := monomialDegree_eq_supportCard_of_isMultilinear (isMultilinearMonom_zMonom n α k ab)
  rw [monomialDegree_zMonom] at this
  exact this.symm

/-- The full `X`-monomial of a single summand of `f_{n, α, k}` indexed by
`ab : Fin k → Fin n × Fin n`. -/
@[expose] noncomputable def fMonom (n α k : ℕ) (ab : Fin k → Fin n × Fin n) : XVar n α k →₀ ℕ :=
  (∑ i : Fin k, Finsupp.single (Sum.inl (i, (ab i).1, (ab i).2)) 1) +
    (zMonom n α k ab).mapDomain Sum.inr

theorem fPoly_eq_sum_monomial (F : Type*) [CommSemiring F] (n α k : ℕ) :
    fPoly F n α k = ∑ ab : Fin k → Fin n × Fin n, monomial (fMonom n α k ab) (1 : F) := by
  classical
  simp only [fPoly, gBlock]
  have hprod_mon : ∀ {ι : Type} (s : Finset ι) (g : ι → XVar n α k →₀ ℕ),
      (∏ i ∈ s, monomial (g i) (1 : F)) = monomial (∑ i ∈ s, g i) (1 : F) := by
    intro ι s g
    induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, MvPolynomial.monomial_mul_monomial,
        mul_one]
  have hblock (i : Fin k) :
      (∑ a : Fin n, ∑ b : Fin n,
        (X (Sum.inl (i, a, b)) : MvPolynomial (XVar n α k) F) *
          ∏ c : Fin α, (X (Sum.inr (i, false, a, c)) * X (Sum.inr (i, true, b, c)))) =
      ∑ p : Fin n × Fin n,
        monomial (Finsupp.single (Sum.inl (i, p.1, p.2)) 1 +
          ∑ c : Fin α, (Finsupp.single (Sum.inr (i, false, p.1, c)) 1 +
            Finsupp.single (Sum.inr (i, true, p.2, c)) 1)) (1 : F) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hX (v : XVar n α k) : (X v : MvPolynomial (XVar n α k) F) =
        monomial (Finsupp.single v 1) 1 := rfl
    rw [hX]
    have hterm : ∀ c : Fin α,
        ((X (Sum.inr (i, false, a, c)) : MvPolynomial (XVar n α k) F) *
          X (Sum.inr (i, true, b, c))) =
        monomial (Finsupp.single (Sum.inr (i, false, a, c)) 1 +
          Finsupp.single (Sum.inr (i, true, b, c)) 1) (1 : F) := by
      intro c
      rw [hX, hX, MvPolynomial.monomial_mul_monomial, mul_one]
    simp_rw [hterm]
    rw [hprod_mon, MvPolynomial.monomial_mul_monomial, mul_one]
  simp_rw [hblock]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [hprod_mon]
  congr 1
  unfold fMonom
  rw [Finset.sum_add_distrib]
  congr 1
  have hz : (zMonom n α k ab).mapDomain (Sum.inr : ZVar n α k → XVar n α k) =
      ∑ i : Fin k, ∑ c : Fin α,
        (Finsupp.single (Sum.inr (i, false, (ab i).1, c) : XVar n α k) 1 +
          Finsupp.single (Sum.inr (i, true, (ab i).2, c) : XVar n α k) 1) := by
    rw [zMonom, mapDomain_finset_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mapDomain_finset_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  rw [hz]

theorem fMonom_apply_inl (n α k : ℕ) (ab : Fin k → Fin n × Fin n) (i : Fin k) (a b : Fin n) :
    fMonom n α k ab (Sum.inl (i, a, b)) = if (a, b) = ab i then 1 else 0 := by
  simp only [fMonom, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hmr : ((zMonom n α k ab).mapDomain (Sum.inr : ZVar n α k → XVar n α k))
      (Sum.inl (i, a, b)) = 0 := by
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨z, hz⟩; cases hz
  rw [hmr, add_zero, Finset.sum_eq_single i]
  · by_cases hEq : (a, b) = ab i
    · have h1 : (Sum.inl (i, (ab i).1, (ab i).2) : XVar n α k) = Sum.inl (i, a, b) := by
        rw [← hEq]
      simp [hEq, h1]
    · have h1 : (Sum.inl (i, (ab i).1, (ab i).2) : XVar n α k) ≠ Sum.inl (i, a, b) := by
        intro h
        have h2 := Sum.inl.inj h
        exact hEq (Prod.ext (congrArg (fun t ↦ t.2.1) h2).symm (congrArg (fun t ↦ t.2.2) h2).symm)
      simp [hEq, h1]
  · intro j _ hj
    have h1 : (Sum.inl (j, (ab j).1, (ab j).2) : XVar n α k) ≠ Sum.inl (i, a, b) := by
      intro h; exact hj (congrArg Prod.fst (Sum.inl.inj h))
    simp [h1]
  · intro hm; exact absurd (Finset.mem_univ i) hm

theorem fMonom_sub_ySum (n α k : ℕ) (ab : Fin k → Fin n × Fin n) :
    fMonom n α k ab - ∑ i : Fin k, Finsupp.single (Sum.inl (i, (ab i).1, (ab i).2)) 1 =
      (zMonom n α k ab).mapDomain (Sum.inr : ZVar n α k → XVar n α k) := by
  ext x
  simp only [fMonom, Finsupp.tsub_apply, Finsupp.add_apply]
  omega

theorem fMonom_injective (n α k : ℕ) : Function.Injective (fMonom n α k) := by
  intro ab₁ ab₂ h
  funext i
  have heq := DFunLike.congr_fun h (Sum.inl (i, (ab₁ i).1, (ab₁ i).2))
  simp only [fMonom, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply] at heq
  have hmr (ab : Fin k → Fin n × Fin n) :
      ((zMonom n α k ab).mapDomain Sum.inr) (Sum.inl (i, (ab₁ i).1, (ab₁ i).2)) = 0 := by
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨z, hz⟩
    cases hz
  rw [hmr ab₁, hmr ab₂, add_zero, add_zero] at heq
  have hlhs :
      (∑ j : Fin k,
        if Sum.inl (j, (ab₁ j).1, (ab₁ j).2) =
            (Sum.inl (i, (ab₁ i).1, (ab₁ i).2) : XVar n α k) then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have hne : (Sum.inl (j, (ab₁ j).1, (ab₁ j).2) : XVar n α k) ≠
          Sum.inl (i, (ab₁ i).1, (ab₁ i).2) := by
        intro h1; exact hj (congrArg Prod.fst (Sum.inl.inj h1))
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  rw [hlhs] at heq
  have hrhs :
      (∑ j : Fin k,
        if Sum.inl (j, (ab₂ j).1, (ab₂ j).2) =
            (Sum.inl (i, (ab₁ i).1, (ab₁ i).2) : XVar n α k) then 1 else 0) =
      if ab₂ i = ab₁ i then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases hpair : ab₂ i = ab₁ i
      · simp [hpair]
      · have hne : (Sum.inl (i, (ab₂ i).1, (ab₂ i).2) : XVar n α k) ≠
            Sum.inl (i, (ab₁ i).1, (ab₁ i).2) := by
          intro h1
          have h2 := Sum.inl.inj h1
          exact hpair (Prod.ext (congrArg (fun t ↦ t.2.1) h2) (congrArg (fun t ↦ t.2.2) h2))
        simp [hpair, hne]
    · intro j _ hj
      have hne : (Sum.inl (j, (ab₂ j).1, (ab₂ j).2) : XVar n α k) ≠
          Sum.inl (i, (ab₁ i).1, (ab₁ i).2) := by
        intro h1; exact hj (congrArg Prod.fst (Sum.inl.inj h1))
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  rw [hrhs] at heq
  by_contra hne
  have : ab₂ i ≠ ab₁ i := Ne.symm hne
  simp [this] at heq

theorem isMultilinearMonom_fMonom (n α k : ℕ) (ab : Fin k → Fin n × Fin n) :
    isMultilinearMonom (fMonom n α k ab) := by
  intro x
  cases x with
  | inl y =>
    rcases y with ⟨i₀, a₀, b₀⟩
    simp only [fMonom, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
    have hmr : ((zMonom n α k ab).mapDomain Sum.inr) (Sum.inl (i₀, a₀, b₀)) = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨z, hz⟩; cases hz
    rw [hmr, add_zero, Finset.sum_eq_single i₀]
    · split_ifs <;> omega
    · intro j _ hj
      have hne : (Sum.inl (j, (ab j).1, (ab j).2) : XVar n α k) ≠ Sum.inl (i₀, a₀, b₀) := by
        intro h1; exact hj (congrArg Prod.fst (Sum.inl.inj h1))
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ i₀) hm
  | inr z =>
    simp only [fMonom, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
    have hyl : (∑ i : Fin k,
        if (Sum.inl (i, (ab i).1, (ab i).2) : XVar n α k) = Sum.inr z then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ by simp
    rw [hyl, zero_add, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
    exact isMultilinearMonom_zMonom n α k ab z

theorem monomialDegree_fMonom (n α k : ℕ) (ab : Fin k → Fin n × Fin n) :
    monomialDegree (fMonom n α k ab) = k * (2 * α + 1) := by
  rw [fMonom, monomialDegree_add]
  have h1 : monomialDegree
      (∑ i : Fin k, Finsupp.single (Sum.inl (i, (ab i).1, (ab i).2) : XVar n α k) 1) = k := by
    rw [monomialDegree_finset_sum]
    simp
  have h2 : monomialDegree ((zMonom n α k ab).mapDomain (Sum.inr : ZVar n α k → XVar n α k)) =
      2 * α * k := by
    rw [monomialDegree_mapDomain]
    exact monomialDegree_zMonom n α k ab
  rw [h1, h2]
  ring

theorem isMultilinearPoly_fPoly (F : Type*) [CommSemiring F] (n α k : ℕ) :
    isMultilinearPoly (fPoly F n α k) := by
  rw [fPoly_eq_sum_monomial]
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
  obtain ⟨ab, _, hab⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [MvPolynomial.coeff_monomial] at hab
  by_cases hmeq : fMonom n α k ab = m
  · rw [← hmeq]
    exact isMultilinearMonom_fMonom n α k ab
  · exact absurd (by simp [hmeq]) hab

theorem totalDegree_fPoly {F : Type*} [CommSemiring F] [Nontrivial F]
    {n α k : ℕ} (hn : 0 < n) :
    (fPoly F n α k).totalDegree = k * (2 * α + 1) := by
  rw [fPoly_eq_sum_monomial, MvPolynomial.totalDegree]
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
    obtain ⟨ab, _, hab⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [MvPolynomial.coeff_monomial] at hab
    by_cases hmeq : fMonom n α k ab = m
    · rw [← hmeq]
      exact le_of_eq (monomialDegree_fMonom n α k ab)
    · exact absurd (by simp [hmeq]) hab
  · let ab₀ : Fin k → Fin n × Fin n := fun _ ↦ (⟨0, hn⟩, ⟨0, hn⟩)
    have hmem : fMonom n α k ab₀ ∈
        (∑ ab : Fin k → Fin n × Fin n, monomial (fMonom n α k ab) (1 : F)).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single ab₀]
      · simp [MvPolynomial.coeff_monomial]
      · intro ab _ hab
        rw [MvPolynomial.coeff_monomial]
        have hne : fMonom n α k ab ≠ fMonom n α k ab₀ :=
          fun h ↦ hab (fMonom_injective n α k h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ ab₀) h
    have hle := le_totalDegree_of_mem_support hmem
    exact (monomialDegree_fMonom n α k ab₀).symm.le.trans hle

theorem isMultilinearPoly_pPoly (F : Type*) [CommSemiring F] (n α k t : ℕ) :
    isMultilinearPoly (pPoly F n α k t) := by
  rw [pPoly, fPoly_eq_sum_monomial, map_sum]
  intro m hm
  classical
  have hmem := MvPolynomial.support_sum hm
  rw [Finset.mem_biUnion] at hmem
  rcases hmem with ⟨ab, _, hab⟩
  have hlin : linMap F n α k t (monomial (fMonom n α k ab) 1) =
      ∏ x ∈ (fMonom n α k ab).support,
        ∑ j : Fin t, (X (x, j) : MvPolynomial (XHatVar n α k t) F) := by
    simp only [linMap, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hle : fMonom n α k ab x ≤ 1 := isMultilinearMonom_fMonom n α k ab x
    have hpos : 1 ≤ fMonom n α k ab x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
    rw [le_antisymm hle hpos, pow_one]
  rw [hlin, Finset.prod_sum] at hab
  have hmem2 := MvPolynomial.support_sum hab
  rw [Finset.mem_biUnion] at hmem2
  rcases hmem2 with ⟨choice, _, hch⟩
  have hprod :
      (∏ x ∈ (fMonom n α k ab).support.attach,
        (X (x.1, choice x.1 x.2) : MvPolynomial (XHatVar n α k t) F)) =
      monomial (∑ x ∈ (fMonom n α k ab).support.attach,
        Finsupp.single (x.1, choice x.1 x.2) 1) (1 : F) := by
    have hX (v : XHatVar n α k t) : (X v : MvPolynomial (XHatVar n α k t) F) =
        monomial (Finsupp.single v 1) 1 := rfl
    simp_rw [hX]
    induction (fMonom n α k ab).support.attach using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul_monomial,
        mul_one]
  rw [hprod] at hch
  have hmeq : m = ∑ x ∈ (fMonom n α k ab).support.attach,
      Finsupp.single (x.1, choice x.1 x.2) 1 :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hch)
  rw [hmeq]
  rintro ⟨x₀, j₀⟩
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  by_cases hx₀ : x₀ ∈ (fMonom n α k ab).support
  · rw [Finset.sum_eq_single (⟨x₀, hx₀⟩ : {x // x ∈ (fMonom n α k ab).support})]
    · split_ifs <;> omega
    · intro y _ hy
      have hne : (y.1, choice y.1 y.2) ≠ (x₀, j₀) := fun h ↦ hy (Subtype.ext (congrArg Prod.fst h))
      simp [hne]
    · intro h; exact absurd (Finset.mem_attach _ ⟨x₀, hx₀⟩) h
  · have hz : (∑ x ∈ (fMonom n α k ab).support.attach,
        if (x.1, choice x.1 x.2) = (x₀, j₀) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hne : (x.1, choice x.1 x.2) ≠ (x₀, j₀) := by
        intro h
        have hfst : x.1 = x₀ := congrArg Prod.fst h
        exact hx₀ (hfst ▸ x.2)
      simp [hne]
    rw [hz]
    exact Nat.zero_le _

theorem totalDegree_pPoly {F : Type*} [CommSemiring F] [Nontrivial F]
    {n α k t : ℕ} (hn : 0 < n) (ht : 0 < t) :
    (pPoly F n α k t).totalDegree = k * (2 * α + 1) := by
  apply le_antisymm
  · rw [pPoly, fPoly_eq_sum_monomial, map_sum]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_le_iff]
    intro ab _
    have hlin : linMap F n α k t (monomial (fMonom n α k ab) 1) =
        ∏ x ∈ (fMonom n α k ab).support,
          ∑ j : Fin t, (X (x, j) : MvPolynomial (XHatVar n α k t) F) := by
      simp only [linMap, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hle : fMonom n α k ab x ≤ 1 := isMultilinearMonom_fMonom n α k ab x
      have hpos : 1 ≤ fMonom n α k ab x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
      rw [le_antisymm hle hpos, pow_one]
    rw [hlin]
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
    calc
      ∑ x ∈ (fMonom n α k ab).support,
          (∑ j : Fin t, (X (x, j) : MvPolynomial (XHatVar n α k t) F)).totalDegree
        ≤ ∑ _x ∈ (fMonom n α k ab).support, 1 := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
          rw [Finset.sup_le_iff]
          intro j _
          rw [MvPolynomial.totalDegree_X]
      _ = (fMonom n α k ab).support.card := by simp
      _ = monomialDegree (fMonom n α k ab) :=
          (monomialDegree_eq_supportCard_of_isMultilinear
            (isMultilinearMonom_fMonom n α k ab)).symm
      _ = k * (2 * α + 1) := monomialDegree_fMonom n α k ab
  · let π : XHatVar n α k t → Option (XVar n α k) :=
      fun p ↦ if p.2 = ⟨0, ht⟩ then some p.1 else none
    have hproj : DepthFourCircuit.projectAlgHom F π (pPoly F n α k t) = fPoly F n α k := by
      have hcomp :
          (DepthFourCircuit.projectAlgHom F π).comp (linMap F n α k t) =
            AlgHom.id F (MvPolynomial (XVar n α k) F) := by
        ext x
        simp only [AlgHom.comp_apply, linMap, MvPolynomial.aeval_X, map_sum,
          DepthFourCircuit.projectAlgHom_X, AlgHom.id_apply]
        rw [Finset.sum_eq_single (⟨0, ht⟩ : Fin t)]
        · simp [π]
        · intro j _ hj; simp [π, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      simpa [pPoly, AlgHom.comp_apply, AlgHom.id_apply] using
        DFunLike.congr_fun hcomp (fPoly F n α k)
    rw [← totalDegree_fPoly (F := F) (α := α) (k := k) hn, ← hproj]
    exact DepthFourCircuit.totalDegree_projectAlgHom_le π (pPoly F n α k t)

end Papers.lipics_stacs_2020_47
