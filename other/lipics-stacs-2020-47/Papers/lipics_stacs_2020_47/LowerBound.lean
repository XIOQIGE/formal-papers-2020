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
public import Papers.lipics_stacs_2020_47.Families
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound on `Γ_{k, ℓ}(f_{n, α, k})` (Section 3.2)

This module formalizes Section 3.2 of Suryajith Chillara, *On Computing Multilinear Polynomials
Using Multi-r-ic Depth Four Circuits* (LIPIcs STACS 2020, `doi:10.4230/LIPIcs.STACS.2020.47`):

* **Observation 1** (`observation1_pderiv_fPoly`): differentiating `f_{n, α, k}` along
  `y^{(1)}_{a₁, b₁} ⋯ y^{(k)}_{a_k, b_k}` yields the single multilinear `Z`-monomial
  `zMonom n α k (a, b)`.
* **Claim 11** (`claim11_monomialDist_pderiv_fPoly`): the monomial distance between the resulting
  `Z`-monomials equals `α` times the Hamming distance of the index vectors `(a, b)`.
* **Claims 13 & 14** (`claim13_card_shiftedBall`, `claim14_card_shiftedBall_inter_le`): exact
  size of each shifted multilinear ball `B_i` and upper bound on pairwise intersections
  `|B_i ∩ B_j|`.
* **Lemma 12** (`card_shiftedUnion_ge_min`, `lemma12_card_shiftedUnion_ge`, and
  `lemma12_counterexample_without_lambda_ge_one`): universal Chung–Erdős union lower bound,
  repaired Lemma 12 under the `λ ≥ 1` and `4 Δ (d - k) ≤ m` regime, and counterexample showing
  that the literal omission of `λ ≥ 1` violates the Singleton bound.
* **Lemma 15** (`lemma15_gammaMeasure_fPoly_ge_card`, `lemma15_gammaMeasure_fPoly_ge`):
  `Γ_{k, ℓ}(f_{n, α, k}) ≥ |M|`.
-/

public section

namespace Papers.lipics_stacs_2020_47

open MvPolynomial

/-! ### Observation 1: Order-`k` `Y`-Partial Derivatives of `f_{n, α, k}` -/

section Observation1

private lemma pderiv_monomial_of_apply_eq_zero {F σ : Type*} [CommSemiring F]
    {m : σ →₀ ℕ} {v : σ} (hv : m v = 0) :
    pderiv v (monomial m (1 : F)) = 0 := by
  classical
  ext e
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply]
  have hne : m ≠ e + Finsupp.single v 1 := by
    intro h
    have hv' := DFunLike.congr_fun h v
    simp [hv] at hv'
  simp [hne]

private lemma pderiv_monomial_of_apply_eq_one {F σ : Type*} [CommSemiring F]
    {m : σ →₀ ℕ} {v : σ} (hv : m v = 1) :
    pderiv v (monomial m (1 : F)) = monomial (m - Finsupp.single v 1) (1 : F) := by
  classical
  ext e
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  by_cases he : m - Finsupp.single v 1 = e
  · subst he
    have hadd : m - Finsupp.single v 1 + Finsupp.single v 1 = m := by
      ext w
      by_cases hw : w = v
      · subst hw; simp [hv]
      · simp [hw]
    simp [hadd, hv]
  · have hne : m ≠ e + Finsupp.single v 1 := by
      intro h
      apply he
      ext w
      have hw := DFunLike.congr_fun h w
      by_cases hEq : w = v
      · subst hEq; simp at hw; simp [hw]
      · rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hEq, Nat.sub_zero]
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hEq, add_zero] at hw
        exact hw
    simp [he, hne]

private lemma iteratedPDeriv_monomial_of_inj {F σ : Type*} [CommSemiring F] :
    ∀ {j : ℕ} (α : Fin j → σ), Function.Injective α →
      ∀ (m : σ →₀ ℕ), isMultilinearMonom m →
        MvPolynomial.iteratedPDeriv α (monomial m (1 : F)) =
          if ∀ i : Fin j, m (α i) = 1 then
            monomial (m - ∑ i : Fin j, Finsupp.single (α i) 1) (1 : F)
          else 0
  | 0, α, _, m, _ => by
    simp [MvPolynomial.iteratedPDeriv_zero]
  | j + 1, α, hinj, m, hml => by
    classical
    have hinj_tail : Function.Injective (Fin.tail α) :=
      hinj.comp (Fin.succ_injective j)
    rw [MvPolynomial.iteratedPDeriv_succ_apply,
      iteratedPDeriv_monomial_of_inj (Fin.tail α) hinj_tail m hml]
    by_cases htail : ∀ i : Fin j, m (Fin.tail α i) = 1
    · simp only [htail, implies_true, ↓reduceIte]
      let m' : σ →₀ ℕ := m - ∑ i : Fin j, Finsupp.single (Fin.tail α i) 1
      have hne_tail : ∀ i : Fin j, Fin.tail α i ≠ α 0 := fun i h ↦
        Fin.succ_ne_zero i (hinj h)
      have hm'_val : m' (α 0) = m (α 0) := by
        simp only [m', Finsupp.tsub_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
        have hz : (∑ i : Fin j, if Fin.tail α i = α 0 then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          simp [hne_tail i]
        rw [hz, Nat.sub_zero]
      have hall_iff : (∀ i : Fin (j + 1), m (α i) = 1) ↔ m (α 0) = 1 := by
        constructor
        · intro h; exact h 0
        · intro h0 i
          refine Fin.cases h0 (fun r ↦ htail r) i
      by_cases h0 : m (α 0) = 1
      · have hall : ∀ i : Fin (j + 1), m (α i) = 1 := hall_iff.mpr h0
        simp only [hall, implies_true, ↓reduceIte]
        rw [pderiv_monomial_of_apply_eq_one (by rw [hm'_val, h0])]
        refine congrArg (fun d ↦ monomial d (1 : F)) ?_
        rw [Fin.sum_univ_succ]
        ext w
        rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.add_apply]
        have htail_eq : (∑ i : Fin j, Finsupp.single (Fin.tail α i) 1) w =
            (∑ i : Fin j, Finsupp.single (α i.succ) 1) w := rfl
        omega
      · have hnot : ¬ ∀ i : Fin (j + 1), m (α i) = 1 := fun h ↦ h0 (h 0)
        have h0_eq : m (α 0) = 0 := by have := hml (α 0); omega
        simp only [hnot, ↓reduceIte]
        exact pderiv_monomial_of_apply_eq_zero (by rw [hm'_val, h0_eq])
    · have hnot : ¬ ∀ i : Fin (j + 1), m (α i) = 1 := fun h ↦ htail fun i ↦ h i.succ
      simp only [htail, hnot, ↓reduceIte, map_zero]

/-- The `k`-tuple of `Y`-variables `y^{(1)}_{a₁, b₁}, …, y^{(k)}_{a_k, b_k}` indexed by
`ab : Fin k → Fin n × Fin n`. -/
@[expose] def yTuple {n k : ℕ} (ab : Fin k → Fin n × Fin n) : Fin k → YVar n k :=
  fun i ↦ (i, (ab i).1, (ab i).2)

/-- **Observation 1.** For every `(a, b) ∈ [n]^{2k}`,
`∂^k f_{n, α, k} / (∂ y^{(1)}_{a₁, b₁} ⋯ ∂ y^{(k)}_{a_k, b_k})` is the multilinear
`Z`-monomial `∏_{i=1}^k ∏_{c=1}^α z^{(i, 1)}_{a_i, c} z^{(i, 2)}_{c+α, b_i}`. -/
theorem observation1_pderiv_fPoly (F : Type*) [CommSemiring F] (n α k : ℕ)
    (ab : Fin k → Fin n × Fin n) :
    pderivY F (yTuple ab) (fPoly F n α k) =
      rename (Sum.inr : ZVar n α k → XVar n α k) (monomial (zMonom n α k ab) (1 : F)) := by
  classical
  rw [fPoly_eq_sum_monomial, map_sum]
  have hinj : Function.Injective (Sum.inl ∘ yTuple ab : Fin k → XVar n α k) := by
    intro i j h
    exact congrArg Prod.fst (Sum.inl.inj h)
  have hterm : ∀ ab' : Fin k → Fin n × Fin n,
      pderivY F (yTuple ab) (monomial (fMonom n α k ab') (1 : F)) =
        if ab' = ab then
          rename (Sum.inr : ZVar n α k → XVar n α k) (monomial (zMonom n α k ab) (1 : F))
        else 0 := by
    intro ab'
    rw [pderivY_apply,
      iteratedPDeriv_monomial_of_inj _ hinj _ (isMultilinearMonom_fMonom n α k ab')]
    have hcond : (∀ i : Fin k, fMonom n α k ab' (Sum.inl (yTuple ab i)) = 1) ↔ ab' = ab := by
      constructor
      · intro h
        funext i
        have hi := h i
        simp only [yTuple, fMonom_apply_inl] at hi
        by_contra hne
        have hne' : ((ab i).1, (ab i).2) ≠ ab' i := fun heq ↦ hne heq.symm
        simp [hne'] at hi
      · intro hEq i
        subst hEq
        rw [yTuple, fMonom_apply_inl]
        simp
    simp only [Function.comp_def]
    by_cases hEq : ab' = ab
    · subst hEq
      have ht : ∀ i : Fin k, fMonom n α k ab' (Sum.inl (yTuple ab' i)) = 1 := hcond.mpr rfl
      simp only [ht, implies_true, ↓reduceIte, MvPolynomial.rename_monomial]
      refine congrArg (fun d ↦ monomial d (1 : F)) ?_
      simpa only [yTuple] using fMonom_sub_ySum n α k ab'
    · have hf : ¬ ∀ i : Fin k, fMonom n α k ab' (Sum.inl (yTuple ab i)) = 1 :=
        fun h ↦ hEq (hcond.mp h)
      simp only [hf, hEq, ↓reduceIte]
  rw [Finset.sum_congr rfl fun ab' _ ↦ hterm ab', Finset.sum_ite_eq']
  simp

theorem evalYZero_pderivY_fPoly (F : Type*) [CommSemiring F] (n α k : ℕ)
    (ab : Fin k → Fin n × Fin n) :
    evalYZero F (pderivY F (yTuple ab) (fPoly F n α k)) = monomial (zMonom n α k ab) (1 : F) := by
  rw [observation1_pderiv_fPoly, evalYZero_rename_inr]

end Observation1

/-! ### Claim 11: Monomial Distance Lower Bound -/

section Claim11

/-- Equivalence identifying `[n]^{2k}` with `Fin k → Fin n × Fin n` by splitting the first `k`
coordinates (`a`) and the last `k` coordinates (`b`). -/
@[expose] def pairEquiv (n k : ℕ) : (Fin (2 * k) → Fin n) ≃ (Fin k → Fin n × Fin n) where
  toFun v i := (v ⟨i.1, by omega⟩, v ⟨k + i.1, by omega⟩)
  invFun ab j :=
    if hj : j.1 < k then (ab ⟨j.1, hj⟩).1 else (ab ⟨j.1 - k, by omega⟩).2
  left_inv v := by
    funext j
    dsimp only
    by_cases hj : j.1 < k
    · simp [hj]
    · simp only [hj, ↓reduceDIte]
      congr 1
      ext
      dsimp only
      omega
  right_inv ab := by
    funext i
    ext <;> simp [i.2]

theorem hammingDist_eq_sum_pairEquiv (n k : ℕ) (v₁ v₂ : Fin (2 * k) → Fin n) :
    hammingDist v₁ v₂ =
      ∑ i : Fin k,
        ((if (pairEquiv n k v₁ i).1 ≠ (pairEquiv n k v₂ i).1 then 1 else 0) +
         (if (pairEquiv n k v₁ i).2 ≠ (pairEquiv n k v₂ i).2 then 1 else 0)) := by
  classical
  rw [hammingDist, Finset.card_filter]
  let e : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
    { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨k + i.1, by omega⟩)
      invFun := fun j ↦
        if hj : j.1 < k then Sum.inl ⟨j.1, hj⟩ else Sum.inr ⟨j.1 - k, by omega⟩
      left_inv := fun x ↦ by
        cases x with
        | inl i => simp [i.2]
        | inr i =>
          have hnot : ¬ k + i.1 < k := by omega
          simp [hnot]
      right_inv := fun j ↦ by
        by_cases hj : j.1 < k
        · simp [hj]
        · simp only [hj, ↓reduceDIte, Sum.elim_inr]
          ext
          dsimp only
          omega }
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl

/-- **Claim 11 (exact equality).** The monomial distance between the `Z`-monomials obtained by
differentiating `f_{n, α, k}` at `v₁` and `v₂` equals `α · hammingDist v₁ v₂`. -/
theorem monomialDist_zMonom_eq (n α k : ℕ) (v₁ v₂ : Fin (2 * k) → Fin n) :
    monomialDist (zMonom n α k (pairEquiv n k v₁)) (zMonom n α k (pairEquiv n k v₂)) =
      α * hammingDist v₁ v₂ := by
  classical
  let ab₁ := pairEquiv n k v₁
  let ab₂ := pairEquiv n k v₂
  rw [monomialDist_of_isMultilinear (isMultilinearMonom_zMonom n α k ab₁)
    (isMultilinearMonom_zMonom n α k ab₂)]
  have hsdiff (u₁ u₂ : Fin (2 * k) → Fin n) :
      ((zMonom n α k (pairEquiv n k u₁)).support \
        (zMonom n α k (pairEquiv n k u₂)).support).card =
      α * hammingDist u₁ u₂ := by
    let p₁ := pairEquiv n k u₁
    let p₂ := pairEquiv n k u₂
    have hcard :
        ((zMonom n α k p₁).support \ (zMonom n α k p₂).support).card =
        ∑ z : ZVar n α k,
          if z ∈ (zMonom n α k p₁).support ∧ z ∉ (zMonom n α k p₂).support then 1 else 0 := by
      rw [← Finset.card_filter]
      congr 1
      ext z
      simp [Finset.mem_sdiff]
    rw [hcard, hammingDist_eq_sum_pairEquiv, Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hside (side : Bool) :
        (∑ x : Fin n × Fin α,
          if (i, side, x.1, x.2) ∈ (zMonom n α k p₁).support ∧
              (i, side, x.1, x.2) ∉ (zMonom n α k p₂).support then 1 else 0) =
        α * (if (if side then (p₁ i).2 else (p₁ i).1) ≠
                (if side then (p₂ i).2 else (p₂ i).1) then 1 else 0) := by
      rw [Fintype.sum_prod_type]
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Finset.sum_eq_single (p₁ i).1]
        · have hmem (c : Fin α) :
              ((i, false, (p₁ i).1, c) ∈ (zMonom n α k p₁).support ∧
                (i, false, (p₁ i).1, c) ∉ (zMonom n α k p₂).support) ↔
              (p₁ i).1 ≠ (p₂ i).1 := by
            simp [Finsupp.mem_support_iff, zMonom_apply]
          simp_rw [hmem]
          by_cases hne : (p₁ i).1 ≠ (p₂ i).1 <;> simp [hne]
        · intro a _ ha
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          have hnot : (i, false, a, c) ∉ (zMonom n α k p₁).support := by
            simp [Finsupp.mem_support_iff, zMonom_apply, ha]
          simp [hnot]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single (p₁ i).2]
        · have hmem (c : Fin α) :
              ((i, true, (p₁ i).2, c) ∈ (zMonom n α k p₁).support ∧
                (i, true, (p₁ i).2, c) ∉ (zMonom n α k p₂).support) ↔
              (p₁ i).2 ≠ (p₂ i).2 := by
            simp [Finsupp.mem_support_iff, zMonom_apply]
          simp_rw [hmem]
          by_cases hne : (p₁ i).2 ≠ (p₂ i).2 <;> simp [hne]
        · intro b _ hb
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          have hnot : (i, true, b, c) ∉ (zMonom n α k p₁).support := by
            simp [Finsupp.mem_support_iff, zMonom_apply, hb]
          simp [hnot]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hside true, hside false]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  rw [hsdiff v₁ v₂, hsdiff v₂ v₁, hammingDist_comm v₂ v₁, min_self]

/-- **Claim 11.** If `hammingDist v₁ v₂ ≥ Δ₀`, then the monomial distance between the
corresponding order-`k` partial derivatives of `f_{n, α, k}` is at least `α · Δ₀`. -/
theorem claim11_monomialDist_pderiv_fPoly {n α k Δ₀ : ℕ} {v₁ v₂ : Fin (2 * k) → Fin n}
    (hdist : Δ₀ ≤ hammingDist v₁ v₂) :
    α * Δ₀ ≤
      monomialDist (zMonom n α k (pairEquiv n k v₁)) (zMonom n α k (pairEquiv n k v₂)) := by
  rw [monomialDist_zMonom_eq]
  exact Nat.mul_le_mul_left α hdist

end Claim11

/-! ### Claims 13 & 14, Lemma 12, and Lemma 15 -/

section ShiftedBallsAndLemma12

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The shifted multilinear ball `B(S, ℓ)` of subsets `T ⊆ Z` of size `#S + ℓ` containing `S`.
In bijection with multilinear monomials `m_S · m'` where `deg(m') = ℓ` and `m_S · m'` is
multilinear. -/
@[expose] def shiftedBall (S : Finset Z) (ℓ : ℕ) : Finset (Finset Z) :=
  Finset.univ.filter fun T ↦ S ⊆ T ∧ T.card = S.card + ℓ

/-- **Claim 13.** For every `S ⊆ Z` of cardinality `D`, `|B(S, ℓ)| = C(|Z| - D, ℓ)`. -/
theorem claim13_card_shiftedBall (S : Finset Z) (ℓ : ℕ) :
    (shiftedBall S ℓ).card = (Fintype.card Z - S.card).choose ℓ := by
  have hcard_compl : Sᶜ.card = Fintype.card Z - S.card := Finset.card_compl S
  rw [← hcard_compl, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun T _ ↦ T \ S) ?_ ?_ ?_
  · intro T hT
    simp only [shiftedBall, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro z hz
      rw [Finset.mem_sdiff] at hz
      exact Finset.mem_compl.mpr hz.2
    · rw [Finset.card_sdiff_of_subset hT.1, hT.2]
      omega
  · intro T₁ hT₁ T₂ hT₂ heq
    simp only [shiftedBall, Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
    rw [← Finset.union_sdiff_of_subset hT₁.1, ← Finset.union_sdiff_of_subset hT₂.1, heq]
  · intro U hU
    rw [Finset.mem_powersetCard] at hU
    have hdisj : Disjoint S U := by
      rw [Finset.disjoint_left]
      intro z hzS hzU
      exact Finset.mem_compl.mp (hU.1 hzU) hzS
    refine ⟨S ∪ U, ?_, ?_⟩
    · simp only [shiftedBall, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.subset_union_left, by rw [Finset.card_union_of_disjoint hdisj, hU.2]⟩
    · exact Finset.union_sdiff_cancel_left hdisj

/-- **Claim 14.** If `#S₁ = #S₂ = D`, `#(S₁ \ S₂) ≥ Δ`, `Δ ≤ ℓ`, and `D + ℓ ≤ |Z|`, then
`|B(S₁, ℓ) ∩ B(S₂, ℓ)| ≤ C(|Z| - D - Δ, ℓ - Δ)`. -/
theorem claim14_card_shiftedBall_inter_le {S₁ S₂ : Finset Z} {D ℓ Δ : ℕ}
    (h1 : S₁.card = D) (h2 : S₂.card = D) (hdist : Δ ≤ (S₁ \ S₂).card)
    (hΔℓ : Δ ≤ ℓ) (hDℓ : D + ℓ ≤ Fintype.card Z) :
    (shiftedBall S₁ ℓ ∩ shiftedBall S₂ ℓ).card ≤ (Fintype.card Z - D - Δ).choose (ℓ - Δ) := by
  let U := S₁ ∪ S₂
  have hU_ge : D + Δ ≤ U.card := by
    have hunion : S₁ ∪ S₂ = S₂ ∪ (S₁ \ S₂) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    have hdisj : Disjoint S₂ (S₁ \ S₂) := Finset.disjoint_sdiff
    have hUc : U.card = S₂.card + (S₁ \ S₂).card := by
      change (S₁ ∪ S₂).card = _
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    omega
  by_cases hU_le : U.card ≤ D + ℓ
  · have hbij : (shiftedBall S₁ ℓ ∩ shiftedBall S₂ ℓ).card =
        (Fintype.card Z - U.card).choose (D + ℓ - U.card) := by
      have hcard_compl : Uᶜ.card = Fintype.card Z - U.card := Finset.card_compl U
      rw [← hcard_compl, ← Finset.card_powersetCard]
      refine Finset.card_bij (fun T _ ↦ T \ U) ?_ ?_ ?_
      · intro T hT
        simp only [shiftedBall, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and] at hT
        have hUT : U ⊆ T := Finset.union_subset hT.1.1 hT.2.1
        rw [Finset.mem_powersetCard]
        refine ⟨fun z hz ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hz).2, ?_⟩
        rw [Finset.card_sdiff_of_subset hUT, hT.1.2, h1]
      · intro T₁ hT₁ T₂ hT₂ heq
        simp only [shiftedBall, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and] at hT₁ hT₂
        have h1' : U ⊆ T₁ := Finset.union_subset hT₁.1.1 hT₁.2.1
        have h2' : U ⊆ T₂ := Finset.union_subset hT₂.1.1 hT₂.2.1
        rw [← Finset.union_sdiff_of_subset h1', ← Finset.union_sdiff_of_subset h2', heq]
      · intro V hV
        rw [Finset.mem_powersetCard] at hV
        have hdisj : Disjoint U V := by
          rw [Finset.disjoint_left]
          intro z hzU hzV
          exact Finset.mem_compl.mp (hV.1 hzV) hzU
        refine ⟨U ∪ V, ?_, Finset.union_sdiff_cancel_left hdisj⟩
        simp only [shiftedBall, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcardT : (U ∪ V).card = D + ℓ := by
          rw [Finset.card_union_of_disjoint hdisj, hV.2]
          omega
        exact ⟨⟨Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left, by
            rw [h1, hcardT]⟩,
          ⟨Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left, by
            rw [h2, hcardT]⟩⟩
    rw [hbij]
    have hsym1 : (Fintype.card Z - U.card).choose (D + ℓ - U.card) =
        (Fintype.card Z - U.card).choose (Fintype.card Z - (D + ℓ)) := by
      have hsub : Fintype.card Z - U.card - (D + ℓ - U.card) = Fintype.card Z - (D + ℓ) := by omega
      rw [← hsub, Nat.choose_symm (by omega)]
    have hsym2 : (Fintype.card Z - D - Δ).choose (ℓ - Δ) =
        (Fintype.card Z - D - Δ).choose (Fintype.card Z - (D + ℓ)) := by
      have hsub : Fintype.card Z - D - Δ - (ℓ - Δ) = Fintype.card Z - (D + ℓ) := by omega
      rw [← hsub, Nat.choose_symm (by omega)]
    rw [hsym1, hsym2]
    exact Nat.choose_le_choose _ (by omega)
  · have hempty : shiftedBall S₁ ℓ ∩ shiftedBall S₂ ℓ = ∅ := by
      ext T
      simp only [shiftedBall, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨⟨hS1, hT1⟩, ⟨hS2, _⟩⟩
      have hUT : U ⊆ T := Finset.union_subset hS1 hS2
      have hcard := Finset.card_le_card hUT
      omega
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- Universal Chung–Erdős union lower bound on shifted multilinear balls (requiring no `λ ≥ 1`
condition):
`|⋃_{i ∈ P} B(S_i, ℓ)| ≥ (1/2) · min(|P|, ((|Z| - D) / ℓ)^Δ) · C(|Z| - D, ℓ)`. -/
theorem card_shiftedUnion_ge_min {ι : Type*}
    (P : Finset ι) (S : ι → Finset Z) {D ℓ Δ : ℕ}
    (hS : ∀ i ∈ P, (S i).card = D)
    (hdist : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Δ ≤ (S i \ S j).card)
    (hℓ_pos : 0 < ℓ) (hΔℓ : Δ ≤ ℓ) (hDℓ : D + ℓ ≤ Fintype.card Z) :
    (1 / 2 : ℝ) * min (P.card : ℝ) ((((Fintype.card Z - D : ℕ) : ℝ) / (ℓ : ℝ)) ^ Δ) *
        ((Fintype.card Z - D).choose ℓ : ℝ) ≤
      ((P.biUnion fun i ↦ shiftedBall (S i) ℓ).card : ℝ) := by
  classical
  let M := Fintype.card Z - D
  have hℓM : ℓ ≤ M := by omega
  have hM_pos : 0 < M := lt_of_lt_of_le hℓ_pos hℓM
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hℓ_posR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_pos
  have hsum_card : ∑ i ∈ P, ((shiftedBall (S i) ℓ).card : ℝ) =
      (P.card : ℝ) * (M.choose ℓ : ℝ) := by
    have hterm : ∀ i ∈ P, ((shiftedBall (S i) ℓ).card : ℝ) = (M.choose ℓ : ℝ) := by
      intro i hi
      rw [claim13_card_shiftedBall, hS i hi]
    rw [Finset.sum_congr rfl hterm]
    simp
  let c : ℝ := (P.card : ℝ) * ((ℓ : ℝ) / (M : ℝ)) ^ Δ
  have hc_nonneg : 0 ≤ c := by positivity
  have hinter : (∑ i ∈ P, ∑ j ∈ P.erase i,
      ((shiftedBall (S i) ℓ ∩ shiftedBall (S j) ℓ).card : ℝ)) ≤
      c * ∑ i ∈ P, ((shiftedBall (S i) ℓ).card : ℝ) := by
    have hratio : ((M - Δ).choose (ℓ - Δ) : ℝ) ≤
        ((ℓ : ℝ) / (M : ℝ)) ^ Δ * (M.choose ℓ : ℝ) := by
      have hcpos : (0 : ℝ) < (M.choose ℓ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hℓM)
      exact (div_le_iff₀ hcpos).mp (choose_sub_ratio_le_pow hΔℓ hℓM hM_pos)
    calc
      ∑ i ∈ P, ∑ j ∈ P.erase i, ((shiftedBall (S i) ℓ ∩ shiftedBall (S j) ℓ).card : ℝ)
        ≤ ∑ i ∈ P, ∑ _j ∈ P.erase i, ((M - Δ).choose (ℓ - Δ) : ℝ) := by
          refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
          have hjP : j ∈ P := Finset.mem_of_mem_erase hj
          have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          exact_mod_cast claim14_card_shiftedBall_inter_le (hS i hi) (hS j hjP)
            (hdist i hi j hjP hne) hΔℓ hDℓ
      _ = ∑ i ∈ P, (((P.erase i).card : ℝ) * ((M - Δ).choose (ℓ - Δ) : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ by simp
      _ ≤ ∑ _i ∈ P, ((P.card : ℝ) * ((M - Δ).choose (ℓ - Δ) : ℝ)) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast Finset.card_erase_le
      _ = (P.card : ℝ) * ((P.card : ℝ) * ((M - Δ).choose (ℓ - Δ) : ℝ)) := by simp
      _ ≤ (P.card : ℝ) * ((P.card : ℝ) * (((ℓ : ℝ) / (M : ℝ)) ^ Δ * (M.choose ℓ : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)
      _ = c * ∑ i ∈ P, ((shiftedBall (S i) ℓ).card : ℝ) := by
          rw [hsum_card]; simp only [c]; ring
  have hce := card_biUnion_ge_of_second_moment P (fun i ↦ shiftedBall (S i) ℓ) hc_nonneg hinter
  rw [hsum_card] at hce
  let R : ℝ := ((M : ℝ) / (ℓ : ℝ)) ^ Δ
  have hR_pos : 0 < R := by positivity
  have hc_eq : c = (P.card : ℝ) / R := by
    simp only [c, R]
    rw [div_pow, div_pow, div_div_eq_mul_div, mul_div_assoc]
  have hmin_le : (1 / 2 : ℝ) * min (P.card : ℝ) R ≤ (P.card : ℝ) / (1 + c) := by
    rw [hc_eq, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + (P.card : ℝ) / R)]
    have hm1 : min (P.card : ℝ) R ≤ (P.card : ℝ) := min_le_left _ _
    have hm2 : min (P.card : ℝ) R ≤ R := min_le_right _ _
    have hm3 : min (P.card : ℝ) R * ((P.card : ℝ) / R) ≤ (P.card : ℝ) := by
      have : min (P.card : ℝ) R * ((P.card : ℝ) / R) = (min (P.card : ℝ) R / R) * (P.card : ℝ) := by
        ring
      rw [this]
      have hdiv1 : min (P.card : ℝ) R / R ≤ 1 := (div_le_one hR_pos).mpr hm2
      nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
    linarith
  calc
    (1 / 2 : ℝ) * min (P.card : ℝ) R * (M.choose ℓ : ℝ)
      ≤ ((P.card : ℝ) / (1 + c)) * (M.choose ℓ : ℝ) :=
        mul_le_mul_of_nonneg_right hmin_le (Nat.cast_nonneg _)
    _ = ((P.card : ℝ) * (M.choose ℓ : ℝ)) / (1 + c) := by ring
    _ ≤ ((P.biUnion fun i ↦ shiftedBall (S i) ℓ).card : ℝ) := hce

/-- **Lemma 12 (Repaired with explicit `λ ≥ 1` and `4 Δ D ≤ m` conditions).**
Under `2 · (m / ℓ)^Δ ≤ |P|` (matching the `λ ≥ 1` hypothesis derived in the paper's proof) and
`4 Δ D ≤ m` (implied by `D² = o(m)` and `Δ² = o(m)`), we recover the exact constant `1/2`:
`|M| ≥ (1/2) · (m / ℓ)^Δ · C(m - D, ℓ)`. -/
theorem lemma12_card_shiftedUnion_ge {ι : Type*}
    (P : Finset ι) (S : ι → Finset Z) {D ℓ Δ : ℕ}
    (hS : ∀ i ∈ P, (S i).card = D)
    (hdist : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Δ ≤ (S i \ S j).card)
    (hℓ_pos : 0 < ℓ) (hΔℓ : Δ ≤ ℓ) (hDℓ : D + ℓ ≤ Fintype.card Z)
    (hlam : 2 * ((Fintype.card Z : ℝ) / (ℓ : ℝ)) ^ Δ ≤ (P.card : ℝ))
    (hsmall : 4 * Δ * D ≤ Fintype.card Z) :
    (1 / 2 : ℝ) * ((Fintype.card Z : ℝ) / (ℓ : ℝ)) ^ Δ *
        ((Fintype.card Z - D).choose ℓ : ℝ) ≤
      ((P.biUnion fun i ↦ shiftedBall (S i) ℓ).card : ℝ) := by
  classical
  let m := Fintype.card Z
  let M := m - D
  have hℓM : ℓ ≤ M := by omega
  have hM_pos : 0 < M := lt_of_lt_of_le hℓ_pos hℓM
  have hm_pos : 0 < m := by omega
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hℓ_posR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_pos
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  -- Using the exact Chung–Erdős bound `t / (1 + c)` where `c = t * (ℓ / M)^Δ ≥ 2`.
  have hsum_card : ∑ i ∈ P, ((shiftedBall (S i) ℓ).card : ℝ) =
      (P.card : ℝ) * (M.choose ℓ : ℝ) := by
    have hterm : ∀ i ∈ P, ((shiftedBall (S i) ℓ).card : ℝ) = (M.choose ℓ : ℝ) := by
      intro i hi; rw [claim13_card_shiftedBall, hS i hi]
    rw [Finset.sum_congr rfl hterm]; simp
  let c : ℝ := (P.card : ℝ) * ((ℓ : ℝ) / (M : ℝ)) ^ Δ
  have hc_ge_two : 2 ≤ c := by
    have hM_le_m : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    have hdiv_ge : (ℓ : ℝ) / (m : ℝ) ≤ (ℓ : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hℓ_posR) hM_posR hM_le_m
    have hpow_ge : ((ℓ : ℝ) / (m : ℝ)) ^ Δ ≤ ((ℓ : ℝ) / (M : ℝ)) ^ Δ :=
      pow_le_pow_left₀ (by positivity) hdiv_ge Δ
    have hmul : (P.card : ℝ) * ((ℓ : ℝ) / (m : ℝ)) ^ Δ ≤ c :=
      mul_le_mul_of_nonneg_left hpow_ge (Nat.cast_nonneg _)
    have h2 : 2 ≤ (P.card : ℝ) * ((ℓ : ℝ) / (m : ℝ)) ^ Δ := by
      have hpos : (0 : ℝ) < ((m : ℝ) / (ℓ : ℝ)) ^ Δ := by positivity
      have hinv : ((ℓ : ℝ) / (m : ℝ)) ^ Δ = (((m : ℝ) / (ℓ : ℝ)) ^ Δ)⁻¹ := by
        rw [← inv_pow, inv_div]
      rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hpos]
      linarith
    exact le_trans h2 hmul
  have hinter : (∑ i ∈ P, ∑ j ∈ P.erase i,
      ((shiftedBall (S i) ℓ ∩ shiftedBall (S j) ℓ).card : ℝ)) ≤
      c * ∑ i ∈ P, ((shiftedBall (S i) ℓ).card : ℝ) := by
    have hratio : ((M - Δ).choose (ℓ - Δ) : ℝ) ≤
        ((ℓ : ℝ) / (M : ℝ)) ^ Δ * (M.choose ℓ : ℝ) := by
      have hcpos : (0 : ℝ) < (M.choose ℓ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hℓM)
      exact (div_le_iff₀ hcpos).mp (choose_sub_ratio_le_pow hΔℓ hℓM hM_pos)
    calc
      ∑ i ∈ P, ∑ j ∈ P.erase i, ((shiftedBall (S i) ℓ ∩ shiftedBall (S j) ℓ).card : ℝ)
        ≤ ∑ i ∈ P, ∑ _j ∈ P.erase i, ((M - Δ).choose (ℓ - Δ) : ℝ) := by
          refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
          exact_mod_cast claim14_card_shiftedBall_inter_le (hS i hi)
            (hS j (Finset.mem_of_mem_erase hj))
            (hdist i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm) hΔℓ hDℓ
      _ = ∑ i ∈ P, (((P.erase i).card : ℝ) * ((M - Δ).choose (ℓ - Δ) : ℝ)) :=
          Finset.sum_congr rfl fun _ _ ↦ by simp
      _ ≤ ∑ _i ∈ P, ((P.card : ℝ) * ((M - Δ).choose (ℓ - Δ) : ℝ)) := by
          refine Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast Finset.card_erase_le
      _ = (P.card : ℝ) * ((P.card : ℝ) * ((M - Δ).choose (ℓ - Δ) : ℝ)) := by simp
      _ ≤ (P.card : ℝ) * ((P.card : ℝ) * (((ℓ : ℝ) / (M : ℝ)) ^ Δ * (M.choose ℓ : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)
      _ = c * ∑ i ∈ P, ((shiftedBall (S i) ℓ).card : ℝ) := by
          rw [hsum_card]; simp only [c]; ring
  have hce := card_biUnion_ge_of_second_moment P (fun i ↦ shiftedBall (S i) ℓ)
    (by linarith) hinter
  rw [hsum_card] at hce
  -- By Bernoulli's inequality, `(M / m)^Δ = (1 - D/m)^Δ ≥ 1 - Δ D / m ≥ 3/4`.
  have hbern : (3 / 4 : ℝ) ≤ ((M : ℝ) / (m : ℝ)) ^ Δ := by
    have hM_eq : (M : ℝ) / (m : ℝ) = 1 - (D : ℝ) / (m : ℝ) := by
      have hDm : D ≤ m := by omega
      rw [show (M : ℝ) = (m : ℝ) - (D : ℝ) by exact_mod_cast (rfl : M = m - D)]
      field_simp [ne_of_gt hm_posR]
    rw [hM_eq]
    have hDm_le_one : (D : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_posR).mpr (Nat.cast_le.mpr (by omega))
    have h1 := one_add_mul_le_pow (a := -((D : ℝ) / (m : ℝ))) (by linarith) Δ
    have h1' : 1 - (Δ : ℝ) * ((D : ℝ) / (m : ℝ)) ≤ (1 - (D : ℝ) / (m : ℝ)) ^ Δ := by
      have : (1 + -((D : ℝ) / (m : ℝ))) ^ Δ = (1 - (D : ℝ) / (m : ℝ)) ^ Δ := by ring
      linarith
    have h4 : 4 * (Δ : ℝ) * (D : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsmall
    have hfrac : (Δ : ℝ) * ((D : ℝ) / (m : ℝ)) ≤ 1 / 4 := by
      rw [mul_div_assoc', div_le_iff₀ hm_posR]
      linarith
    linarith
  have hratio_ge : (1 / 2 : ℝ) * ((m : ℝ) / (ℓ : ℝ)) ^ Δ ≤ (P.card : ℝ) / (1 + c) := by
    have h1c : 1 + c ≤ (3 / 2 : ℝ) * c := by linarith
    have hc_pos : 0 < c := by linarith
    have hP_pos : (0 : ℝ) < (P.card : ℝ) := by
      have : 0 < 2 * ((m : ℝ) / (ℓ : ℝ)) ^ Δ := by positivity
      linarith
    have hstep1 : (2 / 3 : ℝ) * ((M : ℝ) / (ℓ : ℝ)) ^ Δ ≤ (P.card : ℝ) / (1 + c) := by
      have heq : (P.card : ℝ) / ((3 / 2 : ℝ) * c) = (2 / 3 : ℝ) * ((M : ℝ) / (ℓ : ℝ)) ^ Δ := by
        simp only [c]
        rw [div_pow, div_pow]
        field_simp [ne_of_gt hP_pos, ne_of_gt hM_posR, ne_of_gt hℓ_posR]
      rw [← heq]
      exact div_le_div_of_nonneg_left (le_of_lt hP_pos) (by positivity) h1c
    have hstep2 : (1 / 2 : ℝ) * ((m : ℝ) / (ℓ : ℝ)) ^ Δ ≤
        (2 / 3 : ℝ) * ((M : ℝ) / (ℓ : ℝ)) ^ Δ := by
      have hsplit : ((M : ℝ) / (ℓ : ℝ)) ^ Δ =
          ((M : ℝ) / (m : ℝ)) ^ Δ * ((m : ℝ) / (ℓ : ℝ)) ^ Δ := by
        rw [← mul_pow]
        congr 1
        field_simp [ne_of_gt hm_posR, ne_of_gt hℓ_posR]
      rw [hsplit]
      have hpos : (0 : ℝ) ≤ ((m : ℝ) / (ℓ : ℝ)) ^ Δ := by positivity
      nlinarith
    exact le_trans hstep2 hstep1
  calc
    (1 / 2 : ℝ) * ((m : ℝ) / (ℓ : ℝ)) ^ Δ * (M.choose ℓ : ℝ)
      ≤ ((P.card : ℝ) / (1 + c)) * (M.choose ℓ : ℝ) :=
        mul_le_mul_of_nonneg_right hratio_ge (Nat.cast_nonneg _)
    _ = ((P.card : ℝ) * (M.choose ℓ : ℝ)) / (1 + c) := by ring
    _ ≤ ((P.biUnion fun i ↦ shiftedBall (S i) ℓ).card : ℝ) := hce

/-- Singleton bound on any packing `P ⊆ [n]^{2k}` of pairwise Hamming distance at least `Δ₀`:
`|P| ≤ n^{2k - Δ₀ + 1}`. Consequently, `|M| = |⋃_{x ∈ P} B_x| ≤ n^{2k - Δ₀ + 1} · C(m - D, ℓ)`. -/
theorem card_packing_le_singleton {n k Δ₀ : ℕ} (hΔ₀ : 1 ≤ Δ₀) (hΔk : Δ₀ ≤ 2 * k)
    (P : Finset (Fin (2 * k) → Fin n))
    (hdist : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Δ₀ ≤ hammingDist x y) :
    P.card ≤ n ^ (2 * k - Δ₀ + 1) := by
  let proj : (Fin (2 * k) → Fin n) → (Fin (2 * k - Δ₀ + 1) → Fin n) :=
    fun x i ↦ x ⟨i.1, by omega⟩
  have hinj : Set.InjOn proj (P : Set (Fin (2 * k) → Fin n)) := by
    intro x hx y hy hxy
    by_contra hne
    have hd : Δ₀ ≤ hammingDist x y := hdist x hx y hy hne
    have hsub : (Finset.univ.filter fun j : Fin (2 * k) ↦ x j ≠ y j) ⊆
        Finset.univ.filter fun j : Fin (2 * k) ↦ 2 * k - Δ₀ + 1 ≤ j.1 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hlt
      push Not at hlt
      have heq := congrFun hxy ⟨j.1, hlt⟩
      exact hj heq
    have hcard_le : hammingDist x y ≤ Δ₀ - 1 := by
      rw [hammingDist]
      calc
        (Finset.univ.filter fun j : Fin (2 * k) ↦ x j ≠ y j).card
          ≤ (Finset.univ.filter fun j : Fin (2 * k) ↦ 2 * k - Δ₀ + 1 ≤ j.1).card :=
            Finset.card_le_card hsub
        _ = Δ₀ - 1 := by
            have hbij : (Finset.univ.filter fun j : Fin (2 * k) ↦ 2 * k - Δ₀ + 1 ≤ j.1).card =
                (Finset.univ : Finset (Fin (Δ₀ - 1))).card := by
              refine Finset.card_bij
                (fun j hj ↦ ⟨j.1 - (2 * k - Δ₀ + 1), by
                  have h1 := (Finset.mem_filter.mp hj).2
                  have h2 := j.2
                  omega⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun j₁ hj₁ j₂ hj₂ heq ↦ by
                  have h1 := (Finset.mem_filter.mp hj₁).2
                  have h2 := (Finset.mem_filter.mp hj₂).2
                  have hv : j₁.1 - (2 * k - Δ₀ + 1) = j₂.1 - (2 * k - Δ₀ + 1) :=
                    congrArg Fin.val heq
                  ext; omega)
                (fun r _ ↦ ⟨⟨2 * k - Δ₀ + 1 + r.1, by omega⟩, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, by ext; simp⟩)
            rw [hbij, Finset.card_fin]
    omega
  calc
    P.card = (P.image proj).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin (2 * k - Δ₀ + 1) → Fin n)).card :=
        Finset.card_le_univ _
    _ = n ^ (2 * k - Δ₀ + 1) := by simp

/-- Counterexample showing that without the `λ ≥ 1` upper bound on `α` (derived in the proof of
Lemma 12 on lines 297–307 but omitted from the statement of Lemma 12), the literal inequality
`|M| ≥ (1/2) · (m / ℓ)^Δ · C(m - D, ℓ)` fails: for `m = 10`, `D = 2`, `ℓ = 1`, `Δ = 1`, and a
single set `S` (`t = 1`), `|M| = 8 < 40 = (1/2) · (10 / 1)^1 · C(8, 1)`. -/
theorem lemma12_counterexample_without_lambda_ge_one :
    let S : Fin 1 → Finset (Fin 10) := fun _ ↦ {0, 1}
    ((Finset.univ.biUnion fun i : Fin 1 ↦ shiftedBall (S i) 1).card : ℝ) <
      (1 / 2 : ℝ) * ((Fintype.card (Fin 10) : ℝ) / (1 : ℝ)) ^ 1 *
        ((Fintype.card (Fin 10) - 2).choose 1 : ℝ) := by
  intro S
  have hS0 : (S 0).card = 2 := by decide
  have hcard : (Finset.univ.biUnion fun i : Fin 1 ↦ shiftedBall (S i) 1).card = 8 := by
    have hunion : (Finset.univ.biUnion fun i : Fin 1 ↦ shiftedBall (S i) 1) =
        shiftedBall (S 0) 1 := by
      ext T
      simp
    rw [hunion, claim13_card_shiftedBall, hS0]
    decide
  rw [hcard]
  norm_num

end ShiftedBallsAndLemma12

section FinsetToMonomAndLemma15

/-- Convert a finite subset `T ⊆ Z` to its corresponding multilinear exponent vector. -/
@[expose] noncomputable def finsetToMonom {Z : Type*} (T : Finset Z) : Z →₀ ℕ :=
  ∑ z ∈ T, Finsupp.single z 1

theorem finsetToMonom_apply {Z : Type*} [DecidableEq Z] (T : Finset Z) (z : Z) :
    finsetToMonom T z = if z ∈ T then 1 else 0 := by
  simp only [finsetToMonom, Finsupp.finsetSum_apply, Finsupp.single_apply]
  by_cases hz : z ∈ T
  · simp only [hz, ↓reduceIte]
    rw [Finset.sum_eq_single z]
    · simp
    · intro w _ hw; simp [hw]
    · intro h; exact absurd hz h
  · simp only [hz, ↓reduceIte]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hne : w ≠ z := fun h ↦ hz (h ▸ hw)
    simp [hne]

theorem isMultilinearMonom_finsetToMonom {Z : Type*} (T : Finset Z) :
    isMultilinearMonom (finsetToMonom T) := by
  classical
  intro z
  rw [finsetToMonom_apply]
  split_ifs <;> omega

theorem finsetToMonom_injective {Z : Type*} : Function.Injective (finsetToMonom (Z := Z)) := by
  classical
  intro T₁ T₂ h
  ext z
  have hz := DFunLike.congr_fun h z
  rw [finsetToMonom_apply, finsetToMonom_apply] at hz
  by_cases h1 : z ∈ T₁ <;> by_cases h2 : z ∈ T₂ <;> simp [h1, h2] at hz ⊢

theorem monomialDegree_finsetToMonom {Z : Type*} (T : Finset Z) :
    monomialDegree (finsetToMonom T) = T.card := by
  classical
  rw [monomialDegree_eq_supportCard_of_isMultilinear (isMultilinearMonom_finsetToMonom T),
    monomialSupportCard_eq_card_support]
  congr 1
  ext z
  simp [Finsupp.mem_support_iff, finsetToMonom_apply]

theorem finsetToMonom_support_eq_of_isMultilinear {Z : Type*} {m : Z →₀ ℕ}
    (hm : isMultilinearMonom m) :
    finsetToMonom m.support = m := by
  classical
  ext z
  rw [finsetToMonom_apply]
  by_cases hz : z ∈ m.support
  · simp only [hz, ↓reduceIte]
    have hpos : 1 ≤ m z := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hz)
    exact (le_antisymm (hm z) hpos).symm
  · simp only [hz, ↓reduceIte]
    exact (Finsupp.notMem_support_iff.mp hz).symm

/-- **Lemma 15 (Part 1).** For any subset `P ⊆ [n]^{2k}` and `ℓ : ℕ`, the shifted multilinear
monomials `M = ⋃_{v ∈ P} B(supp(zMonom v), ℓ)` lie in `projShiftedSkewSpace F k ℓ f_{n, α, k}`
and are linearly independent, so `|M| ≤ Γ_{k, ℓ}(f_{n, α, k})`. -/
theorem lemma15_gammaMeasure_fPoly_ge_card {F : Type*} [Field F] (n α k ℓ : ℕ)
    (P : Finset (Fin (2 * k) → Fin n)) :
    (P.biUnion fun v ↦ shiftedBall (zMonom n α k (pairEquiv n k v)).support ℓ).card ≤
      gammaMeasure k ℓ (fPoly F n α k) := by
  classical
  let M_set : Finset (Finset (ZVar n α k)) :=
    P.biUnion fun v ↦ shiftedBall (zMonom n α k (pairEquiv n k v)).support ℓ
  have hmem : ∀ T ∈ M_set,
      monomial (finsetToMonom T) (1 : F) ∈ projShiftedSkewSpace F k ℓ (fPoly F n α k) := by
    intro T hT
    rcases Finset.mem_biUnion.mp hT with ⟨v, _, hvT⟩
    simp only [shiftedBall, Finset.mem_filter, Finset.mem_univ, true_and] at hvT
    let S := (zMonom n α k (pairEquiv n k v)).support
    let m' : ZVar n α k →₀ ℕ := finsetToMonom (T \ S)
    have hdeg_m' : monomialDegree m' ≤ ℓ := by
      rw [monomialDegree_finsetToMonom, Finset.card_sdiff_of_subset hvT.1, hvT.2]
      omega
    have hgen := mem_projShiftedSkewSpace_of_pderiv (F := F) (fPoly F n α k)
      (yTuple (pairEquiv n k v)) m' hdeg_m'
    rw [evalYZero_pderivY_fPoly, MvPolynomial.monomial_mul_monomial, one_mul] at hgen
    have hsum_eq : m' + zMonom n α k (pairEquiv n k v) = finsetToMonom T := by
      have hzS : zMonom n α k (pairEquiv n k v) = finsetToMonom S :=
        (finsetToMonom_support_eq_of_isMultilinear
          (isMultilinearMonom_zMonom n α k (pairEquiv n k v))).symm
      rw [hzS]
      ext z
      simp only [m', Finsupp.add_apply, finsetToMonom_apply, Finset.mem_sdiff]
      by_cases hzT : z ∈ T <;> by_cases hzS' : z ∈ S
      · simp [hzT, hzS']
      · simp [hzT, hzS']
      · exact absurd (hvT.1 hzS') hzT
      · simp [hzT, hzS']
    rw [hsum_eq, multProj_monomial_of_isMultilinear (isMultilinearMonom_finsetToMonom T)] at hgen
    exact hgen
  -- Construct a linearly independent family of size `M_set.card` inside `projShiftedSkewSpace`.
  let vec : M_set → projShiftedSkewSpace F k ℓ (fPoly F n α k) :=
    fun T ↦ ⟨monomial (finsetToMonom T.1) (1 : F), hmem T.1 T.2⟩
  have hli_amb : LinearIndependent F (fun T : M_set ↦ monomial (finsetToMonom T.1) (1 : F)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg T
    have hcoeff := congrArg (fun p : MvPolynomial (ZVar n α k) F ↦ p.coeff (finsetToMonom T.1)) hg
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum] at hcoeff
    rw [Finset.sum_eq_single T] at hcoeff
    · simpa [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] using hcoeff
    · intro T' _ hne
      have hm_ne : finsetToMonom T'.1 ≠ finsetToMonom T.1 :=
        fun h ↦ hne (Subtype.ext (finsetToMonom_injective h))
      simp [MvPolynomial.coeff_monomial, hm_ne]
    · intro h; exact absurd (Finset.mem_univ T) h
  have hli : LinearIndependent F vec := by
    refine LinearIndependent.of_comp (projShiftedSkewSpace F k ℓ (fPoly F n α k)).subtype ?_
    exact hli_amb
  have hcard_le := card_le_gammaMeasure_of_linearIndependent hli
  simpa [Fintype.card_coe] using hcard_le

/-- **Lemma 15 (Universal Chung–Erdős form).** For any positive `n, α, k, ℓ` and packing
`P ⊆ [n]^{2k}` of pairwise Hamming distance at least `Δ₀` with `α * Δ₀ ≤ ℓ` and
`2 * α * k + ℓ ≤ 2 * α * n * k`:
`Γ_{k, ℓ}(f_{n, α, k}) ≥ (1/2) · min(|P|, ((m - (d - k)) / ℓ)^{α Δ₀}) · C(m - (d - k), ℓ)`. -/
theorem lemma15_gammaMeasure_fPoly_ge_min {F : Type*} [Field F] {n α k ℓ Δ₀ : ℕ}
    (P : Finset (Fin (2 * k) → Fin n))
    (hdist : ∀ v₁ ∈ P, ∀ v₂ ∈ P, v₁ ≠ v₂ → Δ₀ ≤ hammingDist v₁ v₂)
    (hℓ_pos : 0 < ℓ) (hΔℓ : α * Δ₀ ≤ ℓ) (hDℓ : 2 * α * k + ℓ ≤ 2 * α * n * k) :
    (1 / 2 : ℝ) *
        min (P.card : ℝ) ((((2 * α * n * k - 2 * α * k : ℕ) : ℝ) / (ℓ : ℝ)) ^ (α * Δ₀)) *
        ((2 * α * n * k - 2 * α * k).choose ℓ : ℝ) ≤
      (gammaMeasure k ℓ (fPoly F n α k) : ℝ) := by
  have hcardZ : Fintype.card (ZVar n α k) = 2 * α * n * k := card_ZVar n α k
  have hS : ∀ v ∈ P, (zMonom n α k (pairEquiv n k v)).support.card = 2 * α * k :=
    fun v _ ↦ card_support_zMonom n α k (pairEquiv n k v)
  have hsdiff : ∀ v₁ ∈ P, ∀ v₂ ∈ P, v₁ ≠ v₂ →
      α * Δ₀ ≤
        ((zMonom n α k (pairEquiv n k v₁)).support \
          (zMonom n α k (pairEquiv n k v₂)).support).card := by
    intro v₁ hv₁ v₂ hv₂ hne
    have hmd := claim11_monomialDist_pderiv_fPoly (α := α) (hdist v₁ hv₁ v₂ hv₂ hne)
    rw [monomialDist_of_isMultilinear (isMultilinearMonom_zMonom n α k _)
      (isMultilinearMonom_zMonom n α k _)] at hmd
    exact le_trans hmd (min_le_left _ _)
  have h1 := card_shiftedUnion_ge_min P (fun v ↦ (zMonom n α k (pairEquiv n k v)).support)
    hS hsdiff hℓ_pos hΔℓ (by rw [hcardZ]; exact hDℓ)
  rw [hcardZ] at h1
  have h2 : ((P.biUnion fun v ↦
      shiftedBall (zMonom n α k (pairEquiv n k v)).support ℓ).card : ℝ) ≤
      (gammaMeasure k ℓ (fPoly F n α k) : ℝ) := by
    exact_mod_cast lemma15_gammaMeasure_fPoly_ge_card (F := F) n α k ℓ P
  exact le_trans h1 h2

/-- **Lemma 15 (Repaired exact paper form).** Under the `λ ≥ 1` and `4 Δ (d - k) ≤ m` conditions
of Lemma 12,
`Γ_{k, ℓ}(f_{n, α, k}) ≥ (1/2) · (m / ℓ)^{α Δ₀} · C(m - (d - k), ℓ)`. -/
theorem lemma15_gammaMeasure_fPoly_ge {F : Type*} [Field F] {n α k ℓ Δ₀ : ℕ}
    (P : Finset (Fin (2 * k) → Fin n))
    (hdist : ∀ v₁ ∈ P, ∀ v₂ ∈ P, v₁ ≠ v₂ → Δ₀ ≤ hammingDist v₁ v₂)
    (hℓ_pos : 0 < ℓ) (hΔℓ : α * Δ₀ ≤ ℓ) (hDℓ : 2 * α * k + ℓ ≤ 2 * α * n * k)
    (hlam : 2 * ((2 * α * n * k : ℝ) / (ℓ : ℝ)) ^ (α * Δ₀) ≤ (P.card : ℝ))
    (hsmall : 4 * (α * Δ₀) * (2 * α * k) ≤ 2 * α * n * k) :
    (1 / 2 : ℝ) * ((2 * α * n * k : ℝ) / (ℓ : ℝ)) ^ (α * Δ₀) *
        ((2 * α * n * k - 2 * α * k).choose ℓ : ℝ) ≤
      (gammaMeasure k ℓ (fPoly F n α k) : ℝ) := by
  have hcardZ : Fintype.card (ZVar n α k) = 2 * α * n * k := card_ZVar n α k
  have hS : ∀ v ∈ P, (zMonom n α k (pairEquiv n k v)).support.card = 2 * α * k :=
    fun v _ ↦ card_support_zMonom n α k (pairEquiv n k v)
  have hsdiff : ∀ v₁ ∈ P, ∀ v₂ ∈ P, v₁ ≠ v₂ →
      α * Δ₀ ≤
        ((zMonom n α k (pairEquiv n k v₁)).support \
          (zMonom n α k (pairEquiv n k v₂)).support).card := by
    intro v₁ hv₁ v₂ hv₂ hne
    have hmd := claim11_monomialDist_pderiv_fPoly (α := α) (hdist v₁ hv₁ v₂ hv₂ hne)
    rw [monomialDist_of_isMultilinear (isMultilinearMonom_zMonom n α k _)
      (isMultilinearMonom_zMonom n α k _)] at hmd
    exact le_trans hmd (min_le_left _ _)
  have h1 := lemma12_card_shiftedUnion_ge P (fun v ↦ (zMonom n α k (pairEquiv n k v)).support)
    hS hsdiff hℓ_pos hΔℓ (by rw [hcardZ]; exact hDℓ)
    (by rw [hcardZ]; simpa [Nat.cast_mul, mul_assoc] using hlam)
    (by rw [hcardZ]; exact hsmall)
  rw [hcardZ] at h1
  have h2 : ((P.biUnion fun v ↦
      shiftedBall (zMonom n α k (pairEquiv n k v)).support ℓ).card : ℝ) ≤
      (gammaMeasure k ℓ (fPoly F n α k) : ℝ) := by
    exact_mod_cast lemma15_gammaMeasure_fPoly_ge_card (F := F) n α k ℓ P
  have hcast : ((2 * α * n * k : ℕ) : ℝ) = (2 * α * n * k : ℝ) := by push_cast; rfl
  rw [hcast] at h1
  exact le_trans h1 h2

end FinsetToMonomAndLemma15

end Papers.lipics_stacs_2020_47
