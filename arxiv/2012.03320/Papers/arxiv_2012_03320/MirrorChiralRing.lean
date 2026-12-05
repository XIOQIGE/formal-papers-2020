module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Vladimir Belavin, Gleb
   Koshevoy, "Periods of the multiple Berglund–Hübsch–Krawitz mirrors", arXiv:2012.03320
   (arXiv:2012.03320v2), https://arxiv.org/abs/2012.03320, DOI:
   https://doi.org/10.1007/s11005-021-01439-5. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03320.ChiralRing

/-!
# Mirror Chiral Rings and $H$-Invariant Poincaré Duality

$H$-invariance of canonical dual Milnor exponents, dimension formulas for $H$-invariant weighted
Jacobian pieces, and Poincaré duality / chiral ring dimension formulas
$\dim_{\mathbb{C}} R_H(W) = 2 h_H + 2$ for five-variable Calabi–Yau loop, transpose-loop, chain,
and transpose-chain orbifolds with $H \le \mathrm{SL}(M)$, formalized from `arXiv:2012.03320v2`
(`revised_version.tex`, Section 3) under standard Lean axioms.

## Main declarations

- **Dual-exponent $H$-invariance**:
  - `loopDualExponent_invariant_iff`, `loopTranspose_loopDualExponent_invariant_iff`,
    `chainDualExponent_invariant_iff`, `chainTranspose_dualExponent_invariant_iff`.
- **Dimension formulas for $H$-invariant weighted Jacobian pieces**:
  - `finrank_invariantWeightedJacobianPiece_loop`,
    `finrank_invariantWeightedJacobianPiece_loopTranspose`,
    `finrank_invariantWeightedJacobianPiece_chain`,
    `finrank_invariantWeightedJacobianPiece_chainTranspose`.
- **Poincaré duality for five-variable $H$-invariant Calabi–Yau chiral rings**:
  - `finrank_invariantChiralRingSubmodule_loop`,
    `finrank_invariantChiralRingSubmodule_loopTranspose`,
    `finrank_invariantChiralRingSubmodule_chain`,
    `finrank_invariantChiralRingSubmodule_chainTranspose`.

## Source correspondence

Specification file: `revised_version.tex`, Section 3.

- Section 3 (`\label{cond-Loop}`, mirror chiral ring grading and Poincaré duality):
  `loopDualExponent_invariant_iff`, `loopTranspose_loopDualExponent_invariant_iff`,
  `chainDualExponent_invariant_iff`, `chainTranspose_dualExponent_invariant_iff`,
  `finrank_invariantWeightedJacobianPiece_*`, `finrank_invariantChiralRingSubmodule_*`.
-/

public section

namespace Papers.arxiv_2012_03320

open Matrix MvPolynomial

section MirrorChiralRing

private lemma sum_loopExponentMatrix_col {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℕ) (j : Fin n) :
    ∑ i : Fin n, loopExponentMatrix a i j = a j + 1 := by
  simp_rw [loopExponentMatrix_apply, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, (if i = j then a i else 0) = a j := by simp
  have h2 : ∑ i : Fin n, (if (i.1 + 1) % n = j.1 then (1 : ℕ) else 0) = 1 := by
    let p : Fin n := ⟨(j.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    have hp : (p.1 + 1) % n = j.1 := by
      have hj := j.2
      by_cases h0 : j.1 = 0
      · have hpv : p.1 = n - 1 := by
          change (j.1 + n - 1) % n = n - 1
          rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hpv, show n - 1 + 1 = n by omega, Nat.mod_self, h0]
      · have hpv : p.1 = j.1 - 1 := by
          change (j.1 + n - 1) % n = j.1 - 1
          have : j.1 + n - 1 = (j.1 - 1) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hpv, show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt hj]
    rw [Finset.sum_eq_single p]
    · simp [hp]
    · intro i _ hip
      have hne : (i.1 + 1) % n ≠ j.1 := by
        intro hi
        apply hip
        refine Fin.ext ?_
        have hi_lt := i.2
        by_cases hi_last : i.1 + 1 = n
        · have hj0 : j.1 = 0 := by rw [← hi, hi_last, Nat.mod_self]
          have hpv : p.1 = n - 1 := by
            change (j.1 + n - 1) % n = n - 1
            rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hj_eq : j.1 = i.1 + 1 := by
            rw [← hi, Nat.mod_eq_of_lt (by omega)]
          have hpv : p.1 = i.1 := by
            change (j.1 + n - 1) % n = i.1
            rw [hj_eq, show i.1 + 1 + n - 1 = i.1 + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hi_lt]
          exact hpv.symm
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ p))
  rw [h1, h2]

private lemma sum_loopExponentMatrix_row {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℕ) (i : Fin n) :
    ∑ j : Fin n, loopExponentMatrix a i j = a i + 1 := by
  simp_rw [loopExponentMatrix_apply, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin n, (if i = j then a i else 0) = a i := by simp
  have h2 : ∑ j : Fin n, (if (i.1 + 1) % n = j.1 then (1 : ℕ) else 0) = 1 := by
    let q : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
    rw [Finset.sum_eq_single q]
    · simp [q]
    · intro j _ hjq
      have hne : (i.1 + 1) % n ≠ j.1 := fun h ↦ hjq (Fin.ext h.symm)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ q))
  rw [h1, h2]

private lemma loopDualExponent_charSum_eq_neg {n : ℕ} {a : Fin n → ℕ}
    {M : Matrix (Fin n) (Fin n) ℕ} (hM : M.IsNonsingularExponent)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, M i j = a j + 1)
    {g : M.expSymmetryGroup} (hg : g ∈ slSymmetrySubgroup M)
    {μ : Fin n → ℕ} (hμ : ∀ i : Fin n, μ i < a i) :
    ∑ j : Fin n, loopDualExponent a μ j • M.expPhaseChar j g =
      -(∑ j : Fin n, μ j • M.expPhaseChar j g) := by
  have htotal : ∑ j : Fin n, (a j + 1) • M.expPhaseChar j g = 0 := by
    calc
      ∑ j : Fin n, (a j + 1) • M.expPhaseChar j g
          = ∑ j : Fin n, (∑ i : Fin n, M i j) • M.expPhaseChar j g :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hcol j]
      _ = ∑ j : Fin n, ∑ i : Fin n, M i j • M.expPhaseChar j g :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul ..
      _ = ∑ i : Fin n, ∑ j : Fin n, M i j • M.expPhaseChar j g := Finset.sum_comm
      _ = ∑ i : Fin n, (0 : AddCircle (1 : ℚ)) :=
        Finset.sum_congr rfl fun i _ ↦ hM.sum_mul_expPhaseChar i g
      _ = 0 := Finset.sum_const_zero
  have hsl : ∑ j : Fin n, (2 : ℕ) • M.expPhaseChar j g = 0 := by
    rw [← Finset.smul_sum, (mem_slSymmetrySubgroup_iff M g).mp hg, smul_zero]
  have hsum : ∑ j : Fin n, loopDualExponent a μ j • M.expPhaseChar j g +
      ∑ j : Fin n, μ j • M.expPhaseChar j g = 0 := by
    have hadd : ∑ j : Fin n, loopDualExponent a μ j • M.expPhaseChar j g +
        ∑ j : Fin n, μ j • M.expPhaseChar j g +
        ∑ j : Fin n, (2 : ℕ) • M.expPhaseChar j g =
        ∑ j : Fin n, (a j + 1) • M.expPhaseChar j g := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_nsmul, ← add_nsmul, loopDualExponent_apply]
      have hj := hμ j
      congr 1; omega
    rw [hsl, add_zero, htotal] at hadd
    exact hadd
  exact eq_neg_of_add_eq_zero_left hsum

private lemma chainDualExponent_charSum_add_two_eq_zero :
    ∀ {n : ℕ} {a μ : Fin n → ℕ} {χ : Fin n → AddCircle (1 : ℚ)},
      (∀ i, 2 ≤ a i) → IsChainMilnorExponent a μ →
      (∀ t (ht : t + 1 < n),
        a ⟨t, by omega⟩ • χ ⟨t, by omega⟩ + χ ⟨t + 1, ht⟩ = 0) →
      (∀ _ : 0 < n, a ⟨n - 1, by omega⟩ • χ ⟨n - 1, by omega⟩ = 0) →
      ∑ j : Fin n, (μ j + chainDualExponent a μ j + 2) • χ j = 0
  | 0, _, _, _, _, _, _, _ => by simp
  | 1, a, μ, χ, ha, hμ, _, hlast => by
    rw [Fin.sum_univ_one, chainDualExponent_one]
    have h0 := (isChainMilnorExponent_one a μ).mp hμ
    have hsum : μ 0 + (a 0 - 2 - μ 0) + 2 = a 0 := by omega
    rw [hsum]
    simpa using hlast (by omega)
  | n + 2, a, μ, χ, ha, hμ, hadj, hlast => by
    rw [isChainMilnorExponent_add_two] at hμ
    rw [chainDualExponent_add_two]
    by_cases h0 : μ 0 + 1 < a 0
    · simp only [h0, ↓reduceIte]
      have hterm : ∀ j : Fin (n + 2),
          (μ j + (if j = 0 then a 0 - 2 - μ 0 else a j - 1 - μ j) + 2) • χ j =
            a j • χ j + (if j = 0 then 0 else χ j) := fun j ↦ by
        by_cases hj : j = 0
        · subst hj; simp only [↓reduceIte, add_zero]; congr 1; omega
        · simp only [hj, ↓reduceIte]
          have hadd : μ j + (a j - 1 - μ j) + 2 = a j + 1 := by
            have := hμ.1 j; have := ha j; omega
          rw [hadd, add_nsmul, one_nsmul]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hsplit1 : ∑ j : Fin (n + 2), a j • χ j =
          (∑ t : Fin (n + 1), a t.castSucc • χ t.castSucc) +
            a (Fin.last (n + 1)) • χ (Fin.last (n + 1)) := Fin.sum_univ_castSucc _
      have hsplit2 : ∑ j : Fin (n + 2), (if j = 0 then (0 : AddCircle (1 : ℚ)) else χ j) =
          ∑ t : Fin (n + 1), χ t.succ := by
        rw [Fin.sum_univ_succ]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun t _ ↦ by simp [Fin.succ_ne_zero]
      rw [hsplit1, hsplit2, add_right_comm, ← Finset.sum_add_distrib]
      have hmid : ∑ t : Fin (n + 1), (a t.castSucc • χ t.castSucc + χ t.succ) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ hadj t.1 (by omega)
      have hend : a (Fin.last (n + 1)) • χ (Fin.last (n + 1)) = 0 := hlast (by omega)
      rw [hmid, hend, zero_add]
    · simp only [h0, ↓reduceIte]
      rcases hμ.2 with hlt | ⟨heq0, hμ1, htail⟩
      · exact False.elim (h0 hlt)
      · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hsucc0 : Fin.succ (0 : Fin (n + 1)) = (1 : Fin (n + 2)) := rfl
        rw [hsucc0, hμ1, zero_add, zero_add]
        have hc0 : (μ 0 + (a 0 - 1) + 2) • χ 0 + (2 : ℕ) • χ 1 = 0 := by
          have h2a : μ 0 + (a 0 - 1) + 2 = a 0 * 2 := by have := ha 0; omega
          rw [h2a, mul_nsmul, ← smul_add]
          have h01 := hadj 0 (by omega)
          change (2 : ℕ) • (a ⟨0, by omega⟩ • χ ⟨0, by omega⟩ + χ ⟨1, by omega⟩) = 0
          rw [h01, smul_zero]
        rw [← add_assoc, hc0, zero_add]
        exact chainDualExponent_charSum_add_two_eq_zero (fun i ↦ ha i.succ.succ) htail
          (fun t ht ↦ hadj (t + 2) (by omega))
          (fun hpos ↦ by
            have := hlast (by omega)
            simpa [show n + 2 - 1 = (n - 1) + 2 by omega] using this)

private lemma sum_chainExponentMatrix_row_lt {n : ℕ} (b : Fin n → ℕ)
    (χ : Fin n → AddCircle (1 : ℚ)) (t : ℕ) (ht : t + 1 < n) :
    ∑ j : Fin n, chainExponentMatrix b ⟨t, by omega⟩ j • χ j =
      b ⟨t, by omega⟩ • χ ⟨t, by omega⟩ + χ ⟨t + 1, ht⟩ := by
  simp_rw [chainExponentMatrix_apply, add_nsmul, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin n, (if (⟨t, by omega⟩ : Fin n) = j then b ⟨t, by omega⟩ else 0) • χ j =
      b ⟨t, by omega⟩ • χ ⟨t, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨t, by omega⟩]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have h2 : ∑ j : Fin n, (if t + 1 = j.1 then (1 : ℕ) else 0) • χ j = χ ⟨t + 1, ht⟩ := by
    rw [Finset.sum_eq_single ⟨t + 1, ht⟩]
    · simp
    · intro j _ hj
      have hne : t + 1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [h1, h2]

private lemma sum_chainExponentMatrix_row_last {n : ℕ} (hn : 0 < n) (b : Fin n → ℕ)
    (χ : Fin n → AddCircle (1 : ℚ)) :
    ∑ j : Fin n, chainExponentMatrix b ⟨n - 1, by omega⟩ j • χ j =
      b ⟨n - 1, by omega⟩ • χ ⟨n - 1, by omega⟩ := by
  rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
  · simp [chainExponentMatrix_apply]
  · intro j _ hj
    have h1 : (⟨n - 1, by omega⟩ : Fin n) ≠ j := hj.symm
    have h2 : n - 1 + 1 ≠ j.1 := by have := j.2; omega
    simp [chainExponentMatrix_apply, h1, h2]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma chainDualExponent_charSum_eq_neg {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i, 2 ≤ a i)
    {g : (chainExponentMatrix a).expSymmetryGroup}
    (hg : g ∈ slSymmetrySubgroup (chainExponentMatrix a))
    {μ : Fin n → ℕ} (hμ : IsChainMilnorExponent a μ) :
    ∑ j : Fin n, chainDualExponent a μ j • (chainExponentMatrix a).expPhaseChar j g =
      -(∑ j : Fin n, μ j • (chainExponentMatrix a).expPhaseChar j g) := by
  have hM : (chainExponentMatrix a).IsNonsingularExponent :=
    (isNonsingularExponent_chainExponentMatrix_iff a).mpr fun i ↦ by have := ha i; omega
  let χ : Fin n → AddCircle (1 : ℚ) := fun j ↦ (chainExponentMatrix a).expPhaseChar j g
  have hadj : ∀ t (ht : t + 1 < n),
      a ⟨t, by omega⟩ • χ ⟨t, by omega⟩ + χ ⟨t + 1, ht⟩ = 0 := fun t ht ↦ by
    rw [← sum_chainExponentMatrix_row_lt a χ t ht]
    exact hM.sum_mul_expPhaseChar ⟨t, by omega⟩ g
  have hlast : ∀ _ : 0 < n, a ⟨n - 1, by omega⟩ • χ ⟨n - 1, by omega⟩ = 0 := fun h0 ↦ by
    rw [← sum_chainExponentMatrix_row_last h0 a χ]
    exact hM.sum_mul_expPhaseChar ⟨n - 1, by omega⟩ g
  have htot := chainDualExponent_charSum_add_two_eq_zero (χ := χ) ha hμ hadj hlast
  have hsl : ∑ j : Fin n, (2 : ℕ) • χ j = 0 := by
    rw [← Finset.smul_sum, (mem_slSymmetrySubgroup_iff _ g).mp hg, smul_zero]
  simp_rw [add_nsmul, Finset.sum_add_distrib] at htot
  rw [hsl, add_zero] at htot
  exact eq_neg_of_add_eq_zero_right htot

/-- For any subgroup $H \le \mathrm{SL}(L(a))$ of a canonical loop matrix, `loopDualExponent`
preserves $H$-invariance of monomials. -/
theorem loopDualExponent_invariant_iff {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 2 ≤ a i) {H : AddSubgroup (loopExponentMatrix a).expSymmetryGroup}
    (hH : H ≤ slSymmetrySubgroup (loopExponentMatrix a)) {μ : Fin n → ℕ} (hμ : ∀ i, μ i < a i) :
    (∀ g ∈ H, expSymmetryPolyAut (loopExponentMatrix a) g
        (monomialProd ℂ (loopDualExponent a μ)) = monomialProd ℂ (loopDualExponent a μ)) ↔
      ∀ g ∈ H, expSymmetryPolyAut (loopExponentMatrix a) g (monomialProd ℂ μ) =
        monomialProd ℂ μ := by
  have hM := isNonsingularExponent_loopExponentMatrix hn ha
  refine forall₂_congr fun g hg ↦ ?_
  rw [expSymmetryPolyAut_monomialProd_eq_self_iff, expSymmetryPolyAut_monomialProd_eq_self_iff,
    loopDualExponent_charSum_eq_neg hM (sum_loopExponentMatrix_col hn a) (hH hg) hμ,
    neg_eq_zero]

/-- For any subgroup $H \le \mathrm{SL}(L(a)^{\mathsf{T}})$ of a transpose loop matrix,
`loopDualExponent` preserves $H$-invariance of monomials. -/
theorem loopTranspose_loopDualExponent_invariant_iff {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 2 ≤ a i) {H : AddSubgroup (loopExponentMatrix a)ᵀ.expSymmetryGroup}
    (hH : H ≤ slSymmetrySubgroup (loopExponentMatrix a)ᵀ) {μ : Fin n → ℕ} (hμ : ∀ i, μ i < a i) :
    (∀ g ∈ H, expSymmetryPolyAut (loopExponentMatrix a)ᵀ g
        (monomialProd ℂ (loopDualExponent a μ)) = monomialProd ℂ (loopDualExponent a μ)) ↔
      ∀ g ∈ H, expSymmetryPolyAut (loopExponentMatrix a)ᵀ g (monomialProd ℂ μ) =
        monomialProd ℂ μ := by
  have hM := (isNonsingularExponent_transpose_iff _).mpr
    (isNonsingularExponent_loopExponentMatrix hn ha)
  refine forall₂_congr fun g hg ↦ ?_
  rw [expSymmetryPolyAut_monomialProd_eq_self_iff, expSymmetryPolyAut_monomialProd_eq_self_iff,
    loopDualExponent_charSum_eq_neg hM (fun j ↦ by
      simpa only [transpose_apply] using sum_loopExponentMatrix_row hn a j) (hH hg) hμ,
    neg_eq_zero]

/-- For any subgroup $H \le \mathrm{SL}(C(a))$ of a canonical chain matrix, `chainDualExponent`
preserves $H$-invariance of monomials. -/
theorem chainDualExponent_invariant_iff {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i)
    {H : AddSubgroup (chainExponentMatrix a).expSymmetryGroup}
    (hH : H ≤ slSymmetrySubgroup (chainExponentMatrix a)) {μ : Fin n → ℕ}
    (hμ : IsChainMilnorExponent a μ) :
    (∀ g ∈ H, expSymmetryPolyAut (chainExponentMatrix a) g
        (monomialProd ℂ (chainDualExponent a μ)) = monomialProd ℂ (chainDualExponent a μ)) ↔
      ∀ g ∈ H, expSymmetryPolyAut (chainExponentMatrix a) g (monomialProd ℂ μ) =
        monomialProd ℂ μ := by
  refine forall₂_congr fun g hg ↦ ?_
  rw [expSymmetryPolyAut_monomialProd_eq_self_iff, expSymmetryPolyAut_monomialProd_eq_self_iff,
    chainDualExponent_charSum_eq_neg ha (hH hg) hμ, neg_eq_zero]

/-- For any subgroup $H \le \mathrm{SL}(C(a)^{\mathsf{T}})$ of a transpose chain matrix, the
reversed chain dual exponent `fun i ↦ chainDualExponent (a ∘ Fin.rev) (μ ∘ Fin.rev) i.rev`
preserves $H$-invariance of monomials. -/
theorem chainTranspose_dualExponent_invariant_iff {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i)
    {H : AddSubgroup (chainExponentMatrix a)ᵀ.expSymmetryGroup}
    (hH : H ≤ slSymmetrySubgroup (chainExponentMatrix a)ᵀ) {μ : Fin n → ℕ}
    (hμ : IsChainMilnorExponent (a ∘ Fin.rev) (μ ∘ Fin.rev)) :
    (∀ g ∈ H, expSymmetryPolyAut (chainExponentMatrix a)ᵀ g
        (monomialProd ℂ fun i ↦ chainDualExponent (a ∘ Fin.rev) (μ ∘ Fin.rev) i.rev) =
        monomialProd ℂ fun i ↦ chainDualExponent (a ∘ Fin.rev) (μ ∘ Fin.rev) i.rev) ↔
      ∀ g ∈ H, expSymmetryPolyAut (chainExponentMatrix a)ᵀ g (monomialProd ℂ μ) =
        monomialProd ℂ μ := by
  have hM : (chainExponentMatrix a)ᵀ.IsNonsingularExponent :=
    (isNonsingularExponent_transpose_iff _).mpr
      ((isNonsingularExponent_chainExponentMatrix_iff a).mpr fun i ↦ by have := ha i; omega)
  have ha_rev : ∀ i, 2 ≤ (a ∘ Fin.rev) i := fun i ↦ ha i.rev
  refine forall₂_congr fun g hg ↦ ?_
  rw [expSymmetryPolyAut_monomialProd_eq_self_iff, expSymmetryPolyAut_monomialProd_eq_self_iff]
  let χ : Fin n → AddCircle (1 : ℚ) := fun i ↦ (chainExponentMatrix a)ᵀ.expPhaseChar i.rev g
  have hrow_rev : ∀ i : Fin n,
      ∑ j : Fin n, chainExponentMatrix (a ∘ Fin.rev) i j • χ j = 0 := fun i ↦ by
    have hrow := hM.sum_mul_expPhaseChar i.rev g
    rw [← Equiv.sum_comp Fin.revPerm] at hrow
    have hentry : ∀ j : Fin n,
        (chainExponentMatrix a)ᵀ i.rev (Fin.revPerm j) =
          chainExponentMatrix (a ∘ Fin.rev) i j := fun j ↦ by
      have hr := congrFun (congrFun (reindex_revPerm_chainExponentMatrix_transpose a) i) j
      simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using hr
    simp_rw [hentry] at hrow
    exact hrow
  have hadj : ∀ t (ht : t + 1 < n),
      (a ∘ Fin.rev) ⟨t, by omega⟩ • χ ⟨t, by omega⟩ + χ ⟨t + 1, ht⟩ = 0 := fun t ht ↦ by
    rw [← sum_chainExponentMatrix_row_lt (a ∘ Fin.rev) χ t ht]
    exact hrow_rev ⟨t, by omega⟩
  have hlast : ∀ _ : 0 < n,
      (a ∘ Fin.rev) ⟨n - 1, by omega⟩ • χ ⟨n - 1, by omega⟩ = 0 := fun h0 ↦ by
    rw [← sum_chainExponentMatrix_row_last h0 (a ∘ Fin.rev) χ]
    exact hrow_rev ⟨n - 1, by omega⟩
  have htot := chainDualExponent_charSum_add_two_eq_zero (a := a ∘ Fin.rev) ha_rev hμ hadj hlast
  have hsl : ∑ j : Fin n, (2 : ℕ) • χ j = 0 := by
    rw [← Finset.smul_sum]
    have hsum_rev : ∑ j : Fin n, χ j = ∑ j : Fin n, (chainExponentMatrix a)ᵀ.expPhaseChar j g :=
      Equiv.sum_comp Fin.revPerm (fun j ↦ (chainExponentMatrix a)ᵀ.expPhaseChar j g)
    rw [hsum_rev, (mem_slSymmetrySubgroup_iff _ g).mp (hH hg), smul_zero]
  simp_rw [add_nsmul, Finset.sum_add_distrib] at htot
  rw [hsl, add_zero] at htot
  have hsum_lhs : ∑ j : Fin n, chainDualExponent (a ∘ Fin.rev) (μ ∘ Fin.rev) j.rev •
      (chainExponentMatrix a)ᵀ.expPhaseChar j g =
      ∑ j : Fin n, chainDualExponent (a ∘ Fin.rev) (μ ∘ Fin.rev) j • χ j := by
    rw [← Equiv.sum_comp Fin.revPerm]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [χ]
  have hsum_rhs : ∑ j : Fin n, μ j • (chainExponentMatrix a)ᵀ.expPhaseChar j g =
      ∑ j : Fin n, (μ ∘ Fin.rev) j • χ j := by
    rw [← Equiv.sum_comp Fin.revPerm]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [χ]
  rw [hsum_lhs, hsum_rhs, eq_neg_of_add_eq_zero_right htot, neg_eq_zero]

private lemma finrank_invariantWeightedJacobianPiece_eq_card_of_monomialBasis {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℕ} (hM : M.IsNonsingularExponent)
    (H : AddSubgroup M.expSymmetryGroup) {k : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly ℂ M).IsWeightedHomogeneous k D) {P : (Fin n → ℕ) → Prop}
    (B : Module.Basis { μ : Fin n → ℕ // P μ } ℂ (MilnorAlgebra (invertiblePoly ℂ M)))
    (hB : ∀ μ : { μ : Fin n → ℕ // P μ },
      B μ = mkMilnor (invertiblePoly ℂ M) (∏ i : Fin n, X i ^ μ.1 i))
    {m : ℕ} {S : Finset (Fin n → ℕ)}
    (hS : ∀ μ, μ ∈ S ↔ P μ ∧ ∑ i, k i * μ i = m) :
    Module.finrank ℂ (invariantWeightedJacobianPiece hM H k m) =
      (invariantExponents M H S).card := by
  rw [finrank_invariantWeightedJacobianPiece_of_monomialBasis hM H hW B hB m]
  let e : { μ : Fin n → ℕ // P μ ∧ ∑ i, k i * μ i = m ∧
        ∀ g ∈ H, expSymmetryPolyAut M g (monomialProd ℂ μ) = monomialProd ℂ μ } ≃
      invariantExponents M H S :=
    Equiv.subtypeEquivRight fun μ ↦ by
      rw [mem_invariantExponents_iff, hS, and_assoc]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Dimension formula for the $H$-invariant weighted Jacobian piece of a loop polynomial. -/
theorem finrank_invariantWeightedJacobianPiece_loop {n : ℕ} (hn : 2 ≤ n) {a k : Fin n → ℕ}
    (ha : ∀ i, 2 ≤ a i) (H : AddSubgroup (loopExponentMatrix a).expSymmetryGroup) {D : ℕ}
    (hW : (invertiblePoly ℂ (loopExponentMatrix a)).IsWeightedHomogeneous k D) (m : ℕ) :
    Module.finrank ℂ
        (invariantWeightedJacobianPiece (isNonsingularExponent_loopExponentMatrix hn ha) H k m) =
      (invariantExponents (loopExponentMatrix a) H (loopChiralExponents a k m)).card :=
  finrank_invariantWeightedJacobianPiece_eq_card_of_monomialBasis _ H hW
    (loopMilnorBasis hn ha) (loopMilnorBasis_apply hn ha)
    (fun μ ↦ mem_loopChiralExponents_iff a k m μ)

/-- Dimension formula for the $H$-invariant weighted Jacobian piece of a transpose loop
polynomial. -/
theorem finrank_invariantWeightedJacobianPiece_loopTranspose {n : ℕ} (hn : 2 ≤ n)
    {a k : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i)
    (H : AddSubgroup (loopExponentMatrix a)ᵀ.expSymmetryGroup) {D : ℕ}
    (hW : (invertiblePoly ℂ (loopExponentMatrix a)ᵀ).IsWeightedHomogeneous k D) (m : ℕ) :
    Module.finrank ℂ
        (invariantWeightedJacobianPiece
          ((isNonsingularExponent_transpose_iff _).mpr
            (isNonsingularExponent_loopExponentMatrix hn ha)) H k m) =
      (invariantExponents (loopExponentMatrix a)ᵀ H (loopChiralExponents a k m)).card :=
  finrank_invariantWeightedJacobianPiece_eq_card_of_monomialBasis _ H hW
    (loopTransposeMilnorBasis hn ha) (loopTransposeMilnorBasis_apply hn ha)
    (fun μ ↦ mem_loopChiralExponents_iff a k m μ)

/-- Dimension formula for the $H$-invariant weighted Jacobian piece of a chain polynomial. -/
theorem finrank_invariantWeightedJacobianPiece_chain {n : ℕ} {a k : Fin n → ℕ}
    (ha : ∀ i, 2 ≤ a i) (H : AddSubgroup (chainExponentMatrix a).expSymmetryGroup) {D : ℕ}
    (hW : (invertiblePoly ℂ (chainExponentMatrix a)).IsWeightedHomogeneous k D) (m : ℕ) :
    Module.finrank ℂ
        (invariantWeightedJacobianPiece
          ((isNonsingularExponent_chainExponentMatrix_iff a).mpr fun i ↦ by have := ha i; omega)
          H k m) =
      (invariantExponents (chainExponentMatrix a) H (chainChiralExponents a k m)).card :=
  have haC : ∀ i, (a i : ℂ) ≠ 0 := fun i ↦ Nat.cast_ne_zero.mpr (by have := ha i; omega)
  finrank_invariantWeightedJacobianPiece_eq_card_of_monomialBasis _ H hW
    (chainMilnorBasis ha haC) (chainMilnorBasis_apply ha haC)
    (fun μ ↦ mem_chainChiralExponents_iff a k m μ)

/-- Dimension formula for the $H$-invariant weighted Jacobian piece of a transpose chain
polynomial. -/
theorem finrank_invariantWeightedJacobianPiece_chainTranspose {n : ℕ} {a k : Fin n → ℕ}
    (ha : ∀ i, 2 ≤ a i) (H : AddSubgroup (chainExponentMatrix a)ᵀ.expSymmetryGroup) {D : ℕ}
    (hW : (invertiblePoly ℂ (chainExponentMatrix a)ᵀ).IsWeightedHomogeneous k D) (m : ℕ) :
    Module.finrank ℂ
        (invariantWeightedJacobianPiece
          ((isNonsingularExponent_transpose_iff _).mpr
            ((isNonsingularExponent_chainExponentMatrix_iff a).mpr
              fun i ↦ by have := ha i; omega)) H k m) =
      (invariantExponents (chainExponentMatrix a)ᵀ H
        (chainTransposeChiralExponents a k m)).card :=
  have haC : ∀ i, (a i : ℂ) ≠ 0 := fun i ↦ Nat.cast_ne_zero.mpr (by have := ha i; omega)
  finrank_invariantWeightedJacobianPiece_eq_card_of_monomialBasis _ H hW
    (chainTransposeMilnorBasis ha haC) (chainTransposeMilnorBasis_apply ha haC)
    (fun μ ↦ mem_chainTransposeChiralExponents_iff a k m μ)

private lemma zero_invariant_all {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (H : AddSubgroup M.expSymmetryGroup) :
    ∀ g ∈ H, expSymmetryPolyAut M g (monomialProd ℂ (0 : Fin n → ℕ)) =
      monomialProd ℂ (0 : Fin n → ℕ) := by
  intro g _
  rw [expSymmetryPolyAut_monomialProd_eq_self_iff]
  simp

private lemma isWeightedHomogeneous_invertiblePoly_reindex_revPerm {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℕ} {k : Fin n → ℕ} {d : ℕ}
    (hW : (invertiblePoly ℂ M).IsWeightedHomogeneous k d) :
    (invertiblePoly ℂ (M.reindex Fin.revPerm Fin.revPerm)).IsWeightedHomogeneous
      (k ∘ Fin.rev) d := by
  rw [invertiblePoly_reindex]
  intro u hu
  obtain ⟨v, rfl, hv⟩ := coeff_rename_ne_zero Fin.revPerm _ u hu
  rw [← hW hv, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp; ring)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma finrank_invariantChiralRingSubmodule_fin5_of_duality
    {M : Matrix (Fin 5) (Fin 5) ℕ} (hM : M.IsNonsingularExponent)
    {H : AddSubgroup M.expSymmetryGroup} {k : Fin 5 → ℕ} {d : ℕ}
    (hk : ∀ i, 0 < k i) (hd : d = ∑ i : Fin 5, k i)
    (hW : (invertiblePoly ℂ M).IsWeightedHomogeneous k d)
    {P : (Fin 5 → ℕ) → Prop} (S : ℕ → Finset (Fin 5 → ℕ))
    (hfin : ∀ m, Module.finrank ℂ (invariantWeightedJacobianPiece hM H k m) =
      (invariantExponents M H (S m)).card)
    (hS : ∀ m μ, μ ∈ S m ↔ P μ ∧ ∑ i, k i * μ i = m) (hP0 : P 0)
    (dual : (Fin 5 → ℕ) → (Fin 5 → ℕ))
    (hdual_P : ∀ {μ}, P μ → P (dual μ))
    (hdual_inv : ∀ {μ}, P μ → dual (dual μ) = μ)
    (hdual_wt : ∀ {μ}, P μ →
      ∑ i : Fin 5, k i * μ i + ∑ i : Fin 5, k i * dual μ i + 2 * ∑ i : Fin 5, k i = 5 * d)
    (hdual_H : ∀ {μ}, P μ →
      ((∀ g ∈ H, expSymmetryPolyAut M g (monomialProd ℂ (dual μ)) =
          monomialProd ℂ (dual μ)) ↔
        ∀ g ∈ H, expSymmetryPolyAut M g (monomialProd ℂ μ) = monomialProd ℂ μ)) :
    Module.finrank ℂ (invariantChiralRingSubmodule hM H k d) =
      2 * Module.finrank ℂ (invariantWeightedJacobianPiece hM H k d) + 2 ∧
      Module.finrank ℂ (invariantWeightedJacobianPiece hM H k 0) = 1 ∧
      Module.finrank ℂ (invariantWeightedJacobianPiece hM H k (3 * d)) = 1 ∧
      Module.finrank ℂ (invariantWeightedJacobianPiece hM H k (2 * d)) =
        Module.finrank ℂ (invariantWeightedJacobianPiece hM H k d) := by
  have hd_pos : 0 < d := by rw [hd]; exact Finset.sum_pos (fun i _ ↦ hk i) Finset.univ_nonempty
  have hsym : ∀ m, m + 2 * ∑ i : Fin 5, k i ≤ 5 * d →
      Module.finrank ℂ (invariantWeightedJacobianPiece hM H k (5 * d - 2 * ∑ i : Fin 5, k i - m)) =
        Module.finrank ℂ (invariantWeightedJacobianPiece hM H k m) := by
    intro m hm
    rw [hfin, hfin]
    refine Finset.card_bij (fun μ _ ↦ dual μ) ?_ ?_ ?_
    · intro μ hμ
      rw [mem_invariantExponents_iff, hS] at hμ ⊢
      have hs := hdual_wt hμ.1.1
      exact ⟨⟨hdual_P hμ.1.1, by omega⟩, (hdual_H hμ.1.1).mpr hμ.2⟩
    · intro μ₁ hμ₁ μ₂ hμ₂ h
      rw [mem_invariantExponents_iff, hS] at hμ₁ hμ₂
      have := congrArg dual h
      rwa [hdual_inv hμ₁.1.1, hdual_inv hμ₂.1.1] at this
    · intro ν hν
      rw [mem_invariantExponents_iff, hS] at hν
      refine ⟨dual ν, ?_, hdual_inv hν.1.1⟩
      rw [mem_invariantExponents_iff, hS]
      have hs := hdual_wt hν.1.1
      exact ⟨⟨hdual_P hν.1.1, by omega⟩, (hdual_H hν.1.1).mpr hν.2⟩
  have h0 : Module.finrank ℂ (invariantWeightedJacobianPiece hM H k 0) = 1 := by
    rw [hfin]
    have hsing : invariantExponents M H (S 0) = {0} := by
      ext μ
      rw [mem_invariantExponents_iff, hS, Finset.mem_singleton]
      refine ⟨fun h ↦ funext fun i ↦ ?_, ?_⟩
      · have hi0 := (Finset.sum_eq_zero_iff.mp h.1.2) i (Finset.mem_univ i)
        exact (mul_eq_zero.mp hi0).resolve_left (hk i).ne'
      · rintro rfl
        exact ⟨⟨hP0, by simp⟩, zero_invariant_all M H⟩
    rw [hsing, Finset.card_singleton]
  have h3 : Module.finrank ℂ (invariantWeightedJacobianPiece hM H k (3 * d)) = 1 := by
    have hs := hsym 0 (by omega)
    rwa [show 5 * d - 2 * ∑ i : Fin 5, k i - 0 = 3 * d by omega, h0] at hs
  have h2 : Module.finrank ℂ (invariantWeightedJacobianPiece hM H k (2 * d)) =
      Module.finrank ℂ (invariantWeightedJacobianPiece hM H k d) := by
    have hs := hsym d (by omega)
    rwa [show 5 * d - 2 * ∑ i : Fin 5, k i - d = 2 * d by omega] at hs
  refine ⟨?_, h0, h3, h2⟩
  rw [finrank_invariantChiralRingSubmodule_eq_sum hM H hW (fun i ↦ (hk i).ne') hd_pos]
  change ∑ m : Fin 4, Module.finrank ℂ (invariantWeightedJacobianPiece hM H k (m.1 * d)) = _
  rw [Fin.sum_univ_four]
  change Module.finrank ℂ (invariantWeightedJacobianPiece hM H k (0 * d)) +
      Module.finrank ℂ (invariantWeightedJacobianPiece hM H k (1 * d)) +
      Module.finrank ℂ (invariantWeightedJacobianPiece hM H k (2 * d)) +
      Module.finrank ℂ (invariantWeightedJacobianPiece hM H k (3 * d)) = _
  rw [zero_mul, one_mul, h0, h2, h3]
  omega

/-- Poincaré duality and dimension formula $\dim_{\mathbb{C}} R_H(L(a)) = 2 h_H + 2$ for an
$H$-invariant five-variable Calabi–Yau loop chiral ring with $H \le \mathrm{SL}(L(a))$. -/
theorem finrank_invariantChiralRingSubmodule_loop {a k : Fin 5 → ℕ} {d : ℕ}
    (ha : ∀ i, 2 ≤ a i) (hk : ∀ i, 0 < k i) (hd : d = ∑ i : Fin 5, k i)
    (hW : (invertiblePoly ℂ (loopExponentMatrix a)).IsWeightedHomogeneous k d)
    {H : AddSubgroup (loopExponentMatrix a).expSymmetryGroup}
    (hH : H ≤ slSymmetrySubgroup (loopExponentMatrix a)) :
    let hM := isNonsingularExponent_loopExponentMatrix (by decide : 2 ≤ 5) ha
    let f (m : ℕ) := Module.finrank ℂ (invariantWeightedJacobianPiece hM H k m)
    Module.finrank ℂ (invariantChiralRingSubmodule hM H k d) = 2 * f d + 2 ∧
      f 0 = 1 ∧ f (3 * d) = 1 ∧ f (2 * d) = f d := by
  intro hM f
  have hw := loopWeight_eq_of_isWeightedHomogeneous (by decide : 2 ≤ 5) ha hW
  exact finrank_invariantChiralRingSubmodule_fin5_of_duality hM hk hd hW
    (fun m ↦ loopChiralExponents a k m)
    (finrank_invariantWeightedJacobianPiece_loop (by decide : 2 ≤ 5) ha H hW)
    (fun m μ ↦ mem_loopChiralExponents_iff a k m μ)
    (fun i ↦ by have := ha i; simp; omega)
    (loopDualExponent a)
    (fun hμ ↦ loopDualExponent_lt hμ)
    (fun hμ ↦ loopDualExponent_loopDualExponent hμ)
    (fun hμ ↦ by have := sum_mul_add_loopDualExponent_eq hμ hw; omega)
    (fun hμ ↦ loopDualExponent_invariant_iff (by decide : 2 ≤ 5) ha hH hμ)

/-- Poincaré duality and dimension formula $\dim_{\mathbb{C}} R_H(L(a)^{\mathsf{T}}) = 2 h_H + 2$
for a five-variable mirror loop orbifold with $H \le \mathrm{SL}(L(a)^{\mathsf{T}})$. -/
theorem finrank_invariantChiralRingSubmodule_loopTranspose {a k : Fin 5 → ℕ} {d : ℕ}
    (ha : ∀ i, 2 ≤ a i) (hk : ∀ i, 0 < k i) (hd : d = ∑ i : Fin 5, k i)
    (hW : (invertiblePoly ℂ (loopExponentMatrix a)ᵀ).IsWeightedHomogeneous k d)
    {H : AddSubgroup (loopExponentMatrix a)ᵀ.expSymmetryGroup}
    (hH : H ≤ slSymmetrySubgroup (loopExponentMatrix a)ᵀ) :
    let hM := (isNonsingularExponent_transpose_iff _).mpr
      (isNonsingularExponent_loopExponentMatrix (by decide : 2 ≤ 5) ha)
    let f (m : ℕ) := Module.finrank ℂ (invariantWeightedJacobianPiece hM H k m)
    Module.finrank ℂ (invariantChiralRingSubmodule hM H k d) = 2 * f d + 2 ∧
      f 0 = 1 ∧ f (3 * d) = 1 ∧ f (2 * d) = f d := by
  intro hM f
  have hW_rev : (invertiblePoly ℂ (loopExponentMatrix (a ∘ Fin.rev))).IsWeightedHomogeneous
      (k ∘ Fin.rev) d := by
    rw [← reindex_revPerm_loopExponentMatrix_transpose]
    exact isWeightedHomogeneous_invertiblePoly_reindex_revPerm hW
  have hw_rev := loopWeight_eq_of_isWeightedHomogeneous (by decide : 2 ≤ 5)
    (fun i ↦ ha i.rev) hW_rev
  have hsum_rev : ∀ μ : Fin 5 → ℕ,
      ∑ i : Fin 5, k i * μ i = ∑ i : Fin 5, (k ∘ Fin.rev) i * (μ ∘ Fin.rev) i :=
    fun μ ↦ (Equiv.sum_comp Fin.revPerm (fun i : Fin 5 ↦ k i * μ i)).symm
  have hsum_k_rev : ∑ i : Fin 5, (k ∘ Fin.rev) i = ∑ i : Fin 5, k i :=
    Equiv.sum_comp Fin.revPerm k
  exact finrank_invariantChiralRingSubmodule_fin5_of_duality hM hk hd hW
    (fun m ↦ loopChiralExponents a k m)
    (finrank_invariantWeightedJacobianPiece_loopTranspose (by decide : 2 ≤ 5) ha H hW)
    (fun m μ ↦ mem_loopChiralExponents_iff a k m μ)
    (fun i ↦ by have := ha i; simp; omega)
    (loopDualExponent a)
    (fun hμ ↦ loopDualExponent_lt hμ)
    (fun hμ ↦ loopDualExponent_loopDualExponent hμ)
    (fun {μ} hμ ↦ by
      have hs := sum_mul_add_loopDualExponent_eq (a := a ∘ Fin.rev) (μ := μ ∘ Fin.rev)
        (w := k ∘ Fin.rev) (fun i ↦ hμ i.rev) hw_rev
      have hld : loopDualExponent (a ∘ Fin.rev) (μ ∘ Fin.rev) =
          loopDualExponent a μ ∘ Fin.rev :=
        funext fun i ↦ by simp [loopDualExponent_apply]
      rw [hld, ← hsum_rev μ, ← hsum_rev (loopDualExponent a μ), hsum_k_rev] at hs
      omega)
    (fun hμ ↦ loopTranspose_loopDualExponent_invariant_iff (by decide : 2 ≤ 5) ha hH hμ)

/-- Poincaré duality and dimension formula $\dim_{\mathbb{C}} R_H(C(a)) = 2 h_H + 2$ for an
$H$-invariant five-variable Calabi–Yau chain chiral ring with $H \le \mathrm{SL}(C(a))$. -/
theorem finrank_invariantChiralRingSubmodule_chain {a k : Fin 5 → ℕ} {d : ℕ}
    (ha : ∀ i, 2 ≤ a i) (hk : ∀ i, 0 < k i) (hd : d = ∑ i : Fin 5, k i)
    (hW : (invertiblePoly ℂ (chainExponentMatrix a)).IsWeightedHomogeneous k d)
    {H : AddSubgroup (chainExponentMatrix a).expSymmetryGroup}
    (hH : H ≤ slSymmetrySubgroup (chainExponentMatrix a)) :
    let hM := (isNonsingularExponent_chainExponentMatrix_iff a).mpr fun i ↦ by have := ha i; omega
    let f (m : ℕ) := Module.finrank ℂ (invariantWeightedJacobianPiece hM H k m)
    Module.finrank ℂ (invariantChiralRingSubmodule hM H k d) = 2 * f d + 2 ∧
      f 0 = 1 ∧ f (3 * d) = 1 ∧ f (2 * d) = f d := by
  intro hM f
  have ⟨hw_adj, hw_last⟩ :=
    chainWeight_eq_of_isWeightedHomogeneous (fun i ↦ by have := ha i; omega) hW
  exact finrank_invariantChiralRingSubmodule_fin5_of_duality hM hk hd hW
    (fun m ↦ chainChiralExponents a k m)
    (finrank_invariantWeightedJacobianPiece_chain ha H hW)
    (fun m μ ↦ mem_chainChiralExponents_iff a k m μ)
    (zero_isChainMilnorExponent ha)
    (chainDualExponent a)
    (fun hμ ↦ isChainMilnorExponent_chainDualExponent ha hμ)
    (fun hμ ↦ chainDualExponent_chainDualExponent ha hμ)
    (fun hμ ↦ by have := sum_mul_add_chainDualExponent_eq ha hμ hw_adj hw_last; omega)
    (fun hμ ↦ chainDualExponent_invariant_iff ha hH hμ)

/-- Poincaré duality and dimension formula
$\dim_{\mathbb{C}} R_H(C(a)^{\mathsf{T}}) = 2 h_H + 2$ for a five-variable mirror chain orbifold
with $H \le \mathrm{SL}(C(a)^{\mathsf{T}})$. -/
theorem finrank_invariantChiralRingSubmodule_chainTranspose {a k : Fin 5 → ℕ} {d : ℕ}
    (ha : ∀ i, 2 ≤ a i) (hk : ∀ i, 0 < k i) (hd : d = ∑ i : Fin 5, k i)
    (hW : (invertiblePoly ℂ (chainExponentMatrix a)ᵀ).IsWeightedHomogeneous k d)
    {H : AddSubgroup (chainExponentMatrix a)ᵀ.expSymmetryGroup}
    (hH : H ≤ slSymmetrySubgroup (chainExponentMatrix a)ᵀ) :
    let hM := (isNonsingularExponent_transpose_iff _).mpr
      ((isNonsingularExponent_chainExponentMatrix_iff a).mpr fun i ↦ by have := ha i; omega)
    let f (m : ℕ) := Module.finrank ℂ (invariantWeightedJacobianPiece hM H k m)
    Module.finrank ℂ (invariantChiralRingSubmodule hM H k d) = 2 * f d + 2 ∧
      f 0 = 1 ∧ f (3 * d) = 1 ∧ f (2 * d) = f d := by
  intro hM f
  have ha_rev : ∀ i, 2 ≤ (a ∘ Fin.rev) i := fun i ↦ ha i.rev
  have hW_rev : (invertiblePoly ℂ (chainExponentMatrix (a ∘ Fin.rev))).IsWeightedHomogeneous
      (k ∘ Fin.rev) d := by
    rw [← reindex_revPerm_chainExponentMatrix_transpose]
    exact isWeightedHomogeneous_invertiblePoly_reindex_revPerm hW
  have ⟨hw_adj, hw_last⟩ := chainWeight_eq_of_isWeightedHomogeneous
    (a := a ∘ Fin.rev) (fun i ↦ by have := ha_rev i; omega) hW_rev
  have hsum_rev : ∀ μ : Fin 5 → ℕ,
      ∑ i : Fin 5, k i * μ i = ∑ i : Fin 5, (k ∘ Fin.rev) i * (μ ∘ Fin.rev) i :=
    fun μ ↦ (Equiv.sum_comp Fin.revPerm (fun i : Fin 5 ↦ k i * μ i)).symm
  have hsum_k_rev : ∑ i : Fin 5, (k ∘ Fin.rev) i = ∑ i : Fin 5, k i :=
    Equiv.sum_comp Fin.revPerm k
  let dual : (Fin 5 → ℕ) → (Fin 5 → ℕ) :=
    fun μ i ↦ chainDualExponent (a ∘ Fin.rev) (μ ∘ Fin.rev) i.rev
  have hdual_comp : ∀ μ, dual μ ∘ Fin.rev = chainDualExponent (a ∘ Fin.rev) (μ ∘ Fin.rev) :=
    fun μ ↦ funext fun i ↦ by simp [dual]
  exact finrank_invariantChiralRingSubmodule_fin5_of_duality hM hk hd hW
    (fun m ↦ chainTransposeChiralExponents a k m)
    (finrank_invariantWeightedJacobianPiece_chainTranspose ha H hW)
    (fun m μ ↦ mem_chainTransposeChiralExponents_iff a k m μ)
    (by
      rw [show (0 : Fin 5 → ℕ) ∘ Fin.rev = 0 from rfl]
      exact zero_isChainMilnorExponent ha_rev)
    dual
    (fun {μ} hμ ↦ by
      rw [hdual_comp μ]
      exact isChainMilnorExponent_chainDualExponent ha_rev hμ)
    (fun {μ} hμ ↦ funext fun i ↦ by
      dsimp [dual]
      rw [hdual_comp μ, chainDualExponent_chainDualExponent ha_rev hμ]
      simp)
    (fun {μ} hμ ↦ by
      have hs := sum_mul_add_chainDualExponent_eq (a := a ∘ Fin.rev) ha_rev hμ hw_adj hw_last
      rw [← hdual_comp μ, ← hsum_rev μ, ← hsum_rev (dual μ), hsum_k_rev] at hs
      omega)
    (fun hμ ↦ chainTranspose_dualExponent_invariant_iff ha hH hμ)

end MirrorChiralRing

end Papers.arxiv_2012_03320
