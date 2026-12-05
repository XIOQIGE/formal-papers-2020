module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dene Lepine, "Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
\frak{osp}(1|2n)", arXiv:2011.08357v1, https://arxiv.org/abs/2011.08357.
Original paper copyright (c) 2020 Dene Lepine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2011_08357.Combinatorics
public import Papers.arxiv_2011_08357.HarmonicHw
public import Papers.arxiv_2011_08357.Casimir

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Irreducible Decomposition of `𝒫(V)`, Remark 3.7, and Schur's Lemma

Formalizes the highest-weight classification and irreducibility of `ℋ_k` (Lemma 2.2, `HkIrred`),
the irreducible summands `V_ν = R^{2ν₂} ℋ_{ν₁ - ν₂}` and internal direct-sum decomposition
`𝒫^k(V) = ⨁_{ν ∈ Λ_n^*(k)} V_ν` (Eq. (2.3)), the scalar action of the Casimir operator,
Euler operator, and UEA basis elements `C^{μ₂} Z^{μ₁ - μ₂}` on `V_ν` (Remark 3.7), parity-evenness
of `𝔤`-invariant differential operators in `𝒫𝒟(V)^𝔤`, and Schur's lemma on `V_ν` from Sections 2–3
of Dene Lepine, *Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
`\frak{osp}(1|2n)`* (`CdCalculation.tex`, `arXiv:2011.08357v1`).

## Main declarations

- **Lemma 2.2 (`HkIrred`)**: `eq_smul_harmHwVec_of_hw`, `harmonicHomog_isIrreducibleOspModule`,
  `harmonicHomog_isHighestWeightOspModule`.
- **Irreducible summands and Eq. (2.3)**: `irredSummand`, `irredHwVec`,
  `irredSummand_le_superPolyHomog`, `irredSummand_isOspSubmodule`,
  `irredSummand_isIrreducibleOspModule`, `irredSummand_isHighestWeightOspModule`,
  `irredSummand_ne_bot`, `irredSummand_isInternal`, `superPolyHomog_eq_iSup_irredSummand`.
- **Remark 3.7**: `casimirOp_apply_mem_irredSummand`, `eulerOp_apply_mem_irredSummand`,
  `basisElemUEA_apply_mem_irredSummand`.
- **Parity-evenness and Schur's lemma**: `eq_smul_irredHwVec_of_hw_mem_homog`,
  `polyDiffInvariant_oddPart_eq_zero`, `polyDiffInvariant_isHomogeneous_zero`,
  `polyDiffInvariant_comm_gosp`, `osp_intertwiner_maps_irredSummand_eq_smul`,
  `polyDiffInvariant_existsUnique_scalar`.

## Source correspondence

- §2 (`lines 219–253`, `HkIrred`, `Pdecomp`): `eq_smul_harmHwVec_of_hw`,
  `harmonicHomog_isIrreducibleOspModule`, `harmonicHomog_isHighestWeightOspModule`,
  `irredSummand`, `irredSummand_isIrreducibleOspModule`, `irredSummand_isHighestWeightOspModule`,
  `irredSummand_isInternal`, `superPolyHomog_eq_iSup_irredSummand`.
- §2 (`lines 254–290`, Schur's lemma): `eq_smul_irredHwVec_of_hw_mem_homog`,
  `polyDiffInvariant_oddPart_eq_zero`, `polyDiffInvariant_isHomogeneous_zero`,
  `polyDiffInvariant_comm_gosp`, `osp_intertwiner_maps_irredSummand_eq_smul`,
  `polyDiffInvariant_existsUnique_scalar`.
- §3 (`Remark 3.7`): `casimirOp_apply_mem_irredSummand`, `eulerOp_apply_mem_irredSummand`,
  `basisElemUEA_apply_mem_irredSummand`.
-/

public section

open scoped DirectSum TensorProduct Matrix

namespace Papers.arxiv_2011_08357

/-! ### Uniqueness of highest-weight vectors and irreducibility of `ℋ_k` -/

private lemma weightProj_of_isWeightVec {n : ℕ} {ν μ : Fin n → ℤ} {u : SuperPoly n}
    (hu : IsWeightVec n (fun r ↦ (ν r : ℂ)) u) :
    weightProj n μ u = if ν = μ then u else 0 := by
  conv_lhs => rw [superPoly_eq_sum_repr u]
  rw [map_sum]; by_cases h : ν = μ
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']
    conv_rhs => rw [superPoly_eq_sum_repr u]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [map_smul, weightProj_monom, isWeightVec_iff_repr.mp hu q (Finsupp.mem_support_iff.mp hq),
      ite_eq_left_iff.mpr fun h' ↦ absurd h h']
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]; refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [map_smul, weightProj_monom, isWeightVec_iff_repr.mp hu q (Finsupp.mem_support_iff.mp hq),
      ite_eq_right_iff.mpr fun h' ↦ absurd h' h, smul_zero]

private lemma eq_zero_of_weight_notMem {n : ℕ} {μ : Fin n → ℤ} {u : SuperPoly n}
    (hu : IsWeightVec n (fun r ↦ (μ r : ℂ)) u) (hμ : μ ∉ weightSet n) : u = 0 := by
  apply (superPolyBasis n).repr.injective; ext q; rw [map_zero, Finsupp.zero_apply]
  by_contra hq; exact hμ (isWeightVec_iff_repr.mp hu q hq ▸ monomWeight_mem_weightSet n q.2)

private lemma weightProj_isAnnihilatedByPosRoots {n : ℕ} {v : SuperPoly n}
    (hpos : IsAnnihilatedByPosRoots n v) (μ : Fin n → ℤ) :
    IsAnnihilatedByPosRoots n (weightProj n μ v) := by
  have hproj : ∀ (X : Osp n) (α : Fin n → ℤ),
      (∀ ν, IsWeightVec n (fun r ↦ ((ν r + α r : ℤ) : ℂ)) (glAction n X.1 (weightProj n ν v))) →
      glAction n X.1 v = 0 → glAction n X.1 (weightProj n μ v) = 0 := fun X α hshift hXv ↦ by
    by_cases hμ : μ ∈ weightSet n
    · have h0 := congrArg (weightProj n fun r ↦ μ r + α r) hXv; rw [map_zero] at h0
      conv_lhs at h0 => rw [← sum_weightProj n v]
      rw [map_sum, map_sum, Finset.sum_eq_single μ] at h0
      · rwa [weightProj_of_isWeightVec (hshift μ), ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h0
      · intro ν _ hne
        rw [weightProj_of_isWeightVec (hshift ν), ite_eq_right_iff.mpr fun heq ↦
          False.elim (hne (funext fun r ↦ add_right_cancel (congrFun heq r)))]
      · exact fun hna ↦ absurd hμ hna
    · rw [eq_zero_of_weight_notMem (weightProj_isWeightVec n μ v) hμ, map_zero]
  exact ⟨fun i j hij ↦ hproj (ospA n i j) _ (fun ν ↦ isWeightVec_glAction_ospA i j
      (weightProj_isWeightVec n ν v)) (hpos.1 i j hij),
    fun i ↦ hproj (ospBDiag n i) _ (fun ν ↦ isWeightVec_glAction_ospBDiag i
      (weightProj_isWeightVec n ν v)) (hpos.2.1 i),
    fun i j hij ↦ hproj (ospB n i j) _ (fun ν ↦ isWeightVec_glAction_ospB i j
      (weightProj_isWeightVec n ν v)) (hpos.2.2.1 i j hij),
    fun i ↦ hproj (ospP n i) _ (fun ν ↦ isWeightVec_glAction_ospP i
      (weightProj_isWeightVec n ν v)) (hpos.2.2.2 i)⟩

private lemma weight_eq_fundamental_of_hw {n : ℕ} {μ : Fin n → ℤ} {w : SuperPoly n} (hw0 : w ≠ 0)
    (hw : IsWeightVec n (fun r ↦ (μ r : ℂ)) w) (hpos : IsAnnihilatedByPosRoots n w) :
    ∃ m ≤ n, μ = fun i ↦ if i.val < m then 1 else 0 := by
  have hμ_mem : μ ∈ weightSet n := by_contra fun h ↦ hw0 (eq_zero_of_weight_notMem hw h)
  have hμ_vals : ∀ i : Fin n, μ i = -1 ∨ μ i = 0 ∨ μ i = 1 := fun i ↦ by
    rw [weightSet_def] at hμ_mem
    simpa [Fintype.mem_piFinset] using Fintype.mem_piFinset.mp hμ_mem i
  have hne_neg1 : ∀ i : Fin n, μ i ≠ -1 := fun i hi ↦ by
    have hC0 : glAction n (ospCDiag n i).1 w = 0 :=
      eq_zero_of_weight_notMem (isWeightVec_glAction_ospCDiag i hw) fun hm ↦ by
        rw [weightSet_def] at hm
        have := Fintype.mem_piFinset.mp hm i
        simp only [hi, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at this; omega
    have hmat : (ospBDiag n i).1 * (ospCDiag n i).1 - (ospCDiag n i).1 * (ospBDiag n i).1 =
        (cartanH n i).1 := by
      rw [ospBDiag_val, ospCDiag_val, cartanH_val, single_mul_single_ite, single_mul_single_ite]
      simp
    have hc := LinearMap.congr_fun
      (glAction_comm_of_even (ospBDiag_mem_ospGrading n i) (ospCDiag_mem_ospGrading n i)) w
    dsimp only [Submodule.coe_subtype] at hc; rw [hmat, hw i] at hc; dsimp only at hc
    simp only [hi, Int.cast_neg, Int.cast_one, LinearMap.sub_apply, mul_apply_eq_comp, hC0,
      hpos.2.1 i, map_zero, sub_self] at hc
    exact hw0 ((smul_eq_zero.mp hc).resolve_left (by norm_num))
  have hmono : ∀ i j : Fin n, i < j → μ i = 0 → μ j = 0 := fun i j hij hi ↦ by
    rcases (hμ_vals j).resolve_left (hne_neg1 j) with hj | hj
    · exact hj
    · exfalso
      have hA0 : glAction n (ospA n j i).1 w = 0 :=
        eq_zero_of_weight_notMem (isWeightVec_glAction_ospA j i hw) fun hm ↦ by
          rw [weightSet_def] at hm
          have := Fintype.mem_piFinset.mp hm j
          simp only [hj, ↓reduceIte, (ne_of_lt hij).symm, Finset.mem_insert,
            Finset.mem_singleton] at this; omega
      have hmat : (ospA n i j).1 * (ospA n j i).1 - (ospA n j i).1 * (ospA n i j).1 =
          (cartanH n i).1 - (cartanH n j).1 := by
        rw [ospA_val, ospA_val, cartanH_val, cartanH_val, sub_mul, mul_sub, mul_sub, sub_mul,
          mul_sub, mul_sub, single_mul_single_ite, single_mul_single_ite, single_mul_single_ite,
          single_mul_single_ite, single_mul_single_ite, single_mul_single_ite,
          single_mul_single_ite, single_mul_single_ite]
        simp only [oddIdx₁_ne_oddIdx₂, (oddIdx₁_ne_oddIdx₂ _ _).symm, ↓reduceIte, sub_zero,
          zero_sub]; abel
      have hc := LinearMap.congr_fun
        (glAction_comm_of_even (ospA_mem_ospGrading n i j) (ospA_mem_ospGrading n j i)) w
      dsimp only [Submodule.coe_subtype] at hc; rw [hmat, map_sub, LinearMap.sub_apply, hw i,
        hw j] at hc; dsimp only at hc
      rw [hi, hj, Int.cast_zero, Int.cast_one, zero_smul, one_smul, zero_sub, LinearMap.sub_apply,
        mul_apply_eq_comp, mul_apply_eq_comp, hA0, hpos.1 i j hij, map_zero, map_zero,
        sub_self] at hc
      exact hw0 (neg_eq_zero.mp hc)
  let Z := Finset.univ.filter fun i : Fin n ↦ μ i = 0
  by_cases hZ : Z.Nonempty
  · let j0 := Z.min' hZ
    have hj0 : μ j0 = 0 := (Finset.mem_filter.mp (Finset.min'_mem Z hZ)).2
    refine ⟨j0.val, le_of_lt j0.isLt, funext fun i ↦ ?_⟩; by_cases hlt : i.val < j0.val
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      exact (hμ_vals i).resolve_left (hne_neg1 i) |>.resolve_left fun hi ↦
        not_le.mpr hlt (Finset.min'_le Z i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      rcases eq_or_lt_of_le (not_lt.mp hlt) with heq | hgt
      · exact (Fin.ext heq.symm : i = j0) ▸ hj0
      · exact hmono j0 i hgt hj0
  · refine ⟨n, le_rfl, funext fun i ↦ ?_⟩; rw [ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h]
    exact (hμ_vals i).resolve_left (hne_neg1 i) |>.resolve_left fun hi ↦
      hZ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

private noncomputable def pairTermSign {n m : ℕ} (a : ℕ) (T : Finset (Fin n)) : ℤˣ :=
  if h : T ⊆ upperSet n m then (pairTerm_eq_unit_smul_monom (a := a) h).choose else 1

private lemma pairTerm_eq_pairTermSign_smul {n m : ℕ} (a : ℕ) {T : Finset (Fin n)}
    (hT : T ⊆ upperSet n m) :
    pairTerm n m a T = ((pairTermSign (m := m) a T : ℤ) : ℂ) • monom n a (pairSet n m T) := by
  unfold pairTermSign; rw [dite_eq_left_of_eq_true (eq_true hT)]
  exact (pairTerm_eq_unit_smul_monom (a := a) hT).choose_spec

private lemma pairTerm_oddCoord₁_monom {n m : ℕ} (hm : m ≤ n) (b : ℕ) {i : Fin n}
    {U : Finset (Fin n)} (hi : i ∈ upperSet n m) (hU : U ⊆ upperSet n m) (hni : i ∉ U) :
    ∃ η : ℤˣ, prefixProd n m * (genY n ^ b * genX n (oddCoord₁ i) * pairProd n U) =
      ((η : ℤ) : ℂ) • monom n b (insert (oddCoord₁ i) (pairSet n m U)) := by
  obtain ⟨ε, hε⟩ := pairTerm_eq_unit_smul_monom (a := b) hU
  have hi_ge : m ≤ i.val := by rw [upperSet_def] at hi; exact (Finset.mem_filter.mp hi).2
  have hnot : oddCoord₁ i ∉ pairSet n m U := by
    rw [mem_pairSet_oddCoord₁]; push Not; exact ⟨by omega, hni⟩
  have h1 := congrArg (fun x ↦ ((-1 : ℂ) ^ m) • x) (show genX n (oddCoord₁ i) * pairTerm n m b U =
      ((-1 : ℂ) ^ m) • (prefixProd n m * (genY n ^ b * genX n (oddCoord₁ i) * pairProd n U)) by
    rw [pairTerm_def, ← mul_assoc,
      mul_prefixProd_of_mem_parity_one hm (genX_mem_superPolyParityGrading n _), smul_mul_assoc,
      mul_assoc, ← mul_assoc (genX n _),
      (commute_of_mem_parity_zero (genY_pow_mem_parity_zero n b) _).eq.symm, mul_assoc])
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul, show ((-1 : ℂ) ^ 2) ^ m = 1 by norm_num,
    one_smul] at h1
  rw [← h1, hε, mul_smul_comm, ← mulX_apply, mulX_monom, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
    ← Int.cast_smul_eq_zsmul ℂ, smul_smul, smul_smul]
  refine ⟨(-1 : ℤˣ) ^ m * ε * (-1 : ℤˣ) ^ ((pairSet n m U).filter (· < oddCoord₁ i)).card, ?_⟩
  congr 1; push_cast; ring

private lemma hw_pairTerm_expansion {n k m : ℕ} (hm : m ≤ n) {w : SuperPoly n}
    (hhom : w ∈ superPolyHomog n k) (hw_wt : IsWeightVec n (fundamentalWeight n m) w) :
    ∃ c : Finset (Fin n) → ℂ, (∀ T, ¬(T ⊆ upperSet n m ∧ m + 2 * T.card ≤ k) → c T = 0) ∧
      w = ∑ T ∈ (upperSet n m).powerset.filter (fun T ↦ m + 2 * T.card ≤ k),
        c T • pairTerm n m (k - m - 2 * T.card) T := by
  classical
  let c : Finset (Fin n) → ℂ := fun T ↦
    if T ⊆ upperSet n m ∧ m + 2 * T.card ≤ k then
      ((pairTermSign (m := m) (k - m - 2 * T.card) T : ℤ) : ℂ) *
        (superPolyBasis n).repr w (k - m - 2 * T.card, pairSet n m T) else 0
  refine ⟨c, fun T h ↦ ite_eq_right_iff.mpr fun hp ↦ absurd hp h, ?_⟩
  apply (superPolyBasis n).repr.injective; ext ⟨a, S⟩; rw [map_sum, Finset.sum_apply']
  let ν : Fin n → ℤ := fun i ↦ if i.val < m then 1 else 0
  have hwt' : IsWeightVec n (fun i ↦ (ν i : ℂ)) w := fun i ↦ by
    rw [hw_wt i, fundamentalWeight_def]; dsimp only [ν]; split_ifs <;> simp
  by_cases hrep : (superPolyBasis n).repr w (a, S) = 0
  · rw [hrep]; symm; refine Finset.sum_eq_zero fun T hT ↦ ?_
    rw [pairTerm_eq_pairTermSign_smul _ (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1),
      smul_smul, repr_smul_monom]
    split_ifs with heq
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp only [c, hrep, mul_zero, ite_self, zero_mul]
    · rfl
  · have hS_wt : ∀ i : Fin n, monomWeight n S i = if i.val < m then 1 else 0 :=
      congrFun (isWeightVec_iff_repr.mp hwt' (a, S) hrep)
    let T0 := Finset.univ.filter fun j : Fin n ↦ oddCoord₂ j ∈ S
    have hT0sub : T0 ⊆ upperSet n m := fun j hj ↦ by
      have hj2 : oddCoord₂ j ∈ S := (Finset.mem_filter.mp hj).2
      have hwi := hS_wt j; rw [monomWeight_def] at hwi
      have : ¬j.val < m := by by_cases h1 : oddCoord₁ j ∈ S <;> simp [h1, hj2] at hwi <;> omega
      rw [upperSet_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hS_eq : S = pairSet n m T0 := by
      ext x; by_cases hx : x.val < n
      · let j : Fin n := ⟨x.val, hx⟩
        rw [show x = oddCoord₁ j from Fin.ext rfl, mem_pairSet_oddCoord₁]
        have hwi := hS_wt j; rw [monomWeight_def] at hwi
        simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h1 : oddCoord₁ j ∈ S <;> by_cases h2 : oddCoord₂ j ∈ S <;>
          by_cases hjm : j.val < m <;> simp [h1, h2, hjm] at hwi ⊢
      · let j : Fin n := ⟨x.val - n, by omega⟩
        rw [show x = oddCoord₂ j from Fin.ext (by simp [j]; omega), mem_pairSet_oddCoord₂]
        simp [T0]
    have hdeg := mem_superPolyHomog_iff.mp hhom (a, S) hrep
    rw [hS_eq, card_pairSet hm hT0sub] at hdeg
    rw [Finset.sum_eq_single T0]
    · set ε0 := pairTermSign (m := m) (k - m - 2 * T0.card) T0
      have hu : ((ε0 : ℤ) : ℂ) * ((ε0 : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or ε0 with h | h <;> rw [h] <;> norm_num
      have hkey : (k - m - 2 * T0.card, pairSet n m T0) = (a, S) :=
        Prod.ext (by omega) hS_eq.symm
      rw [pairTerm_eq_pairTermSign_smul _ hT0sub, smul_smul, repr_smul_monom, hkey,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, show c T0 = ((ε0 : ℤ) : ℂ) *
          (superPolyBasis n).repr w (a, S) by
          dsimp only [c]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hT0sub, by omega⟩ h, hkey]]
      symm; calc ((ε0 : ℤ) : ℂ) * (superPolyBasis n).repr w (a, S) * ((ε0 : ℤ) : ℂ)
          = (((ε0 : ℤ) : ℂ) * ((ε0 : ℤ) : ℂ)) * (superPolyBasis n).repr w (a, S) := by ring
        _ = (superPolyBasis n).repr w (a, S) := by rw [hu, one_mul]
    · intro T hT hne
      rw [pairTerm_eq_pairTermSign_smul _ (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1),
        smul_smul, repr_smul_monom, ite_eq_right_iff.mpr fun heq ↦
          False.elim (hne (pairSet_inj (hS_eq ▸ (Prod.mk.inj heq).2)))]
    · exact fun hna ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT0sub, by omega⟩) hna

private lemma ospP_rel_of_pairTerm_sum {n k m : ℕ} (hm : m ≤ n) {c : Finset (Fin n) → ℂ}
    (hc0 : ∀ T, ¬(T ⊆ upperSet n m ∧ m + 2 * T.card ≤ k) → c T = 0)
    (hP : ∀ i : Fin n, glAction n (ospP n i).1
      (∑ T ∈ (upperSet n m).powerset.filter (fun T ↦ m + 2 * T.card ≤ k),
        c T • pairTerm n m (k - m - 2 * T.card) T) = 0)
    {i : Fin n} {T : Finset (Fin n)} (hi : i ∈ upperSet n m) (hT : T ⊆ upperSet n m)
    (hni : i ∉ T) (hle1 : m + 2 * T.card + 1 ≤ k) :
    ((k - m - 2 * T.card : ℕ) : ℂ) * c T + c (insert i T) = 0 := by
  classical
  let fam := (upperSet n m).powerset.filter fun T ↦ m + 2 * T.card ≤ k
  have hi_ge : m ≤ i.val := by rw [upperSet_def] at hi; exact (Finset.mem_filter.mp hi).2
  set b := k - m - 2 * T.card - 1
  obtain ⟨η, hη⟩ := pairTerm_oddCoord₁_monom hm b hi hT hni
  have hrep0 := congrArg
    (fun u ↦ (superPolyBasis n).repr u (b, insert (oddCoord₁ i) (pairSet n m T))) (hP i)
  rw [map_zero, Finsupp.zero_apply, map_sum, map_sum, Finset.sum_apply'] at hrep0
  have hpe : ∀ U₁ U₂ : Finset (Fin n),
      insert (oddCoord₁ i) (pairSet n m U₁) = insert (oddCoord₁ i) (pairSet n m U₂) →
      U₁ = U₂ := fun U₁ U₂ heq ↦ Finset.ext fun j ↦ by
    have h2 := congrArg (oddCoord₂ j ∈ ·) heq
    simp only [Finset.mem_insert, (oddCoord₁_ne_oddCoord₂ i j).symm, false_or,
      mem_pairSet_oddCoord₂] at h2; exact eq_iff_iff.mp h2
  have hterm : ∀ U ∈ fam,
      (superPolyBasis n).repr (glAction n (ospP n i).1 (c U • pairTerm n m (k - m - 2 * U.card) U))
        (b, insert (oddCoord₁ i) (pairSet n m T)) =
      if U = T then ((-1 : ℂ) ^ m * ((η : ℤ) : ℂ)) * (((k - m - 2 * T.card : ℕ) : ℂ) * c T)
      else if U = insert i T then ((-1 : ℂ) ^ m * ((η : ℤ) : ℂ)) * c (insert i T)
      else 0 := fun U hU ↦ by
    have hUsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    have hUdeg := (Finset.mem_filter.mp hU).2
    rw [map_smul, glAction_ospP_pairTerm hm _ hUsub i, ite_eq_right_iff.mpr fun h ↦ by omega]
    by_cases hiU : i ∈ U
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hiU h,
        ite_eq_right_iff.mpr fun h : U = T ↦ absurd (h ▸ hiU) hni]
      by_cases hUins : U = insert i T
      · subst hUins; have := Finset.card_insert_of_notMem hni
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.erase_insert hni,
          show k - m - 2 * (insert i T).card + 1 = b by dsimp only [b]; omega, hη, smul_smul,
          smul_smul, repr_smul_monom, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring
      · obtain ⟨η', hη'⟩ := pairTerm_oddCoord₁_monom hm (k - m - 2 * U.card + 1) hi
          (Finset.Subset.trans (Finset.erase_subset i U) hUsub) (Finset.notMem_erase i U)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hUins, hη', smul_smul, smul_smul,
          repr_smul_monom, ite_eq_right_iff]
        intro heq; exact absurd (by rw [← hpe _ _ (Prod.mk.inj heq).2, Finset.insert_erase hiU])
          hUins
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiU]
      have hUins : U ≠ insert i T := fun h ↦ hiU (h ▸ Finset.mem_insert_self i T)
      by_cases hUT : U = T
      · subst hUT
        rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          hη, smul_smul, smul_smul, smul_smul, repr_smul_monom,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hUT, ite_eq_right_iff.mpr fun h ↦ absurd h hUins]
        split_ifs
        · simp
        · obtain ⟨η', hη'⟩ := pairTerm_oddCoord₁_monom hm (k - m - 2 * U.card - 1) hi hUsub hiU
          rw [hη', smul_smul, smul_smul, smul_smul, repr_smul_monom, ite_eq_right_iff]
          intro heq; exact absurd (hpe _ _ (Prod.mk.inj heq).2) hUT
  rw [Finset.sum_congr rfl hterm] at hrep0
  have hTfam : T ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT, by omega⟩
  have hne : (-1 : ℂ) ^ m * ((η : ℤ) : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Int.cast_ne_zero.mpr (Units.ne_zero η))
  by_cases hle2 : m + 2 * T.card + 2 ≤ k
  · have hiTfam : insert i T ∈ fam := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hi, hT⟩), by
        rw [Finset.card_insert_of_notMem hni]; omega⟩
    have hnp : T ≠ insert i T := fun h ↦ hni (h ▸ Finset.mem_insert_self i T)
    have hsub : ({T, insert i T} : Finset (Finset (Fin n))) ⊆ fam := fun U hU ↦ by
      rcases Finset.mem_insert.mp hU with rfl | hU
      · exact hTfam
      · rw [Finset.mem_singleton.mp hU]; exact hiTfam
    rw [← Finset.sum_subset hsub (fun U _ hU ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hU
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hU.1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hU.2]),
      Finset.sum_pair hnp, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnp.symm,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← mul_add] at hrep0
    exact (mul_eq_zero.mp hrep0).resolve_left hne
  · rw [Finset.sum_eq_single T] at hrep0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hrep0
      rw [hc0 (insert i T) fun h ↦ by
        have := h.2; rw [Finset.card_insert_of_notMem hni] at this; omega, add_zero]
      exact (mul_eq_zero.mp hrep0).resolve_left hne
    · intro U hU hUT; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hUT, ite_eq_right_iff]
      intro hUins; subst hUins
      have := (Finset.mem_filter.mp hU).2; rw [Finset.card_insert_of_notMem hni] at this; omega
    · exact fun hna ↦ absurd hTfam hna

private lemma laplace_rel_of_pairTerm_sum {n k m : ℕ} (hm : m ≤ n) {c : Finset (Fin n) → ℂ}
    (hL : laplaceOp n (∑ T ∈ (upperSet n m).powerset.filter (fun T ↦ m + 2 * T.card ≤ k),
      c T • pairTerm n m (k - m - 2 * T.card) T) = 0)
    (hospP : ∀ {i : Fin n} {T : Finset (Fin n)}, i ∈ upperSet n m → T ⊆ upperSet n m →
      i ∉ T → m + 2 * T.card + 1 ≤ k →
      ((k - m - 2 * T.card : ℕ) : ℂ) * c T + c (insert i T) = 0)
    {T : Finset (Fin n)} (hT : T ⊆ upperSet n m) (hle2 : m + 2 * T.card + 2 ≤ k) :
    (((k - m - 2 * T.card : ℕ) : ℂ) * ((k + m : ℂ) - (2 * n + 1 : ℂ))) * c T = 0 := by
  classical
  let fam := (upperSet n m).powerset.filter fun T ↦ m + 2 * T.card ≤ k
  set a := k - m - 2 * T.card; obtain ⟨ε, hε⟩ := pairTerm_eq_unit_smul_monom (a := a - 2) hT
  have hrep0 := congrArg (fun u ↦ (superPolyBasis n).repr u (a - 2, pairSet n m T)) hL
  rw [map_zero, Finsupp.zero_apply, map_sum, Finset.sum_congr rfl fun U hU ↦ by
      rw [map_smul, laplaceOp_pairTerm hm _ (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1),
        smul_add, smul_smul, Finset.smul_sum],
    Finset.sum_add_distrib, map_add, Finsupp.add_apply, map_sum, map_sum, Finset.sum_apply',
    Finset.sum_apply'] at hrep0
  have hs1 : ∑ U ∈ fam, (superPolyBasis n).repr ((c U * ((k - m - 2 * U.card) *
        (k - m - 2 * U.card - 1) : ℕ)) • pairTerm n m (k - m - 2 * U.card - 2) U)
      (a - 2, pairSet n m T) = ((ε : ℤ) : ℂ) * (((a * (a - 1) : ℕ) : ℂ) * c T) := by
    rw [Finset.sum_eq_single T]
    · rw [hε, smul_smul, repr_smul_monom, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring
    · intro U hU hUT
      obtain ⟨ε', hε'⟩ := pairTerm_eq_unit_smul_monom (a := k - m - 2 * U.card - 2)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1)
      rw [hε', smul_smul, repr_smul_monom, ite_eq_right_iff]
      intro heq; exact absurd (pairSet_inj (Prod.mk.inj heq).2) hUT
    · exact fun hna ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT, by omega⟩) hna
  have hs2 : ∑ U ∈ fam, (superPolyBasis n).repr (∑ i ∈ U, c U • ((2 : ℂ) •
        pairTerm n m (k - m - 2 * U.card) (U.erase i))) (a - 2, pairSet n m T) =
      ((ε : ℤ) : ℂ) * (((n - m - T.card : ℕ) : ℂ) * (-2 * (a : ℂ) * c T)) := by
    have hswap : ∀ U ∈ fam, (superPolyBasis n).repr (∑ i ∈ U, c U • ((2 : ℂ) •
          pairTerm n m (k - m - 2 * U.card) (U.erase i))) (a - 2, pairSet n m T) =
        ∑ i : Fin n, if i ∈ U then (superPolyBasis n).repr (c U • ((2 : ℂ) •
          pairTerm n m (k - m - 2 * U.card) (U.erase i))) (a - 2, pairSet n m T) else 0 :=
      fun U _ ↦ by rw [map_sum, Finset.sum_apply', Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_congr rfl hswap, Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ
      (upperSet n m \ T))]
    · have hterm_i : ∀ i ∈ upperSet n m \ T, ∑ U ∈ fam, (if i ∈ U then
            (superPolyBasis n).repr (c U • ((2 : ℂ) • pairTerm n m (k - m - 2 * U.card)
              (U.erase i))) (a - 2, pairSet n m T) else 0) =
          ((ε : ℤ) : ℂ) * (-2 * (a : ℂ) * c T) := fun i hi ↦ by
        have hiU := (Finset.mem_sdiff.mp hi).1; have hni := (Finset.mem_sdiff.mp hi).2
        have hmem : insert i T ∈ fam := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hiU, hT⟩), by
            rw [Finset.card_insert_of_notMem hni]; omega⟩
        rw [Finset.sum_eq_single (insert i T)]
        · have hcins : c (insert i T) = -(a : ℂ) * c T := by
            have := eq_neg_of_add_eq_zero_right (hospP hiU hT hni (by omega))
            rw [← neg_mul] at this; exact this
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_insert_self i T) h,
            Finset.erase_insert hni, show k - m - 2 * (insert i T).card = a - 2 by
              rw [Finset.card_insert_of_notMem hni]; omega,
            hε, smul_smul, smul_smul, repr_smul_monom, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            hcins]; ring
        · intro U hU hne; split_ifs with hiU'
          · obtain ⟨ε', hε'⟩ := pairTerm_eq_unit_smul_monom (a := k - m - 2 * U.card)
              (Finset.Subset.trans (Finset.erase_subset i U)
                (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1))
            rw [hε', smul_smul, smul_smul, repr_smul_monom, ite_eq_right_iff]
            intro heq
            exact absurd (by rw [← pairSet_inj (Prod.mk.inj heq).2, Finset.insert_erase hiU']) hne
          · rfl
        · exact fun hna ↦ absurd hmem hna
      rw [Finset.sum_congr rfl hterm_i, Finset.sum_const, nsmul_eq_mul,
        show (upperSet n m \ T).card = n - m - T.card by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT, card_upperSet hm]]; ring
    · intro i _ hi; refine Finset.sum_eq_zero fun U hU ↦ ?_; split_ifs with hiU
      · have hUsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
        obtain ⟨ε', hε'⟩ := pairTerm_eq_unit_smul_monom (a := k - m - 2 * U.card)
          (Finset.Subset.trans (Finset.erase_subset i U) hUsub)
        rw [hε', smul_smul, smul_smul, repr_smul_monom, ite_eq_right_iff]
        intro heq; have her : U.erase i = T := pairSet_inj (Prod.mk.inj heq).2
        exact absurd (Finset.mem_sdiff.mpr ⟨hUsub hiU, her ▸ Finset.notMem_erase i U⟩) hi
      · rfl
  rw [hs1, hs2, ← mul_add] at hrep0
  have hsum0 := (mul_eq_zero.mp hrep0).resolve_left (Int.cast_ne_zero.mpr (Units.ne_zero ε))
  have hTcard : T.card ≤ n - m := (card_upperSet hm) ▸ Finset.card_le_card hT
  have ha_eq : (((a * (a - 1) : ℕ) : ℂ) * c T +
        ((n - m - T.card : ℕ) : ℂ) * (-2 * (a : ℂ) * c T)) =
      (((a : ℂ) * ((k + m : ℂ) - (2 * n + 1 : ℂ))) * c T) := by
    rw [Nat.cast_mul, show ((a - 1 : ℕ) : ℂ) = (a : ℂ) - 1 by
        rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one],
      show ((n - m - T.card : ℕ) : ℂ) = (n : ℂ) - (m : ℂ) - (T.card : ℂ) by
        rw [Nat.cast_sub hTcard, Nat.cast_sub hm],
      show (a : ℂ) = (k : ℂ) - (m : ℂ) - 2 * (T.card : ℂ) by
        change ((k - m - 2 * T.card : ℕ) : ℂ) = _
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]]
    ring
  rwa [← ha_eq]

private lemma eq_smul_harmHwVec_of_weight_fundamental {n k m : ℕ} (hk : k ≤ 2 * n + 1)
    (hm : m ≤ n) {w : SuperPoly n} (hw_harm : w ∈ harmonicHomog n k)
    (hw_wt : IsWeightVec n (fundamentalWeight n m) w) (hpos : IsAnnihilatedByPosRoots n w) :
    (m = min (2 * n + 1 - k) k → ∃ c : ℂ, w = c • harmHwVec n k) ∧
      (m ≠ min (2 * n + 1 - k) k → w = 0) := by
  classical
  obtain ⟨c, hc0_out, hw_exp⟩ := hw_pairTerm_expansion hm (mem_harmonicHomog_iff.mp hw_harm).1 hw_wt
  have hospP : ∀ {i : Fin n} {T : Finset (Fin n)}, i ∈ upperSet n m → T ⊆ upperSet n m →
      i ∉ T → m + 2 * T.card + 1 ≤ k →
      ((k - m - 2 * T.card : ℕ) : ℂ) * c T + c (insert i T) = 0 := fun hi hT hni hle1 ↦
    ospP_rel_of_pairTerm_sum hm hc0_out (fun j ↦ hw_exp ▸ hpos.2.2.2 j) hi hT hni hle1
  have hlap : ∀ {T : Finset (Fin n)}, T ⊆ upperSet n m → m + 2 * T.card + 2 ≤ k →
      (((k - m - 2 * T.card : ℕ) : ℂ) * ((k + m : ℂ) - (2 * n + 1 : ℂ))) * c T = 0 :=
    fun hT hle2 ↦
      laplace_rel_of_pairTerm_sum hm (hw_exp ▸ (mem_harmonicHomog_iff.mp hw_harm).2) hospP hT hle2
  constructor
  · intro hm_eq; by_cases hle : k ≤ n
    · have hmk : m = k := hm_eq.trans (min_eq_right (by omega))
      subst hmk; refine ⟨c ∅, ?_⟩
      rw [hw_exp, harmHwVec_of_le hle, Finset.sum_eq_single (∅ : Finset (Fin n))]
      · simp [pairTerm_def, pairProd_empty]
      · intro T hT hne; have := (Finset.mem_filter.mp hT).2
        exact absurd (Finset.card_eq_zero.mp (by omega)) hne
      · exact fun hna ↦ absurd (Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩) hna
    · have hmeq : m = 2 * n + 1 - k := hm_eq.trans (min_eq_left (by omega))
      subst hmeq; refine ⟨c ∅, ?_⟩
      rw [hw_exp, harmHwVec_eq_sum_pairTerm hle, Finset.smul_sum,
        show (upperSet n (2 * n + 1 - k)).powerset.filter (fun T ↦ 2 * n + 1 - k + 2 * T.card ≤ k) =
            (upperSet n (2 * n + 1 - k)).powerset by
          ext T; simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_left_iff_imp]
          intro hT; have := (card_upperSet hm) ▸ Finset.card_le_card hT; omega]
      refine Finset.sum_congr rfl fun T hT ↦ ?_; rw [smul_smul]; congr 1
      have hTsub := Finset.mem_powerset.mp hT; clear hT
      induction T using Finset.induction with
      | empty => simp [harmHwCoeff_zero]
      | insert i S hi ih =>
        have hSsub := Finset.Subset.trans (Finset.subset_insert i S) hTsub
        have hiU : i ∈ upperSet n (2 * n + 1 - k) := hTsub (Finset.mem_insert_self i S)
        have hScard : S.card < n - (2 * n + 1 - k) := (card_upperSet hm) ▸ Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hSsub, fun heq ↦ hi (heq ▸ hiU)⟩)
        have hcins : c (insert i S) = -(((k - (2 * n + 1 - k) - 2 * S.card : ℕ) : ℂ)) * c S := by
          have := eq_neg_of_add_eq_zero_right (hospP hiU hSsub hi (by omega))
          rw [← neg_mul] at this; exact this
        rw [hcins, ih hSsub, Finset.card_insert_of_notMem hi, harmHwCoeff_succ]; ring
  · intro hm_ne; rw [hw_exp]; refine Finset.sum_eq_zero fun T hT ↦ ?_
    have hTsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hTdeg := (Finset.mem_filter.mp hT).2
    have hne_sum : (k + m : ℂ) - (2 * n + 1 : ℂ) ≠ 0 := fun h0 ↦
      hm_ne (by have : k + m = 2 * n + 1 := Nat.cast_injective
                  (show ((k + m : ℕ) : ℂ) = ((2 * n + 1 : ℕ) : ℂ) by
                    push_cast; exact sub_eq_zero.mp h0)
                omega)
    suffices hc0 : c T = 0 by rw [hc0, zero_smul]
    by_cases hle2 : m + 2 * T.card + 2 ≤ k
    · exact (mul_eq_zero.mp (hlap hTsub hle2)).resolve_left
        (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hne_sum)
    · by_cases hTe : T = ∅
      · subst hTe
        have hkm1 : k = m + 1 := by
          have : m ≠ k := fun h ↦ hm_ne (by omega); simp at hTdeg hle2; omega
        have hmlt : m < n := by_contra fun hge ↦ hne_sum (by
          have hmn : m = n := by omega
          rw [hkm1, hmn]; push_cast; ring)
        let i0 : Fin n := ⟨m, hmlt⟩
        have hi0 : i0 ∈ upperSet n m := by
          rw [upperSet_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
        have hrel := hospP hi0 (Finset.empty_subset _) (Finset.notMem_empty i0) (by omega)
        rwa [hc0_out (insert i0 ∅) (by simp; omega), add_zero,
          show k - m - 2 * (∅ : Finset (Fin n)).card = 1 by simp; omega, Nat.cast_one,
          one_mul] at hrel
      · obtain ⟨i, hiT⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
        have hSsub := Finset.Subset.trans (Finset.erase_subset i T) hTsub
        have := Finset.card_erase_add_one hiT
        have hcS : c (T.erase i) = 0 := (mul_eq_zero.mp (hlap hSsub (by omega))).resolve_left
          (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hne_sum)
        have hrel := hospP (hTsub hiT) hSsub (Finset.notMem_erase i T) (by omega)
        rwa [Finset.insert_erase hiT, hcS, mul_zero, zero_add] at hrel

/-- Uniqueness of highest-weight vectors in `ℋ_k` (`0 ≤ k ≤ 2n + 1`): every vector in `ℋ_k`
annihilated by the positive root nilradical `𝔫^+` is a scalar multiple of `harmHwVec n k`. -/
theorem eq_smul_harmHwVec_of_hw {n k : ℕ} (hk : k ≤ 2 * n + 1) {v : SuperPoly n}
    (hv : v ∈ harmonicHomog n k) (hpos : IsAnnihilatedByPosRoots n v) :
    ∃ c : ℂ, v = c • harmHwVec n k := by
  let m0 := min (2 * n + 1 - k) k; let μ0 : Fin n → ℤ := fun i ↦ if i.val < m0 then 1 else 0
  have hwt_fund : ∀ (m : ℕ) {μ : Fin n → ℤ} {u : SuperPoly n},
      μ = (fun i ↦ if i.val < m then 1 else 0) → IsWeightVec n (fun i ↦ (μ i : ℂ)) u →
      IsWeightVec n (fundamentalWeight n m) u := fun m {_ _} hμ hu i ↦ by
    rw [hu i, hμ, fundamentalWeight_def]; by_cases h : i.val < m <;> simp [h]
  have hv_eq : v = weightProj n μ0 v := by
    conv_lhs => rw [← sum_weightProj n v]
    rw [Finset.sum_eq_single μ0]
    · intro μ _ hne; by_contra hw0
      have hwp := weightProj_isAnnihilatedByPosRoots hpos μ
      obtain ⟨m, hm, hμ⟩ := weight_eq_fundamental_of_hw hw0 (weightProj_isWeightVec n μ v) hwp
      exact hw0 ((eq_smul_harmHwVec_of_weight_fundamental hk hm
        ((harmonicHomog_isOspSubmodule n k).weightProj_mem μ hv)
        (hwt_fund m hμ (weightProj_isWeightVec n μ v)) hwp).2 fun heq ↦ hne (by rw [hμ, heq]))
    · exact fun hna ↦ absurd (show μ0 ∈ weightSet n by
        rw [weightSet_def, Fintype.mem_piFinset]; intro i; dsimp only [μ0]; split_ifs <;> simp) hna
  rw [hv_eq]
  exact (eq_smul_harmHwVec_of_weight_fundamental hk (by omega : m0 ≤ n)
    ((harmonicHomog_isOspSubmodule n k).weightProj_mem μ0 hv)
    (hwt_fund m0 rfl (weightProj_isWeightVec n μ0 v))
    (weightProj_isAnnihilatedByPosRoots hpos μ0)).1 rfl

/-- For every `0 ≤ k ≤ 2n + 1`, the harmonic homogeneous space `ℋ_k = harmonicHomog n k` is an
irreducible `osp(1|2n)`-module. -/
theorem harmonicHomog_isIrreducibleOspModule (n k : ℕ) (hk : k ≤ 2 * n + 1) :
    IsIrreducibleOspModule n (harmonicHomog n k) := by
  refine ⟨harmonicHomog_isOspSubmodule n k, fun hbot ↦ harmHwVec_ne_zero n k
    ((Submodule.mem_bot ℂ).mp (hbot ▸ harmHwVec_mem_harmonicHomog n k hk)), fun W hWle hWosp ↦ ?_⟩
  by_cases hWbot : W = ⊥
  · exact Or.inl hWbot
  · right
    have hmem : ∀ U : Submodule ℂ (SuperPoly n), U ≤ harmonicHomog n k → IsOspSubmodule n U →
        U ≠ ⊥ → harmHwVec n k ∈ U := fun U hUle hUosp hUne ↦ by
      obtain ⟨_, v, hvU, hv0, _, hvpos⟩ := exists_nonzero_hwVec_of_isOspSubmodule hUosp hUne
      obtain ⟨c, rfl⟩ := eq_smul_harmHwVec_of_hw hk (hUle hvU) hvpos
      have hc0 : c ≠ 0 := fun h ↦ hv0 (by rw [h, zero_smul])
      have hsm := U.smul_mem c⁻¹ hvU; rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hsm
    have hhwW := hmem W hWle hWosp hWbot
    have hperp : ospOrthogonal n (harmonicHomog n k) W = ⊥ := by_contra fun hne ↦
      superFockInner_harmHwVec_self_ne_zero n k hk ((mem_ospOrthogonal_iff.mp (hmem _
        (ospOrthogonal_le n _ W)
        (ospOrthogonal_isOspSubmodule (harmonicHomog_isOspSubmodule n k) hWosp) hne)).2 _ hhwW)
    have : FiniteDimensional ℂ (harmonicHomog n k) :=
      Submodule.finiteDimensional_of_le
        (show harmonicHomog n k ≤ superPolyHomog n k from inf_le_left)
    exact eq_of_ospOrthogonal_eq_bot hWle hperp

/-- For every `0 ≤ k ≤ 2n + 1`, `ℋ_k` is an irreducible `osp(1|2n)`-module of highest weight
`λ_k = ∑_{j < min(2n+1-k, k)} δ_j`. -/
theorem harmonicHomog_isHighestWeightOspModule (n k : ℕ) (hk : k ≤ 2 * n + 1) :
    IsHighestWeightOspModule n (fundamentalWeight n (min (2 * n + 1 - k) k)) (harmonicHomog n k) :=
  ⟨harmonicHomog_isIrreducibleOspModule n k hk, harmHwVec n k,
    harmHwVec_mem_harmonicHomog n k hk, harmHwVec_isHighestWeightVec n k hk⟩

/-! ### Irreducible summands `V_ν = R^{2ν₂} ℋ_{ν₁ - ν₂}` and decomposition of `𝒫^k(V)` -/

private lemma rSqOp_pow_injective (n t : ℕ) : Function.Injective (rSqOp n ^ t) := by
  induction t with
  | zero => exact Function.injective_id
  | succ t ih =>
    intro x y hxy
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp] at hxy
    exact ih (rSqOp_injective n hxy)

private lemma rSqOp_pow_comm_osp (n t : ℕ) (X : Osp n) :
    rSqOp n ^ t * glAction n X.1 = glAction n X.1 * rSqOp n ^ t :=
  Commute.pow_left (rSqOp_comm_osp n X) t

private lemma rSqOp_pow_apply_comm_osp (n t : ℕ) (X : Osp n) (p : SuperPoly n) :
    glAction n X.1 ((rSqOp n ^ t) p) = (rSqOp n ^ t) (glAction n X.1 p) := by
  have h := LinearMap.congr_fun (rSqOp_pow_comm_osp n t X) p
  simp only [mul_apply_eq_comp] at h
  exact h.symm

private lemma rSqOp_pow_mapsTo_parity (n t : ℕ) {d : ZMod 2} {p : SuperPoly n}
    (hp : p ∈ superPolyParityGrading n d) :
    (rSqOp n ^ t) p ∈ superPolyParityGrading n d := by
  induction t with
  | zero => simpa using hp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, rSqOp_apply_eq_mul]
    have h := superPolyParityGrading_mul_mem (rSqPoly_mem_superPolyParityGrading_zero n) ih
    rwa [zero_add] at h

/-- Irreducible summand `V_ν = R^{2ν₂} ℋ_{ν₁ - ν₂}` inside `SuperPoly n`. -/
noncomputable def irredSummand (n : ℕ) (ν : ℕ × ℕ) : Submodule ℂ (SuperPoly n) :=
  Submodule.map (rSqOp n ^ ν.2) (harmonicHomog n (ν.1 - ν.2))

/-- Definitional expansion of `irredSummand`. -/
theorem irredSummand_def (n : ℕ) (ν : ℕ × ℕ) :
    irredSummand n ν = Submodule.map (rSqOp n ^ ν.2) (harmonicHomog n (ν.1 - ν.2)) := by rfl

/-- Membership characterization for `irredSummand`. -/
@[simp]
theorem mem_irredSummand_iff {n : ℕ} {ν : ℕ × ℕ} {v : SuperPoly n} :
    v ∈ irredSummand n ν ↔ ∃ h ∈ harmonicHomog n (ν.1 - ν.2), (rSqOp n ^ ν.2) h = v := by
  rw [irredSummand_def, Submodule.mem_map]

/-- For a two-part partition `ν` (`ν.2 ≤ ν.1`), `V_ν` is contained in `𝒫^{ν₁ + ν₂}(V)`. -/
theorem irredSummand_le_superPolyHomog {n : ℕ} {ν : ℕ × ℕ} (hν : ν.2 ≤ ν.1) :
    irredSummand n ν ≤ superPolyHomog n (ν.1 + ν.2) := by
  intro v hv
  obtain ⟨h, hh, rfl⟩ := mem_irredSummand_iff.mp hv
  have hmem := rSqOp_pow_mapsTo_homog n (ν.1 - ν.2) ν.2 (mem_harmonicHomog_iff.mp hh).1
  rwa [show ν.1 - ν.2 + 2 * ν.2 = ν.1 + ν.2 by omega] at hmem

/-- Explicit highest-weight vector `R^{2ν₂} v_{ν₁ - ν₂}` of `V_ν`. -/
noncomputable def irredHwVec (n : ℕ) (ν : ℕ × ℕ) : SuperPoly n :=
  (rSqOp n ^ ν.2) (harmHwVec n (ν.1 - ν.2))

/-- Definitional expansion of `irredHwVec`. -/
theorem irredHwVec_def (n : ℕ) (ν : ℕ × ℕ) :
    irredHwVec n ν = (rSqOp n ^ ν.2) (harmHwVec n (ν.1 - ν.2)) := by rfl

/-- The highest-weight vector `irredHwVec n ν` is nonzero. -/
theorem irredHwVec_ne_zero (n : ℕ) (ν : ℕ × ℕ) : irredHwVec n ν ≠ 0 := by
  rw [irredHwVec_def]
  intro h
  exact harmHwVec_ne_zero n (ν.1 - ν.2) (rSqOp_pow_injective n ν.2 (h.trans (map_zero _).symm))

/-- For `ν ∈ Λ_n^*`, `irredHwVec n ν` lies in `V_ν`. -/
theorem irredHwVec_mem_irredSummand {n : ℕ} {ν : ℕ × ℕ} (hν : IsDualLambda n ν) :
    irredHwVec n ν ∈ irredSummand n ν := by
  rw [irredHwVec_def, mem_irredSummand_iff]
  exact ⟨harmHwVec n (ν.1 - ν.2), harmHwVec_mem_harmonicHomog n (ν.1 - ν.2) hν.2, rfl⟩

/-- For `ν ∈ Λ_n^*`, `irredHwVec n ν` has Cartan weight `fundamentalWeight n (ellCoeff n ν)`. -/
theorem irredHwVec_isWeightVec {n : ℕ} {ν : ℕ × ℕ} (hν : IsDualLambda n ν) :
    IsWeightVec n (fundamentalWeight n (ellCoeff n ν)) (irredHwVec n ν) := by
  intro i
  rw [irredHwVec_def, rSqOp_pow_apply_comm_osp,
    harmHwVec_isWeightVec n (ν.1 - ν.2) hν.2 i, map_smul, min_comm, ← ellCoeff_def]

/-- For `ν ∈ Λ_n^*`, `irredHwVec n ν` is annihilated by the positive root nilradical `𝔫^+`. -/
theorem irredHwVec_isAnnihilatedByPosRoots {n : ℕ} {ν : ℕ × ℕ} (hν : IsDualLambda n ν) :
    IsAnnihilatedByPosRoots n (irredHwVec n ν) := by
  have hpos := harmHwVec_isAnnihilatedByPosRoots n (ν.1 - ν.2) hν.2
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩ <;>
    rw [irredHwVec_def, rSqOp_pow_apply_comm_osp]
  · rw [hpos.1 i j hij, map_zero]
  · rw [hpos.2.1 i, map_zero]
  · rw [hpos.2.2.1 i j hij, map_zero]
  · rw [hpos.2.2.2 i, map_zero]

/-- For `ν ∈ Λ_n^*`, `irredHwVec n ν` is a highest-weight vector of weight
`fundamentalWeight n (ellCoeff n ν)`. -/
theorem irredHwVec_isHighestWeightVec {n : ℕ} {ν : ℕ × ℕ} (hν : IsDualLambda n ν) :
    IsHighestWeightVec n (fundamentalWeight n (ellCoeff n ν)) (irredHwVec n ν) :=
  ⟨irredHwVec_ne_zero n ν, irredHwVec_isWeightVec hν, irredHwVec_isAnnihilatedByPosRoots hν⟩

/-- For `ν ∈ Λ_n^*`, `irredHwVec n ν` is parity-homogeneous of degree `ellCoeff n ν` mod `2`. -/
theorem irredHwVec_isHomogeneous_parity {n : ℕ} {ν : ℕ × ℕ} (hν : IsDualLambda n ν) :
    irredHwVec n ν ∈ superPolyParityGrading n ((ellCoeff n ν : ℕ) : ZMod 2) := by
  rw [irredHwVec_def]
  have hp := harmHwVec_isHomogeneous_parity n (ν.1 - ν.2) hν.2
  rw [min_comm, ← ellCoeff_def] at hp
  exact rSqOp_pow_mapsTo_parity n ν.2 hp

/-- Each summand `V_ν` is an `osp(1|2n)`-submodule of `SuperPoly n`. -/
theorem irredSummand_isOspSubmodule (n : ℕ) (ν : ℕ × ℕ) :
    IsOspSubmodule n (irredSummand n ν) := by
  intro X v hv
  obtain ⟨h, hh, rfl⟩ := mem_irredSummand_iff.mp hv
  rw [rSqOp_pow_apply_comm_osp, mem_irredSummand_iff]
  exact ⟨glAction n X.1 h, harmonicHomog_isOspSubmodule n (ν.1 - ν.2) X hh, rfl⟩

/-- For `ν ∈ Λ_n^*`, `V_ν` is an irreducible `osp(1|2n)`-module. -/
theorem irredSummand_isIrreducibleOspModule {n : ℕ} {ν : ℕ × ℕ} (hν : IsDualLambda n ν) :
    IsIrreducibleOspModule n (irredSummand n ν) := by
  refine ⟨irredSummand_isOspSubmodule n ν, fun hbot ↦ irredHwVec_ne_zero n ν
    ((Submodule.mem_bot ℂ).mp (hbot ▸ irredHwVec_mem_irredSummand hν)), fun W hWle hWosp ↦ ?_⟩
  let U : Submodule ℂ (SuperPoly n) := Submodule.comap (rSqOp n ^ ν.2) W
  have hUle : U ≤ harmonicHomog n (ν.1 - ν.2) := by
    intro h hh
    obtain ⟨h', hh', heq⟩ := mem_irredSummand_iff.mp (hWle hh)
    exact (rSqOp_pow_injective n ν.2 heq) ▸ hh'
  have hUosp : IsOspSubmodule n U := fun X h hh ↦ by
    change (rSqOp n ^ ν.2) (glAction n X.1 h) ∈ W
    rw [← rSqOp_pow_apply_comm_osp]
    exact hWosp X hh
  rcases (harmonicHomog_isIrreducibleOspModule n (ν.1 - ν.2) hν.2).2.2 U hUle hUosp with
    hUbot | hUtop
  · left
    rw [eq_bot_iff]
    intro w hw
    obtain ⟨h, _, rfl⟩ := mem_irredSummand_iff.mp (hWle hw)
    have hh0 : h = 0 := (Submodule.mem_bot ℂ).mp (hUbot ▸ (show h ∈ U from hw))
    rw [hh0, map_zero]
    exact zero_mem ⊥
  · right
    refine le_antisymm hWle fun v hv ↦ ?_
    obtain ⟨h, hh, rfl⟩ := mem_irredSummand_iff.mp hv
    change h ∈ U
    rw [hUtop]
    exact hh

/-- For `ν ∈ Λ_n^*`, `V_ν` is an irreducible `osp(1|2n)`-module of highest weight
`fundamentalWeight n (ellCoeff n ν)`. -/
theorem irredSummand_isHighestWeightOspModule {n : ℕ} {ν : ℕ × ℕ} (hν : IsDualLambda n ν) :
    IsHighestWeightOspModule n (fundamentalWeight n (ellCoeff n ν)) (irredSummand n ν) :=
  ⟨irredSummand_isIrreducibleOspModule hν, irredHwVec n ν,
    irredHwVec_mem_irredSummand hν, irredHwVec_isHighestWeightVec hν⟩

/-- For `ν ∈ Λ_n^*`, `V_ν` is nonzero. -/
theorem irredSummand_ne_bot {n : ℕ} {ν : ℕ × ℕ} (hν : IsDualLambda n ν) :
    irredSummand n ν ≠ ⊥ :=
  (irredSummand_isIrreducibleOspModule hν).2.1

private lemma irredSummand_decomp_and_unique (n k : ℕ) :
    (∀ u ∈ superPolyHomog n k, ∃ w : ↥(dualPartSet k n) → SuperPoly n,
      (∀ ν, w ν ∈ irredSummand n ν.1) ∧ u = ∑ ν, w ν) ∧
    (∀ w : ↥(dualPartSet k n) → SuperPoly n,
      (∀ ν, w ν ∈ irredSummand n ν.1) → (∑ ν, w ν = 0) → ∀ ν, w ν = 0) := by
  classical
  let e : ↥(dualPartSet k n) → Fin (k / 2 + 1) := fun ν ↦
    ⟨ν.1.2, by have h := mem_dualPartSet_iff_sub_le.mp ν.2; omega⟩
  have he_inj : Function.Injective e := fun ν₁ ν₂ h ↦ by
    have h1 := mem_dualPartSet_iff_sub_le.mp ν₁.2
    have h2 := mem_dualPartSet_iff_sub_le.mp ν₂.2
    have hsnd : ν₁.1.2 = ν₂.1.2 := congrArg Fin.val h
    exact Subtype.ext (Prod.ext (by omega) hsnd)
  constructor
  · intro u hu
    obtain ⟨h, hh_mem, hu_eq⟩ := (fischer_decomp_and_unique n k).1 u hu
    let w : ↥(dualPartSet k n) → SuperPoly n := fun ν ↦ (rSqOp n ^ ν.1.2) (h (e ν))
    refine ⟨w, fun ν ↦ ?_, ?_⟩
    · rw [mem_irredSummand_iff]
      have hν := mem_dualPartSet_iff_sub_le.mp ν.2
      exact ⟨h (e ν), (show k - 2 * (e ν).val = ν.1.1 - ν.1.2 by dsimp only [e]; omega) ▸
        hh_mem (e ν), rfl⟩
    · rw [hu_eq, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
      · rw [Finset.sum_image (fun a _ b _ hab ↦ he_inj hab)]
      · intro j _ hj_not
        have hgt : 2 * n + 1 < k - 2 * j.val := by
          by_contra hle
          have hj := j.isLt
          have hmem : (k - j.val, j.val) ∈ dualPartSet k n := by
            rw [mem_dualPartSet_iff_sub_le]
            exact ⟨by omega, by omega, by omega⟩
          exact hj_not (Finset.mem_image.mpr ⟨⟨(k - j.val, j.val), hmem⟩, Finset.mem_univ _,
            Fin.ext rfl⟩)
        have hh0 : h j = 0 :=
          (Submodule.mem_bot ℂ).mp (harmonicHomog_eq_bot_of_gt n (k - 2 * j.val) hgt ▸ hh_mem j)
        rw [hh0, map_zero]
  · intro w hw hsum
    have hcoeff (j : Fin (k / 2 + 1)) : ∃ h ∈ harmonicHomog n (k - 2 * j.val),
        (rSqOp n ^ j.val) h =
          if hj : (k - j.val, j.val) ∈ dualPartSet k n then w ⟨(k - j.val, j.val), hj⟩ else 0 := by
      by_cases hj : (k - j.val, j.val) ∈ dualPartSet k n
      · obtain ⟨h, hh, heq⟩ := mem_irredSummand_iff.mp (hw ⟨(k - j.val, j.val), hj⟩)
        have hdeg : (k - j.val) - j.val = k - 2 * j.val := by omega
        exact ⟨h, hdeg ▸ hh, by simp only [hj, ↓reduceDIte, heq]⟩
      · exact ⟨0, zero_mem _, by simp only [hj, ↓reduceDIte, map_zero]⟩
    choose h hh_mem hh_eq using hcoeff
    have hsum' : (∑ j : Fin (k / 2 + 1), (rSqOp n ^ j.val) (h j)) = 0 := by
      simp_rw [hh_eq]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
      · rw [Finset.sum_image (fun a _ b _ hab ↦ he_inj hab)]
        refine (Finset.sum_congr rfl fun ν _ ↦ ?_).trans hsum
        have hν := mem_dualPartSet_iff_sub_le.mp ν.2
        have heq : (k - (e ν).val, (e ν).val) = ν.1 := Prod.ext (by dsimp only [e]; omega) rfl
        have hmem : (k - (e ν).val, (e ν).val) ∈ dualPartSet k n := heq ▸ ν.2
        simp only [hmem, ↓reduceDIte]
        exact congrArg w (Subtype.ext heq)
      · intro j _ hj_not
        have hnot : (k - j.val, j.val) ∉ dualPartSet k n := fun hmem ↦
          hj_not (Finset.mem_image.mpr ⟨⟨(k - j.val, j.val), hmem⟩, Finset.mem_univ _,
            Fin.ext rfl⟩)
        simp only [hnot, ↓reduceDIte]
    have h0 := (fischer_decomp_and_unique n k).2 h hh_mem hsum'
    intro ν
    have hν := mem_dualPartSet_iff_sub_le.mp ν.2
    have heq : (k - (e ν).val, (e ν).val) = ν.1 := Prod.ext (by dsimp only [e]; omega) rfl
    have hmem : (k - (e ν).val, (e ν).val) ∈ dualPartSet k n := heq ▸ ν.2
    have hjeq := hh_eq (e ν)
    simp only [h0 (e ν), map_zero, hmem, ↓reduceDIte] at hjeq
    exact (congrArg w (Subtype.ext heq)).symm.trans hjeq.symm

/-- Internal direct-sum decomposition `𝒫^k(V) = ⨁_{ν ∈ Λ_n^*(k)} V_ν`. -/
theorem irredSummand_isInternal (n k : ℕ) :
    DirectSum.IsInternal
      (fun ν : dualPartSet k n ↦
        (irredSummand n ν.1).comap (superPolyHomog n k).subtype) := by
  classical
  let G : ↥(dualPartSet k n) → Submodule ℂ ↥(superPolyHomog n k) := fun ν ↦
    (irredSummand n ν.1).comap (superPolyHomog n k).subtype
  have hcoe_sum (x : ⨁ ν : dualPartSet k n, G ν) :
      ((DirectSum.coeAddMonoidHom G x : ↥(superPolyHomog n k)) : SuperPoly n) =
        ∑ ν : dualPartSet k n, ((x ν : ↥(superPolyHomog n k)) : SuperPoly n) := by
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
    have hsub : (∑ ν ∈ x.support, (x ν : ↥(superPolyHomog n k))) =
        ∑ ν : dualPartSet k n, (x ν : ↥(superPolyHomog n k)) :=
      Finset.sum_subset (Finset.subset_univ _) fun ν _ hν ↦ by
        rw [DFinsupp.notMem_support_iff.mp hν]; rfl
    rw [hsub, Submodule.coe_sum]
  constructor
  · intro x y hxy
    have hsum : (∑ ν : dualPartSet k n,
        (((x ν : ↥(superPolyHomog n k)) : SuperPoly n) -
          ((y ν : ↥(superPolyHomog n k)) : SuperPoly n))) = 0 := by
      rw [Finset.sum_sub_distrib, ← hcoe_sum x, ← hcoe_sum y, hxy, sub_self]
    have h0 := (irredSummand_decomp_and_unique n k).2
      (fun ν ↦ ((x ν : ↥(superPolyHomog n k)) : SuperPoly n) -
        ((y ν : ↥(superPolyHomog n k)) : SuperPoly n))
      (fun ν ↦ sub_mem (x ν).2 (y ν).2) hsum
    ext ν
    exact sub_eq_zero.mp (h0 ν)
  · rintro ⟨u, hu⟩
    obtain ⟨w, hw_mem, hu_eq⟩ := (irredSummand_decomp_and_unique n k).1 u hu
    have hw_hom (ν : dualPartSet k n) : w ν ∈ superPolyHomog n k := by
      have h := mem_dualPartSet_iff.mp ν.2
      exact h.2.1 ▸ irredSummand_le_superPolyHomog h.1 (hw_mem ν)
    let x : ⨁ ν : dualPartSet k n, G ν :=
      ∑ ν : dualPartSet k n, DirectSum.of (fun ν ↦ ↥(G ν)) ν ⟨⟨w ν, hw_hom ν⟩, hw_mem ν⟩
    refine ⟨x, Subtype.ext ?_⟩
    change ((DirectSum.coeAddMonoidHom G x : ↥(superPolyHomog n k)) : SuperPoly n) = u
    rw [map_sum, Submodule.coe_sum, hu_eq]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [DirectSum.coeAddMonoidHom_of]

/-- Homogeneous space `𝒫^k(V)` expressed as the supremum of the irreducible summands `V_ν`
over `ν ∈ dualPartSet k n`. -/
theorem superPolyHomog_eq_iSup_irredSummand (n k : ℕ) :
    superPolyHomog n k = ⨆ ν ∈ dualPartSet k n, irredSummand n ν := by
  refine le_antisymm ?_ (iSup₂_le fun ν hν ↦ ?_)
  · intro u hu
    obtain ⟨w, hw_mem, hu_eq⟩ := (irredSummand_decomp_and_unique n k).1 u hu
    rw [hu_eq]
    refine Submodule.sum_mem _ fun ν _ ↦ ?_
    exact Submodule.mem_iSup_of_mem ν.1 (Submodule.mem_iSup_of_mem ν.2 (hw_mem ν))
  · have h := mem_dualPartSet_iff.mp hν
    exact h.2.1 ▸ irredSummand_le_superPolyHomog h.1

/-! ### Action of Casimir, Euler, and UEA central basis elements on `V_ν` (Remark 3.7) -/

/-- The Casimir operator acts on `V_ν` (`ν ∈ Λ_n^*`) by the scalar
`(2n + 1) ℓ_ν - ℓ_ν^2`. -/
theorem casimirOp_apply_mem_irredSummand {n : ℕ} {ν : ℕ × ℕ} (hν : IsDualLambda n ν)
    {v : SuperPoly n} (hv : v ∈ irredSummand n ν) :
    casimirOp n v =
      ((2 * (n : ℂ) + 1) * (ellCoeff n ν : ℂ) - (ellCoeff n ν : ℂ) ^ 2) • v := by
  set c : ℂ := (2 * (n : ℂ) + 1) * (ellCoeff n ν : ℂ) - (ellCoeff n ν : ℂ) ^ 2
  have hw_pos := irredHwVec_isAnnihilatedByPosRoots hν
  have hw_wt := irredHwVec_isWeightVec hν
  have hcw : casimirOp n (irredHwVec n ν) = c • irredHwVec n ν :=
    casimirOp_apply_of_fundamentalWeight (ellCoeff_le n ν)
      (fun i ↦ by simpa only [fundamentalWeight_def] using hw_wt i)
      hw_pos.1 hw_pos.ospB_apply hw_pos.2.2.2
  let W : Submodule ℂ (SuperPoly n) :=
    LinearMap.ker (casimirOp n - c • LinearMap.id) ⊓ irredSummand n ν
  have hWosp : IsOspSubmodule n W := fun X u hu ↦ by
    refine ⟨?_, irredSummand_isOspSubmodule n ν X hu.2⟩
    have hu_eq : casimirOp n u = c • u := sub_eq_zero.mp hu.1
    change casimirOp n (glAction n X.1 u) - c • glAction n X.1 u = 0
    have hcomm := LinearMap.congr_fun (casimirOp_comm_osp n X) u
    simp only [mul_apply_eq_comp] at hcomm
    rw [hcomm, hu_eq, map_smul, sub_self]
  have hWne : W ≠ ⊥ := fun hbot ↦ irredHwVec_ne_zero n ν ((Submodule.mem_bot ℂ).mp
    (hbot ▸ (show irredHwVec n ν ∈ W from
      ⟨sub_eq_zero.mpr hcw, irredHwVec_mem_irredSummand hν⟩)))
  have hWeq : W = irredSummand n ν :=
    ((irredSummand_isIrreducibleOspModule hν).2.2 W inf_le_right hWosp).resolve_left hWne
  exact sub_eq_zero.mp (hWeq ▸ hv).1

/-- The Euler operator acts on `V_ν` (`ν.2 ≤ ν.1`) by the scalar `ν₁ + ν₂`. -/
theorem eulerOp_apply_mem_irredSummand {n : ℕ} {ν : ℕ × ℕ} (hν : ν.2 ≤ ν.1)
    {v : SuperPoly n} (hv : v ∈ irredSummand n ν) :
    eulerOp n v = ((ν.1 + ν.2 : ℕ) : ℂ) • v :=
  eulerOp_apply_of_mem_homog (irredSummand_le_superPolyHomog hν hv)

/-- The central UEA basis element `C^{μ₂} Z^{μ₁ - μ₂}` acts on `V_ν` (`ν ∈ Λ_n^*`) by the scalar
`λ_{μ, ν}(n)`. -/
theorem basisElemUEA_apply_mem_irredSummand {n : ℕ} {μ ν : ℕ × ℕ} (hν : IsDualLambda n ν)
    {v : SuperPoly n} (hv : v ∈ irredSummand n ν) :
    (ueaToPolyDiff n (basisElemUEA n μ) : Module.End ℂ (SuperPoly n)) v =
      Polynomial.aeval (n : ℂ) (lambdaEntryPoly n μ ν) • v :=
  basisElemUEA_apply_of_eigenvector μ ν
    (casimirOp_apply_mem_irredSummand hν hv) (eulerOp_apply_mem_irredSummand hν.1 hv)

/-! ### Parity-evenness of `𝒫𝒟(V)^𝔤` and Schur's lemma on `V_ν` -/

/-- Uniqueness of highest-weight vectors of weight `fundamentalWeight n (ellCoeff n ν)` inside
`𝒫^{ν₁ + ν₂}(V)`: every such vector is a scalar multiple of `irredHwVec n ν`. -/
theorem eq_smul_irredHwVec_of_hw_mem_homog {n : ℕ} {ν : ℕ × ℕ} (hν : IsDualLambda n ν)
    {v : SuperPoly n} (hv : v ∈ superPolyHomog n (ν.1 + ν.2))
    (hwt : IsWeightVec n (fundamentalWeight n (ellCoeff n ν)) v)
    (hpos : IsAnnihilatedByPosRoots n v) :
    ∃ c : ℂ, v = c • irredHwVec n ν := by
  classical
  set k := ν.1 + ν.2
  have hν_mem : ν ∈ dualPartSet k n :=
    mem_dualPartSet_iff_sub_le.mpr ⟨hν.1, rfl, hν.2⟩
  obtain ⟨comp, hcomp_mem, hv_sum⟩ := (irredSummand_decomp_and_unique n k).1 v hv
  have hcomp_eig (X : Osp n) (a : ℂ) (hXa : glAction n X.1 v = a • v) (μ : ↥(dualPartSet k n)) :
      glAction n X.1 (comp μ) = a • comp μ := by
    refine sub_eq_zero.mp ((irredSummand_decomp_and_unique n k).2
      (fun μ' ↦ glAction n X.1 (comp μ') - a • comp μ')
      (fun μ' ↦ sub_mem (irredSummand_isOspSubmodule n μ'.1 X (hcomp_mem μ'))
        (Submodule.smul_mem _ _ (hcomp_mem μ'))) ?_ μ)
    rw [Finset.sum_sub_distrib, ← map_sum, ← Finset.smul_sum, ← hv_sum, hXa, sub_self]
  have hcomp_wt (μ : ↥(dualPartSet k n)) :
      IsWeightVec n (fundamentalWeight n (ellCoeff n ν)) (comp μ) :=
    fun i ↦ hcomp_eig (cartanH n i) _ (hwt i) μ
  have hcomp_pos (μ : ↥(dualPartSet k n)) : IsAnnihilatedByPosRoots n (comp μ) :=
    ⟨fun i j hij ↦ by simpa using hcomp_eig (ospA n i j) 0 (by simpa using hpos.1 i j hij) μ,
      fun i ↦ by simpa using hcomp_eig (ospBDiag n i) 0 (by simpa using hpos.2.1 i) μ,
      fun i j hij ↦ by simpa using hcomp_eig (ospB n i j) 0 (by simpa using hpos.2.2.1 i j hij) μ,
      fun i ↦ by simpa using hcomp_eig (ospP n i) 0 (by simpa using hpos.2.2.2 i) μ⟩
  have hpull (μ : ↥(dualPartSet k n)) :
      ∃ h ∈ harmonicHomog n (μ.1.1 - μ.1.2), (rSqOp n ^ μ.1.2) h = comp μ ∧
        IsWeightVec n (fundamentalWeight n (ellCoeff n ν)) h ∧
        IsAnnihilatedByPosRoots n h := by
    obtain ⟨h, hh, heq⟩ := mem_irredSummand_iff.mp (hcomp_mem μ)
    refine ⟨h, hh, heq, fun i ↦ ?_, ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩⟩
    · apply rSqOp_pow_injective n μ.1.2
      rw [← rSqOp_pow_apply_comm_osp, heq, map_smul, heq, hcomp_wt μ i]
    · apply rSqOp_pow_injective n μ.1.2
      rw [← rSqOp_pow_apply_comm_osp, heq, map_zero, (hcomp_pos μ).1 i j hij]
    · apply rSqOp_pow_injective n μ.1.2
      rw [← rSqOp_pow_apply_comm_osp, heq, map_zero, (hcomp_pos μ).2.1 i]
    · apply rSqOp_pow_injective n μ.1.2
      rw [← rSqOp_pow_apply_comm_osp, heq, map_zero, (hcomp_pos μ).2.2.1 i j hij]
    · apply rSqOp_pow_injective n μ.1.2
      rw [← rSqOp_pow_apply_comm_osp, heq, map_zero, (hcomp_pos μ).2.2.2 i]
  have hcomp_zero (μ : ↥(dualPartSet k n)) (hne : μ ≠ ⟨ν, hν_mem⟩) : comp μ = 0 := by
    obtain ⟨h, hh, heq, h_wt, h_pos⟩ := hpull μ
    have hμ_sub := mem_dualPartSet_iff_sub_le.mp μ.2
    have hne_val : ν ≠ μ.1 := fun h' ↦ hne (Subtype.ext h'.symm)
    have hne_ell : ellCoeff n ν ≠ ellCoeff n μ.1 :=
      ellCoeff_ne_of_ne_of_partSize_eq
        (dualPartSet_subset_dualLambdaSet le_rfl hν_mem)
        (dualPartSet_subset_dualLambdaSet le_rfl μ.2)
        hne_val hμ_sub.2.1.symm
    have hh0 : h = 0 := (eq_smul_harmHwVec_of_weight_fundamental hμ_sub.2.2 (ellCoeff_le n ν)
      hh h_wt h_pos).2 (by rw [min_comm, ← ellCoeff_def]; exact hne_ell)
    rw [← heq, hh0, map_zero]
  obtain ⟨h, hh, heq, h_wt, h_pos⟩ := hpull ⟨ν, hν_mem⟩
  obtain ⟨c, hc⟩ := (eq_smul_harmHwVec_of_weight_fundamental hν.2 (ellCoeff_le n ν)
    hh h_wt h_pos).1 (by rw [min_comm, ← ellCoeff_def])
  refine ⟨c, ?_⟩
  rw [hv_sum, Finset.sum_eq_single ⟨ν, hν_mem⟩ (fun μ _ hne ↦ hcomp_zero μ hne)
    (fun hna ↦ absurd (Finset.mem_univ _) hna), ← heq, hc, map_smul, irredHwVec_def]

private lemma eq_zero_of_mem_parity_and_add_one {n : ℕ} {p : ZMod 2} {u : SuperPoly n}
    (h0 : u ∈ superPolyParityGrading n p) (h1 : u ∈ superPolyParityGrading n (p + 1)) :
    u = 0 := by
  apply (superPolyBasis n).repr.injective
  ext q
  rw [map_zero, Finsupp.zero_apply]
  by_contra hq
  have hp0 := (mem_superPolyParityGrading_iff.mp h0) q hq
  have hp1 := (mem_superPolyParityGrading_iff.mp h1) q hq
  have h10 : (1 : ZMod 2) = 0 := by
    have h := hp0.symm.trans hp1
    simpa using congrArg (fun z ↦ z - p) h.symm
  exact (by decide : (1 : ZMod 2) ≠ 0) h10

/-- Every `𝔤`-invariant polynomial differential operator has vanishing odd parity component. -/
theorem polyDiffInvariant_oddPart_eq_zero {n : ℕ} {D : PolyDiffOp n}
    (hD : D ∈ polyDiffInvariant n) :
    Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n) 1
      (D : Module.End ℂ (SuperPoly n)) = 0 := by
  classical
  set D₁ : Module.End ℂ (SuperPoly n) :=
    Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n) 1
      (D : Module.End ℂ (SuperPoly n))
  have hinv := mem_polyDiffInvariant_iff.mp hD
  have hcomm_even : ∀ {x : Gosp n}, x ∈ gospGrading n 0 →
      ∀ u : SuperPoly n, D₁ (gospAction n x u) = gospAction n x (D₁ u) := by
    intro x hx u
    have hsc := (hinv 0 x hx).2
    rw [Superalgebra.supercommutator_zero_right] at hsc
    have h := sub_eq_zero.mp (LinearMap.congr_fun hsc u)
    simpa only [mul_apply_eq_comp] using h
  have hcomm_odd : ∀ {x : Gosp n}, x ∈ gospGrading n 1 →
      ∀ u : SuperPoly n, D₁ (gospAction n x u) = -gospAction n x (D₁ u) := by
    intro x hx u
    have hsc := (hinv 1 x hx).2
    rw [Superalgebra.supercommutator_one_one] at hsc
    have h := eq_neg_of_add_eq_zero_left (LinearMap.congr_fun hsc u)
    simpa only [mul_apply_eq_comp] using h
  have hD₁_euler (u : SuperPoly n) : D₁ (eulerOp n u) = eulerOp n (D₁ u) := by
    have h := hcomm_even (mem_gospGrading_zero_iff.mpr (zero_mem _) :
      ((1, 0) : Gosp n) ∈ gospGrading n 0) u
    simpa [gospAction_apply] using h
  have hD₁_osp_even {X : Osp n} (hX : X ∈ ospGrading n 0) (u : SuperPoly n) :
      D₁ (glAction n X.1 u) = glAction n X.1 (D₁ u) := by
    have h := hcomm_even (mem_gospGrading_zero_iff.mpr hX : ((0, X) : Gosp n) ∈ gospGrading n 0) u
    simpa [gospAction_apply] using h
  have hD₁_osp_odd {X : Osp n} (hX : X ∈ ospGrading n 1) (u : SuperPoly n) :
      D₁ (glAction n X.1 u) = -glAction n X.1 (D₁ u) := by
    have h := hcomm_odd
      (mem_gospGrading_one_iff.mpr ⟨rfl, hX⟩ : ((0, X) : Gosp n) ∈ gospGrading n 1) u
    simpa [gospAction_apply] using h
  have hD₁_irred : ∀ {ν : ℕ × ℕ}, IsDualLambda n ν → irredSummand n ν ≤ LinearMap.ker D₁ := by
    intro ν hν
    set w := irredHwVec n ν
    have hw_hom : w ∈ superPolyHomog n (ν.1 + ν.2) :=
      irredSummand_le_superPolyHomog hν.1 (irredHwVec_mem_irredSummand hν)
    have hD₁w_hom : D₁ w ∈ superPolyHomog n (ν.1 + ν.2) := by
      rw [mem_superPolyHomog_iff_eulerOp, ← hD₁_euler, eulerOp_apply_of_mem_homog hw_hom, map_smul]
    have hD₁w_wt : IsWeightVec n (fundamentalWeight n (ellCoeff n ν)) (D₁ w) := fun i ↦ by
      rw [← hD₁_osp_even (cartanH_mem_ospGrading n i), irredHwVec_isWeightVec hν i, map_smul]
    have hD₁w_pos : IsAnnihilatedByPosRoots n (D₁ w) := by
      have hp := irredHwVec_isAnnihilatedByPosRoots hν
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · rw [← hD₁_osp_even (ospA_mem_ospGrading n i j), hp.1 i j hij, map_zero]
      · rw [← hD₁_osp_even (ospBDiag_mem_ospGrading n i), hp.2.1 i, map_zero]
      · rw [← hD₁_osp_even (ospB_mem_ospGrading n i j), hp.2.2.1 i j hij, map_zero]
      · have h := hD₁_osp_odd (ospP_mem_ospGrading n i) w
        rw [hp.2.2.2 i, map_zero] at h
        exact neg_eq_zero.mp h.symm
    obtain ⟨c, hc⟩ := eq_smul_irredHwVec_of_hw_mem_homog hν hD₁w_hom hD₁w_wt hD₁w_pos
    have hD₁w_zero : D₁ w = 0 := by
      have hpar0 : D₁ w ∈ superPolyParityGrading n ((ellCoeff n ν : ℕ) : ZMod 2) :=
        hc ▸ Submodule.smul_mem _ c (irredHwVec_isHomogeneous_parity hν)
      have hpar1 : D₁ w ∈ superPolyParityGrading n (((ellCoeff n ν : ℕ) : ZMod 2) + 1) :=
        TauCeti.LinearMap.isHomogeneous_def.mp
          (Superalgebra.isHomogeneous_homogeneousPart
            (superPolyParityGrading n) (superPolyParityGrading n) 1
            (D : Module.End ℂ (SuperPoly n))) _ _ (irredHwVec_isHomogeneous_parity hν)
      exact eq_zero_of_mem_parity_and_add_one hpar0 hpar1
    let K : Submodule ℂ (SuperPoly n) := LinearMap.ker D₁ ⊓ irredSummand n ν
    have hKosp : IsOspSubmodule n K := fun X u hu ↦ by
      refine ⟨?_, irredSummand_isOspSubmodule n ν X hu.2⟩
      change D₁ (glAction n X.1 u) = 0
      rw [osp_eq_decomp_zero_add_one X, Submodule.coe_add, map_add, LinearMap.add_apply, map_add,
        hD₁_osp_even (DirectSum.decompose (ospGrading n) X 0).2,
        hD₁_osp_odd (DirectSum.decompose (ospGrading n) X 1).2,
        hu.1, map_zero, map_zero, neg_zero, add_zero]
    have hKne : K ≠ ⊥ := fun hbot ↦ irredHwVec_ne_zero n ν
      ((Submodule.mem_bot ℂ).mp (hbot ▸ (show w ∈ K from
        ⟨hD₁w_zero, irredHwVec_mem_irredSummand hν⟩)))
    have hKeq : K = irredSummand n ν :=
      ((irredSummand_isIrreducibleOspModule hν).2.2 K inf_le_right hKosp).resolve_left hKne
    exact hKeq ▸ inf_le_left
  refine LinearMap.ext fun p ↦ ?_
  rw [LinearMap.zero_apply, ← sum_homogProj n p, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hle : superPolyHomog n k ≤ LinearMap.ker D₁ := by
    rw [superPolyHomog_eq_iSup_irredSummand n k]
    refine iSup₂_le fun ν hν ↦ hD₁_irred ?_
    have h := mem_dualPartSet_iff_sub_le.mp hν
    exact ⟨h.1, h.2.2⟩
  exact hle ((homogProj_apply n k p) ▸ (DirectSum.decompose (superPolyHomog n) p k).2)

/-- Every `𝔤`-invariant polynomial differential operator is even (`0`-homogeneous for parity). -/
theorem polyDiffInvariant_isHomogeneous_zero {n : ℕ} {D : PolyDiffOp n}
    (hD : D ∈ polyDiffInvariant n) :
    TauCeti.LinearMap.IsHomogeneous (D : Module.End ℂ (SuperPoly n))
      (superPolyParityGrading n) (superPolyParityGrading n) 0 := by
  have hsum := Superalgebra.homogeneousPart_zero_add_homogeneousPart_one
    (superPolyParityGrading n) (superPolyParityGrading n) (D : Module.End ℂ (SuperPoly n))
  rw [polyDiffInvariant_oddPart_eq_zero hD, add_zero] at hsum
  exact hsum ▸ Superalgebra.isHomogeneous_homogeneousPart
    (superPolyParityGrading n) (superPolyParityGrading n) 0 (D : Module.End ℂ (SuperPoly n))

/-- Every `𝔤`-invariant polynomial differential operator commutes with the action of all of
`𝔤 = 𝔤𝔬𝔰𝔭(1|2n)`. -/
theorem polyDiffInvariant_comm_gosp {n : ℕ} {D : PolyDiffOp n}
    (hD : D ∈ polyDiffInvariant n) (x : Gosp n) :
    (D : Module.End ℂ (SuperPoly n)) ∘ₗ gospAction n x =
      gospAction n x ∘ₗ (D : Module.End ℂ (SuperPoly n)) := by
  have heven := polyDiffInvariant_isHomogeneous_zero hD
  have hP0 : Superalgebra.homogeneousPart (superPolyParityGrading n)
      (superPolyParityGrading n) 0 (D : Module.End ℂ (SuperPoly n)) =
      (D : Module.End ℂ (SuperPoly n)) :=
    Superalgebra.homogeneousPart_of_isHomogeneous
      (superPolyParityGrading n) (superPolyParityGrading n) heven
  have hhom : ∀ (d : ZMod 2) (y : Gosp n), y ∈ gospGrading n d →
      (D : Module.End ℂ (SuperPoly n)) ∘ₗ gospAction n y =
        gospAction n y ∘ₗ (D : Module.End ℂ (SuperPoly n)) := fun d y hy ↦ by
    have hsc := (mem_polyDiffInvariant_iff.mp hD d y hy).1
    rw [hP0, Superalgebra.supercommutator_zero_left] at hsc
    exact sub_eq_zero.mp hsc
  have hdecomp := Superalgebra.proj_zero_add_proj_one (gospGrading n) x
  rw [← hdecomp, map_add, LinearMap.comp_add, LinearMap.add_comp,
    hhom 0 _ (Superalgebra.proj_mem (gospGrading n) 0 x),
    hhom 1 _ (Superalgebra.proj_mem (gospGrading n) 1 x)]

/-- Schur's lemma for `osp(1|2n)`-intertwiners preserving `𝒫^k(V)`: any linear map preserving
`𝒫^k(V)` and commuting with `osp(1|2n)` on `𝒫^k(V)` acts by a scalar on each `V_ν`
(`ν ∈ dualPartSet k n`). -/
theorem osp_intertwiner_maps_irredSummand_eq_smul {n k : ℕ} {T : Module.End ℂ (SuperPoly n)}
    (hT_hom : ∀ v ∈ superPolyHomog n k, T v ∈ superPolyHomog n k)
    (hT_comm : ∀ (X : Osp n) (v : SuperPoly n), v ∈ superPolyHomog n k →
      T (glAction n X.1 v) = glAction n X.1 (T v))
    {ν : ℕ × ℕ} (hν : ν ∈ dualPartSet k n) :
    ∃ c : ℂ, ∀ v ∈ irredSummand n ν, T v = c • v := by
  have hν_sub := mem_dualPartSet_iff_sub_le.mp hν
  have hν_dl : IsDualLambda n ν := ⟨hν_sub.1, hν_sub.2.2⟩
  have hk : ν.1 + ν.2 = k := hν_sub.2.1
  set w := irredHwVec n ν
  have hw_mem : w ∈ irredSummand n ν := irredHwVec_mem_irredSummand hν_dl
  have hw_hom : w ∈ superPolyHomog n k := hk ▸ irredSummand_le_superPolyHomog hν_dl.1 hw_mem
  have hTw_hom : T w ∈ superPolyHomog n (ν.1 + ν.2) := hk.symm ▸ hT_hom w hw_hom
  have hTw_wt : IsWeightVec n (fundamentalWeight n (ellCoeff n ν)) (T w) := fun i ↦ by
    rw [← hT_comm (cartanH n i) w hw_hom, irredHwVec_isWeightVec hν_dl i, map_smul]
  have hTw_pos : IsAnnihilatedByPosRoots n (T w) := by
    have hp := irredHwVec_isAnnihilatedByPosRoots hν_dl
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [← hT_comm (ospA n i j) w hw_hom, hp.1 i j hij, map_zero]
    · rw [← hT_comm (ospBDiag n i) w hw_hom, hp.2.1 i, map_zero]
    · rw [← hT_comm (ospB n i j) w hw_hom, hp.2.2.1 i j hij, map_zero]
    · rw [← hT_comm (ospP n i) w hw_hom, hp.2.2.2 i, map_zero]
  obtain ⟨c, hc⟩ := eq_smul_irredHwVec_of_hw_mem_homog hν_dl hTw_hom hTw_wt hTw_pos
  refine ⟨c, ?_⟩
  let W : Submodule ℂ (SuperPoly n) := LinearMap.ker (T - c • LinearMap.id) ⊓ irredSummand n ν
  have hWosp : IsOspSubmodule n W := fun X u hu ↦ by
    refine ⟨?_, irredSummand_isOspSubmodule n ν X hu.2⟩
    have hu_hom : u ∈ superPolyHomog n k := hk ▸ irredSummand_le_superPolyHomog hν_dl.1 hu.2
    have hu_eq : T u = c • u := sub_eq_zero.mp hu.1
    change T (glAction n X.1 u) - c • glAction n X.1 u = 0
    rw [hT_comm X u hu_hom, hu_eq, map_smul, sub_self]
  have hWne : W ≠ ⊥ := fun hbot ↦ irredHwVec_ne_zero n ν
    ((Submodule.mem_bot ℂ).mp (hbot ▸ (show w ∈ W from ⟨sub_eq_zero.mpr hc, hw_mem⟩)))
  have hWeq : W = irredSummand n ν :=
    ((irredSummand_isIrreducibleOspModule hν_dl).2.2 W inf_le_right hWosp).resolve_left hWne
  intro v hv
  exact sub_eq_zero.mp (hWeq ▸ hv).1

/-- Schur's lemma on `V_ν`: every `𝔤`-invariant polynomial differential operator acts by a
unique scalar on each irreducible summand `V_ν` (`ν ∈ Λ_n^*`). -/
theorem polyDiffInvariant_existsUnique_scalar {n : ℕ} {D : PolyDiffOp n}
    (hD : D ∈ polyDiffInvariant n) {ν : ℕ × ℕ} (hν : IsDualLambda n ν) :
    ∃! c : ℂ, ∀ v ∈ irredSummand n ν, (D : Module.End ℂ (SuperPoly n)) v = c • v := by
  set k := ν.1 + ν.2
  have hν_mem : ν ∈ dualPartSet k n := mem_dualPartSet_iff_sub_le.mpr ⟨hν.1, rfl, hν.2⟩
  have hD_hom : ∀ v ∈ superPolyHomog n k,
      (D : Module.End ℂ (SuperPoly n)) v ∈ superPolyHomog n k := fun v hv ↦ by
    rw [mem_superPolyHomog_iff_eulerOp]
    have hcomm := LinearMap.congr_fun (polyDiffInvariant_comm_gosp hD (1, 0)) v
    simp only [LinearMap.comp_apply, gospAction_apply, one_smul, Submodule.coe_zero,
      map_zero, add_zero] at hcomm
    rw [← hcomm, eulerOp_apply_of_mem_homog hv, map_smul]
  have hD_comm : ∀ (X : Osp n) (v : SuperPoly n), v ∈ superPolyHomog n k →
      (D : Module.End ℂ (SuperPoly n)) (glAction n X.1 v) =
        glAction n X.1 ((D : Module.End ℂ (SuperPoly n)) v) := fun X v _ ↦ by
    have hcomm := LinearMap.congr_fun (polyDiffInvariant_comm_gosp hD (0, X)) v
    simpa only [LinearMap.comp_apply, gospAction_apply, zero_smul, zero_add] using hcomm
  obtain ⟨c, hc⟩ := osp_intertwiner_maps_irredSummand_eq_smul hD_hom hD_comm hν_mem
  refine ⟨c, hc, fun c' hc' ↦ ?_⟩
  have hw := irredHwVec_mem_irredSummand hν
  exact smul_left_injective ℂ (irredHwVec_ne_zero n ν) ((hc' _ hw).symm.trans (hc _ hw))

end Papers.arxiv_2011_08357
