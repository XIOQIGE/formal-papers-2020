module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Laplante, Reza Naserasr, and Anupa
   Sunny, "Sensitivity Lower Bounds from Linear Dependencies", lipics-mfcs-2020-62, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2020.62. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.QueryComplexity.Degree
public import CslibFrontier.Computability.QueryComplexity.OneSided
public import Papers.lipics_mfcs_2020_62.BooleanSensitivity
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Section 5.3: Chakraborty's Function, Literal Refutations, and Unconditional Lower Bound

This module formalizes Section 5.3 of Sophie Laplante, Reza Naserasr, and Anupa Sunny,
*Sensitivity Lower Bounds from Linear Dependencies* (LIPIcs MFCS 2020, `lipics-mfcs-2020-62`,
DOI: `10.4230/LIPIcs.MFCS.2020.62`).

## Main definitions

- `Papers.lipics_mfcs_2020_62.chakrabortyAuxFn`,
  `Papers.lipics_mfcs_2020_62.chakrabortyFn`: Definition 21 (`g_k` and `f_{n,k}`).

## Main results

- `Papers.lipics_mfcs_2020_62.chakrabortyFn_square_measures`: exact `6 * k - 2` formulas for
  `s₁`, `bs`, `deg` on `f_{k², k}` (`k ≥ 8`).
- `Papers.lipics_mfcs_2020_62.sensitivityFor_true_chakrabortyFn_ge` and
  `Papers.lipics_mfcs_2020_62.degree_chakrabortyFn_ge`: `6 * k - 2` lower bounds for `n ≥ k²`.
- `Papers.lipics_mfcs_2020_62.proposition22_part1_s1_refuted`,
  `Papers.lipics_mfcs_2020_62.proposition22_part1_s0_refuted`,
  `Papers.lipics_mfcs_2020_62.proposition22_part2_refuted`,
  `Papers.lipics_mfcs_2020_62.proposition23_part1_refuted`: refutations of literal
  Proposition 22 and Proposition 23(1).
- `Papers.lipics_mfcs_2020_62.proposition23_part2` and
  `Papers.lipics_mfcs_2020_62.proposition23_part2_sqrt`: unconditional Proposition 23(2)
  (`deg(f_{n,k}) ≥ √(n / k)`).
-/

public section

namespace Papers.lipics_mfcs_2020_62

open Cslib Cslib.BitString Cslib.QueryComplexity Finset

private noncomputable def liftSubInput {n d : ℕ} (S : Finset (Fin n)) (c : BitString n)
    (e : Fin d ≃ S) (u : BitString d) : BitString n :=
  fun i => if hi : i ∈ S then u (e.symm ⟨i, hi⟩) else c i

private theorem liftSubInput_degree_le {n d : ℕ} (S : Finset (Fin n)) (c : BitString n)
    (e : Fin d ≃ S) (f : BooleanFunction n) :
    degree (fun u => f (liftSubInput S c e u)) ≤ degree f := by
  rw [degree_le_iff_mem_lowDegree]
  have hf : (fun x => bitVal ℝ (f x)) ∈ lowDegree ℝ (Fin n) (degree f) :=
    degree_le_iff_mem_lowDegree.mp le_rfl
  refine BitString.comp_mem_lowDegree (φ := liftSubInput S c e) (fun i => ?_) hf
  by_cases hi : i ∈ S
  · have heq : (fun u => bitVal ℝ (liftSubInput S c e u i)) =
        fun u => bitVal ℝ (u (e.symm ⟨i, hi⟩)) := by
      funext u
      simp [liftSubInput, hi]
    rw [heq]
    exact bitVal_mem_lowDegree _
  · have heq : (fun u => bitVal ℝ (liftSubInput S c e u i)) = fun _ => bitVal ℝ (c i) := by
      funext u
      simp [liftSubInput, hi]
    rw [heq]
    exact const_mem_lowDegree 1 _

/-- Auxiliary function `g_k : {0, 1}^{k²} → {0, 1}` of Definition 21:
for `k ≥ 8`, `g_k(z) = 1 ↔ z ∈ 110^{k-2} (11111 Σ^{k-5})^{k-2} 11111 Σ^{k-8} 111`. -/
def chakrabortyAuxFn (k : ℕ) (z : BitString (k * k)) : Bool :=
  if hk : 8 ≤ k then
    decide (
      (∀ j : Fin k, z ⟨j.1, by nlinarith [hk, j.isLt]⟩ = decide (j.1 < 2)) ∧
      (∀ i : Fin k, 1 ≤ i.1 → ∀ j : Fin 5,
        z ⟨i.1 * k + j.1, by nlinarith [hk, i.isLt, j.isLt]⟩ = true) ∧
      (∀ r : Fin 3,
        z ⟨(k - 1) * k + (k - 3 + r.1), by
          have hk1 : (k - 1) * k + k = k * k := by zify [show 1 ≤ k by omega]; ring
          omega⟩ = true))
  else false

/-- Chakraborty's function `f_{n, k} : {0, 1}ⁿ → {0, 1}` of Definition 21: evaluates to `1`
iff some contiguous length-`k²` substring of `x` satisfies `g_k`. -/
def chakrabortyFn (n k : ℕ) (x : BitString n) : Bool :=
  decide (∃ start : Fin (n + 1),
    (if _h : start.1 + k * k ≤ n then
      chakrabortyAuxFn k (fun idx => x ⟨start.1 + idx.1, by omega⟩)
    else false) = true)

private theorem chakrabortyFn_eq_true_iff {n k : ℕ} (x : BitString n) :
    chakrabortyFn n k x = true ↔
      ∃ start : ℕ, ∃ _h : start + k * k ≤ n,
        chakrabortyAuxFn k (fun idx => x ⟨start + idx.1, by omega⟩) = true := by
  rw [chakrabortyFn, decide_eq_true_eq]
  constructor
  · rintro ⟨start, hs⟩
    split_ifs at hs with hle
    exact ⟨start.1, hle, hs⟩
  · rintro ⟨start, hle, haux⟩
    refine ⟨⟨start, by omega⟩, ?_⟩
    simp only [hle, ↓reduceDIte]
    exact haux

private def isChakrabortyConstraint (k : ℕ) (p : Fin (k * k)) : Bool :=
  if 8 ≤ k then
    decide (p.1 < k ∨ (k ≤ p.1 ∧ p.1 % k < 5) ∨ (k - 1) * k + (k - 3) ≤ p.1)
  else false

private def chakrabortyTarget (k : ℕ) (p : Fin (k * k)) : Bool :=
  decide (¬ (2 ≤ p.1 ∧ p.1 < k))

private theorem card_filter_isChakrabortyConstraint {k : ℕ} (hk : 8 ≤ k) :
    #(univ.filter fun p : Fin (k * k) => isChakrabortyConstraint k p = true) = 6 * k - 2 := by
  let e : Fin k × Fin k ≃ Fin (k * k) := finProdFinEquiv
  have hk1 : (k - 1) * k + k = k * k := by zify [show 1 ≤ k by omega]; ring
  have hbij : #(univ.filter fun p : Fin (k * k) => isChakrabortyConstraint k p = true) =
      #(univ.filter fun q : Fin k × Fin k =>
        q.1.1 = 0 ∨ (1 ≤ q.1.1 ∧ q.2.1 < 5) ∨ (q.1.1 = k - 1 ∧ k - 3 ≤ q.2.1)) := by
    refine Finset.card_bij (fun p _ => e.symm p) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and, isChakrabortyConstraint, hk, ↓reduceIte,
        decide_eq_true_eq] at hp ⊢
      have hdiv : (e.symm p).1.1 = p.1 / k := by simp [e]
      have hmod : (e.symm p).2.1 = p.1 % k := by simp [e]
      have hp_lt := p.isLt
      rw [hdiv, hmod]
      rcases hp with h0 | ⟨h1a, h1b⟩ | h2
      · left; exact Nat.div_eq_of_lt h0
      · right; left; exact ⟨(Nat.one_le_div_iff (by omega)).mpr h1a, h1b⟩
      · right; right
        have hkm : p.1 / k = k - 1 := by
          apply le_antisymm
          · exact Nat.le_pred_of_lt ((Nat.div_lt_iff_lt_mul (by omega)).mpr hp_lt)
          · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hrem : k - 3 ≤ p.1 % k := by
          have := Nat.div_add_mod p.1 k
          rw [hkm, mul_comm k (k - 1)] at this
          omega
        exact ⟨hkm, hrem⟩
    · intro p₁ _ p₂ _ h
      exact e.symm.injective h
    · intro q hq
      refine ⟨e q, ?_, e.symm_apply_apply q⟩
      simp only [mem_filter, mem_univ, true_and, isChakrabortyConstraint, hk, ↓reduceIte,
        decide_eq_true_eq] at hq ⊢
      have hval : (e q).1 = q.2.1 + k * q.1.1 := by simp [e]
      have hdiv : (e q).1 / k = q.1.1 := by
        rw [hval, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt q.2.isLt, zero_add]
      have hmod : (e q).1 % k = q.2.1 := by
        rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.2.isLt]
      have hkpos : 0 < k := by omega
      rcases hq with h0 | ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩
      · left; rw [hval, h0, mul_zero, add_zero]; exact q.2.isLt
      · right; left
        refine ⟨?_, ?_⟩
        · rw [hval]; nlinarith [q.1.isLt]
        · rwa [hmod]
      · right; right
        rw [hval, h2a, mul_comm k (k - 1)]
        omega
  rw [hbij]
  let S0 : Finset (Fin k × Fin k) := univ.filter fun q => q.1.1 = 0
  let S1 : Finset (Fin k × Fin k) := univ.filter fun q => 1 ≤ q.1.1 ∧ q.2.1 < 5
  let S2 : Finset (Fin k × Fin k) := univ.filter fun q => q.1.1 = k - 1 ∧ k - 3 ≤ q.2.1
  have hunion : (univ.filter fun q : Fin k × Fin k =>
      q.1.1 = 0 ∨ (1 ≤ q.1.1 ∧ q.2.1 < 5) ∨ (q.1.1 = k - 1 ∧ k - 3 ≤ q.2.1)) =
      S0 ∪ (S1 ∪ S2) := by
    ext q; simp [S0, S1, S2]
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [S1, S2, mem_filter, mem_univ, true_and] at hq1 hq2
    omega
  have hdisj0 : Disjoint S0 (S1 ∪ S2) := by
    rw [Finset.disjoint_left]
    intro q hq0 hq12
    simp only [S0, S1, S2, mem_union, mem_filter, mem_univ, true_and] at hq0 hq12
    omega
  rw [hunion, card_union_of_disjoint hdisj0, card_union_of_disjoint hdisj12]
  have hS0 : #S0 = k := by
    have hbij0 : S0 = (univ : Finset (Fin k)).image (fun j => (⟨0, by omega⟩, j)) := by
      ext ⟨i, j⟩
      simp only [S0, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq, Fin.ext_iff]
      exact ⟨fun h => ⟨j, h.symm, rfl⟩, fun ⟨j', hi, _hj⟩ => by rw [← hi]⟩
    rw [hbij0, card_image_of_injective _ (fun _ _ h => (Prod.ext_iff.mp h).2), card_univ,
      Fintype.card_fin]
  have hS1 : #S1 = (k - 1) * 5 := by
    let pset := (univ.filter fun i : Fin k => 1 ≤ i.1) ×ˢ (univ.filter fun j : Fin k => j.1 < 5)
    have heq : S1 = pset := by
      ext ⟨i, j⟩
      simp [S1, pset]
    have hc1 : #(univ.filter fun i : Fin k => 1 ≤ i.1) = k - 1 := by
      have hc_add := Finset.card_filter_add_card_filter_not (s := univ)
        (fun i : Fin k => 1 ≤ i.1)
      rw [card_univ, Fintype.card_fin] at hc_add
      have hc0 : #(univ.filter fun i : Fin k => ¬ 1 ≤ i.1) = 1 := by
        have hsing : univ.filter (fun i : Fin k => ¬ 1 ≤ i.1) = {⟨0, by omega⟩} := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
        rw [hsing, card_singleton]
      omega
    have hc2 : #(univ.filter fun j : Fin k => j.1 < 5) = 5 := by
      have heq5 : univ.filter (fun j : Fin k => j.1 < 5) =
          (univ : Finset (Fin 5)).image (fun r => ⟨r.1, by omega⟩) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_image, Fin.ext_iff]
        exact ⟨fun hj => ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨r, hr⟩ => hr ▸ r.isLt⟩
      rw [heq5, card_image_of_injective _ (fun a b h => by ext; simpa using congrArg Fin.val h),
        card_univ, Fintype.card_fin]
    rw [heq, card_product, hc1, hc2]
  have hS2 : #S2 = 3 := by
    have heq3 : S2 = (univ : Finset (Fin 3)).image
        (fun r => (⟨k - 1, by omega⟩, ⟨k - 3 + r.1, by omega⟩)) := by
      ext ⟨i, j⟩
      simp only [S2, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq, Fin.ext_iff]
      constructor
      · rintro ⟨hi, hj⟩
        refine ⟨⟨j.1 - (k - 3), by omega⟩, hi.symm, ?_⟩
        dsimp; omega
      · rintro ⟨r, hi, hj⟩
        exact ⟨hi.symm, by omega⟩
    rw [heq3, card_image_of_injective _ (fun a b h => by
      have := congrArg (fun p : Fin k × Fin k => p.2.1) h
      ext; dsimp at this; omega), card_univ, Fintype.card_fin]
  rw [hS0, hS1, hS2]
  omega

private theorem chakrabortyAuxFn_eq_true_iff {k : ℕ} (hk : 8 ≤ k) (z : BitString (k * k)) :
    chakrabortyAuxFn k z = true ↔
      ∀ p : Fin (k * k), isChakrabortyConstraint k p = true → z p = chakrabortyTarget k p := by
  have hk1 : (k - 1) * k + k = k * k := by zify [show 1 ≤ k by omega]; ring
  simp only [chakrabortyAuxFn, hk, ↓reduceDIte, decide_eq_true_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩ p hp
    simp only [isChakrabortyConstraint, hk, ↓reduceIte, decide_eq_true_eq] at hp
    rcases hp with hp0 | ⟨hp1a, hp1b⟩ | hp2
    · have := h0 ⟨p.1, hp0⟩
      simp only [chakrabortyTarget]
      convert this using 2
      cases (decide (p.1 < 2)) <;> simp_all
    · let i : Fin k := ⟨p.1 / k, (Nat.div_lt_iff_lt_mul (by omega)).mpr p.isLt⟩
      let j : Fin 5 := ⟨p.1 % k, hp1b⟩
      have hi1 : 1 ≤ i.1 := (Nat.one_le_div_iff (by omega)).mpr hp1a
      have hidx : i.1 * k + j.1 = p.1 := by
        dsimp [i, j]; rw [mul_comm, Nat.div_add_mod]
      have hz := h1 i hi1 j
      have ht : chakrabortyTarget k p = true := by
        simp [chakrabortyTarget]; omega
      rw [ht]
      convert hz using 2
      ext; exact hidx.symm
    · let r : Fin 3 := ⟨p.1 - ((k - 1) * k + (k - 3)), by
        have hp_lt := p.isLt
        omega⟩
      have hidx : (k - 1) * k + (k - 3 + r.1) = p.1 := by
        dsimp [r]; omega
      have hz := h2 r
      have ht : chakrabortyTarget k p = true := by
        have hk_le_p : k ≤ p.1 := by nlinarith
        simp [chakrabortyTarget]; omega
      rw [ht]
      convert hz using 2
      ext; exact hidx.symm
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · intro j
      let p : Fin (k * k) := ⟨j.1, by nlinarith [hk, j.isLt]⟩
      have hp : isChakrabortyConstraint k p = true := by
        simp [isChakrabortyConstraint, hk, p, j.isLt]
      have hz := hall p hp
      have ht : chakrabortyTarget k p = decide (j.1 < 2) := by
        simp only [chakrabortyTarget, p]
        by_cases hj : j.1 < 2
        · simp [hj]
        · simp [hj, j.isLt]
      rwa [ht] at hz
    · intro i hi j
      let p : Fin (k * k) := ⟨i.1 * k + j.1, by nlinarith [hk, i.isLt, j.isLt]⟩
      have hp : isChakrabortyConstraint k p = true := by
        simp only [isChakrabortyConstraint, hk, ↓reduceIte, decide_eq_true_eq, p]
        right; left
        refine ⟨by nlinarith, ?_⟩
        rw [mul_comm i.1 k, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        exact j.isLt
      have hz := hall p hp
      have ht : chakrabortyTarget k p = true := by
        have hk_le_p : k ≤ p.1 := by dsimp [p]; nlinarith
        simp [chakrabortyTarget]; omega
      rwa [ht] at hz
    · intro r
      let p : Fin (k * k) := ⟨(k - 1) * k + (k - 3 + r.1), by omega⟩
      have hp : isChakrabortyConstraint k p = true := by
        simp only [isChakrabortyConstraint, hk, ↓reduceIte, decide_eq_true_eq, p]
        right; right; omega
      have hz := hall p hp
      have ht : chakrabortyTarget k p = true := by
        have hk_le_p : k ≤ p.1 := by dsimp [p]; nlinarith
        simp [chakrabortyTarget]; omega
      rwa [ht] at hz

/-- On `n = k * k` (`k ≥ 8`), `f_{k², k}` coincides with `g_k`, and all three measures
`s₁(f_{k², k})`, `bs(f_{k², k})`, and `deg(f_{k², k})` equal `6 * k - 2`. -/
theorem chakrabortyFn_square_measures {k : ℕ} (hk : 8 ≤ k) :
    sensitivityFor (chakrabortyFn (k * k) k) true = 6 * k - 2 ∧
    blockSensitivity (chakrabortyFn (k * k) k) = 6 * k - 2 ∧
    degree (chakrabortyFn (k * k) k) = 6 * k - 2 := by
  have heq : chakrabortyFn (k * k) k = chakrabortyAuxFn k := by
    funext z
    have hiff : chakrabortyFn (k * k) k z = true ↔ chakrabortyAuxFn k z = true := by
      rw [chakrabortyFn_eq_true_iff]
      constructor
      · rintro ⟨start, hs, htrue⟩
        have hs0 : start = 0 := by omega
        subst hs0
        simpa using htrue
      · intro htrue
        exact ⟨0, by omega, by simpa using htrue⟩
    cases h : chakrabortyAuxFn k z <;> cases h' : chakrabortyFn (k * k) k z <;> simp_all
  rw [heq]
  set C := univ.filter fun p : Fin (k * k) => isChakrabortyConstraint k p = true
  have hCcard : #C = 6 * k - 2 := card_filter_isChakrabortyConstraint hk
  have hs1_ge : 6 * k - 2 ≤ sensitivityFor (chakrabortyAuxFn k) true := by
    let zstar : BitString (k * k) := chakrabortyTarget k
    have hz_true : chakrabortyAuxFn k zstar = true :=
      (chakrabortyAuxFn_eq_true_iff hk zstar).mpr fun _ _ => rfl
    have hsens : ∀ p ∈ C, IsSensitiveCoord (chakrabortyAuxFn k) zstar p := by
      intro p hp
      have hp' : isChakrabortyConstraint k p = true := (mem_filter.mp hp).2
      change chakrabortyAuxFn k (Function.update zstar p (!zstar p)) ≠ chakrabortyAuxFn k zstar
      rw [hz_true]
      intro htrue
      have hbad := (chakrabortyAuxFn_eq_true_iff hk _).mp htrue p hp'
      simp [zstar] at hbad
    rw [← hCcard]
    exact (card_le_sensitivityAt hsens).trans (sensitivityAt_le_sensitivityFor hz_true)
  have hbs_le : blockSensitivity (chakrabortyAuxFn k) ≤ 6 * k - 2 := by
    have hbs_def : blockSensitivity (chakrabortyAuxFn k) =
        (univ : Finset (BitString (k * k))).sup (blockSensitivityAt (chakrabortyAuxFn k)) := rfl
    have hbsAt_def (z : BitString (k * k)) : blockSensitivityAt (chakrabortyAuxFn k) z =
        (sensitiveFamilies (chakrabortyAuxFn k) z).sup Finset.card := rfl
    rw [← hCcard, hbs_def]
    refine Finset.sup_le fun z _ => ?_
    rw [hbsAt_def]
    refine Finset.sup_le fun F hF => ?_
    rw [mem_sensitiveFamilies] at hF
    have hinter : ∀ B ∈ F, ∃ p ∈ C, p ∈ B := by
      intro B hB
      by_contra hnone
      push Not at hnone
      have hagree : ∀ p ∈ C, flipBlock B z p = z p := fun p hp =>
        flipBlock_apply_of_notMem (hnone p hp)
      have heq_g : chakrabortyAuxFn k (flipBlock B z) = chakrabortyAuxFn k z := by
        have h1 : chakrabortyAuxFn k (flipBlock B z) = true ↔ chakrabortyAuxFn k z = true := by
          rw [chakrabortyAuxFn_eq_true_iff hk, chakrabortyAuxFn_eq_true_iff hk]
          exact ⟨fun h p hp => hagree p (mem_filter.mpr ⟨mem_univ _, hp⟩) ▸ h p hp,
            fun h p hp => (hagree p (mem_filter.mpr ⟨mem_univ _, hp⟩)).symm ▸ h p hp⟩
        cases hf : chakrabortyAuxFn k (flipBlock B z) <;>
          cases hg : chakrabortyAuxFn k z <;> simp_all
      exact hF.1 B hB heq_g
    choose pick hpickC hpickB using fun B (hB : B ∈ F) => hinter B hB
    refine card_le_card_of_injOn (fun B => if h : B ∈ F then pick B h else ⟨0, by positivity⟩)
      ?_ ?_
    · intro B hB
      simp only [mem_coe] at hB
      simp [hB, hpickC B hB]
    · intro B₁ hB₁ B₂ hB₂ heq_p
      simp only [mem_coe] at hB₁ hB₂
      simp only [hB₁, hB₂, ↓reduceDIte] at heq_p
      by_contra hne
      have hdisj : Disjoint B₁ B₂ := hF.2 hB₁ hB₂ hne
      rw [Finset.disjoint_left] at hdisj
      exact hdisj (hpickB B₁ hB₁) (heq_p ▸ hpickB B₂ hB₂)
  have hs1_eq : sensitivityFor (chakrabortyAuxFn k) true = 6 * k - 2 :=
    le_antisymm ((sensitivityFor_le_sensitivity _ _).trans
      ((sensitivity_le_blockSensitivity _).trans hbs_le)) hs1_ge
  have hbs_eq : blockSensitivity (chakrabortyAuxFn k) = 6 * k - 2 := by
    refine le_antisymm hbs_le ?_
    calc 6 * k - 2
        = sensitivityFor (chakrabortyAuxFn k) true := hs1_eq.symm
      _ ≤ sensitivity (chakrabortyAuxFn k) := sensitivityFor_le_sensitivity _ _
      _ ≤ blockSensitivity (chakrabortyAuxFn k) := sensitivity_le_blockSensitivity _
  have hdeg_le : degree (chakrabortyAuxFn k) ≤ 6 * k - 2 := by
    rw [← hCcard, degree_le_iff_mem_lowDegree]
    have hprod : (fun z => bitVal ℝ (chakrabortyAuxFn k z)) =
        ∏ p ∈ C, fun z => if chakrabortyTarget k p then bitVal ℝ (z p)
          else 1 - bitVal ℝ (z p) := by
      funext z
      rw [Finset.prod_apply]
      by_cases hz : chakrabortyAuxFn k z = true
      · rw [hz, bitVal_true]
        symm
        refine prod_eq_one fun p hp => ?_
        have hzp := (chakrabortyAuxFn_eq_true_iff hk z).mp hz p (mem_filter.mp hp).2
        cases ht : chakrabortyTarget k p <;> simp [ht, hzp]
      · have hbf : chakrabortyAuxFn k z = false := Bool.eq_false_iff.mpr hz
        rw [hbf, bitVal_false]
        have hex : ∃ p ∈ C, z p ≠ chakrabortyTarget k p := by
          by_contra hnone
          push Not at hnone
          have htr := (chakrabortyAuxFn_eq_true_iff hk z).mpr
            fun p hp => hnone p (mem_filter.mpr ⟨mem_univ _, hp⟩)
          simp [htr] at hbf
        obtain ⟨p₀, hp₀, hne₀⟩ := hex
        symm
        refine prod_eq_zero hp₀ ?_
        cases ht : chakrabortyTarget k p₀ <;> cases hzp : z p₀ <;> simp_all
    rw [hprod]
    simpa [one_mul, mul_one] using prod_mem_lowDegree C (a := 1) fun p _ => by
      split_ifs
      · exact bitVal_mem_lowDegree p
      · exact one_sub_mem_lowDegree (bitVal_mem_lowDegree p)
  have hdeg_ge : 6 * k - 2 ≤ degree (chakrabortyAuxFn k) := by
    rw [← hCcard]
    refine BitString.card_le_totalDegree_of_fourierCoeff_ne_zero ?_
    rw [fourierCoeff_eq_sum, div_ne_zero_iff]
    refine ⟨?_, pow_ne_zero _ two_ne_zero⟩
    let c₀ : ℝ := chi ℝ C (chakrabortyTarget k)
    have hc₀_ne : c₀ ≠ 0 := by
      intro h0
      have habs := abs_chi C (chakrabortyTarget k)
      change |c₀| = 1 at habs
      rw [h0, abs_zero] at habs
      norm_num at habs
    have hsum_eq : ∑ z : BitString (k * k), bitVal ℝ (chakrabortyAuxFn k z) * chi ℝ C z =
        c₀ * (#(univ.filter fun z : BitString (k * k) => chakrabortyAuxFn k z = true) : ℝ) := by
      rw [← sum_filter_of_ne (p := fun z => chakrabortyAuxFn k z = true)]
      · calc ∑ z ∈ univ.filter fun z : BitString (k * k) => chakrabortyAuxFn k z = true,
              bitVal ℝ (chakrabortyAuxFn k z) * chi ℝ C z
            = ∑ _z ∈ univ.filter fun z : BitString (k * k) => chakrabortyAuxFn k z = true,
                c₀ := by
              refine sum_congr rfl fun z hz => ?_
              have hz_true : chakrabortyAuxFn k z = true := (mem_filter.mp hz).2
              rw [hz_true, bitVal_true, one_mul]
              simp only [c₀, chi]
              refine prod_congr rfl fun p hp => ?_
              rw [(chakrabortyAuxFn_eq_true_iff hk z).mp hz_true p (mem_filter.mp hp).2]
          _ = c₀ * (#(univ.filter fun z : BitString (k * k) => chakrabortyAuxFn k z =
            true) : ℝ) := by
              rw [sum_const, nsmul_eq_mul, mul_comm]
      · intro z _ hnz
        by_contra hnot
        apply hnz
        have hbf : chakrabortyAuxFn k z = false := Bool.eq_false_iff.mpr hnot
        simp [hbf]
    rw [hsum_eq, mul_ne_zero_iff]
    refine ⟨hc₀_ne, ?_⟩
    have hpos_card : 0 < #(univ.filter fun z : BitString (k * k) =>
        chakrabortyAuxFn k z = true) :=
      card_pos.mpr ⟨chakrabortyTarget k, mem_filter.mpr
        ⟨mem_univ _, (chakrabortyAuxFn_eq_true_iff hk _).mpr fun _ _ => rfl⟩⟩
    exact_mod_cast hpos_card.ne'
  exact ⟨hs1_eq, hbs_eq, le_antisymm hdeg_le hdeg_ge⟩

/-- For all `k ≥ 8` and `n ≥ k²`, `6 * k - 2 ≤ s₁(f_{n, k})`. -/
theorem sensitivityFor_true_chakrabortyFn_ge {n k : ℕ} (hk : 8 ≤ k) (hn : k * k ≤ n) :
    6 * k - 2 ≤ sensitivityFor (chakrabortyFn n k) true := by
  let S_init : Finset (Fin n) := (univ : Finset (Fin (k * k))).map (Fin.castLEEmb hn)
  let e : Fin (k * k) ≃ S_init :=
    { toFun := fun p => ⟨Fin.castLE hn p, mem_map.mpr ⟨p, mem_univ _, rfl⟩⟩
      invFun := fun q => ⟨q.1.1, by
        obtain ⟨p, _, hp⟩ := mem_map.mp q.2
        have hp' : p.1 = q.1.1 := congrArg Fin.val hp
        rw [← hp']; exact p.isLt⟩
      left_inv := fun p => by ext; simp
      right_inv := fun q => by ext; simp }
  let c₀ : BitString n := fun _ => false
  let x₀ : BitString n := liftSubInput S_init c₀ e (chakrabortyTarget k)
  have hx₀_false_tail : ∀ m : Fin n, k * k ≤ m.1 → x₀ m = false := by
    intro m hm
    have hm_not : m ∉ S_init := by
      intro hmem
      obtain ⟨p, _, hp⟩ := mem_map.mp hmem
      have : p.1 = m.1 := congrArg Fin.val hp
      omega
    simp [x₀, liftSubInput, hm_not, c₀]
  have hx₀_true : chakrabortyFn n k x₀ = true := by
    rw [chakrabortyFn_eq_true_iff]
    refine ⟨0, by omega, (chakrabortyAuxFn_eq_true_iff hk _).mpr fun p _hp => ?_⟩
    have hmem : (⟨0 + p.1, by omega⟩ : Fin n) ∈ S_init :=
      mem_map.mpr ⟨p, mem_univ _, by ext; simp⟩
    simp only [x₀, liftSubInput, hmem, ↓reduceDIte]
    have hesymm : e.symm ⟨⟨0 + p.1, by omega⟩, hmem⟩ = p :=
      e.symm_apply_eq.mpr (by ext; simp [e])
    rw [hesymm]
  let C := univ.filter fun p : Fin (k * k) => isChakrabortyConstraint k p = true
  have hsens : ∀ i ∈ C.map (Fin.castLEEmb hn), IsSensitiveCoord (chakrabortyFn n k) x₀ i := by
    intro i hi
    obtain ⟨p, hpC, rfl⟩ := mem_map.mp hi
    change chakrabortyFn n k (Function.update x₀ ((Fin.castLEEmb hn) p)
        (!x₀ ((Fin.castLEEmb hn) p))) ≠ chakrabortyFn n k x₀
    rw [hx₀_true]
    intro htrue
    rw [chakrabortyFn_eq_true_iff] at htrue
    rcases htrue with ⟨start, hst, haux⟩
    have haux' := (chakrabortyAuxFn_eq_true_iff hk _).mp haux
    rcases Nat.eq_zero_or_pos start with rfl | hst_pos
    · have hbad := haux' p (mem_filter.mp hpC).2
      have heq : (⟨0 + p.1, by omega⟩ : Fin n) = (Fin.castLEEmb hn) p := by ext; simp
      rw [heq, Function.update_self] at hbad
      have hmem : (Fin.castLEEmb hn) p ∈ S_init := mem_map.mpr ⟨p, mem_univ _, rfl⟩
      have hx_val : x₀ ((Fin.castLEEmb hn) p) = chakrabortyTarget k p := by
        simp only [x₀, liftSubInput, hmem, ↓reduceDIte]
        have hesymm : e.symm ⟨(Fin.castLEEmb hn) p, hmem⟩ = p :=
          e.symm_apply_eq.mpr (by ext; simp [e])
        rw [hesymm]
      rw [hx_val] at hbad
      simp at hbad
    · have hk1 : (k - 1) * k + (k - 1) = k * k - 1 := by
        zify [show 1 ≤ k by omega, show 1 ≤ k * k by nlinarith]; ring
      let plast : Fin (k * k) := ⟨(k - 1) * k + (k - 1), by omega⟩
      have hplast : isChakrabortyConstraint k plast = true := by
        simp only [isChakrabortyConstraint, hk, ↓reduceIte, decide_eq_true_eq, plast]
        right; right; omega
      have hbad := haux' plast hplast
      have htail_idx : k * k ≤ start + plast.1 := by dsimp [plast]; omega
      have hne_p : (⟨start + plast.1, by omega⟩ : Fin n) ≠ (Fin.castLEEmb hn) p := by
        intro h
        have hv : start + plast.1 = p.1 := congrArg Fin.val h
        have hp_lt := p.isLt
        omega
      rw [Function.update_of_ne hne_p, hx₀_false_tail _ htail_idx] at hbad
      have hkk_sq : k + 1 ≤ k * k := by nlinarith [hk]
      have hkk_le : k ≤ k * k - 1 := by omega
      have htl : chakrabortyTarget k plast = true := by
        have hk_le : k ≤ plast.1 := by dsimp [plast]; omega
        simp [chakrabortyTarget]; omega
      rw [htl] at hbad
      simp at hbad
  rw [← card_filter_isChakrabortyConstraint hk, ← card_map (Fin.castLEEmb hn)]
  exact (card_le_sensitivityAt hsens).trans (sensitivityAt_le_sensitivityFor hx₀_true)

/-- For all `k ≥ 8` and `n ≥ k²`, `6 * k - 2 ≤ deg(f_{n, k})`. -/
theorem degree_chakrabortyFn_ge {n k : ℕ} (hk : 8 ≤ k) (hn : k * k ≤ n) :
    6 * k - 2 ≤ degree (chakrabortyFn n k) := by
  let S_init : Finset (Fin n) := (univ : Finset (Fin (k * k))).map (Fin.castLEEmb hn)
  let e : Fin (k * k) ≃ S_init :=
    { toFun := fun p => ⟨Fin.castLE hn p, mem_map.mpr ⟨p, mem_univ _, rfl⟩⟩
      invFun := fun q => ⟨q.1.1, by
        obtain ⟨p, _, hp⟩ := mem_map.mp q.2
        have hp' : p.1 = q.1.1 := congrArg Fin.val hp
        rw [← hp']; exact p.isLt⟩
      left_inv := fun p => by ext; simp
      right_inv := fun q => by ext; simp }
  let c₀ : BitString n := fun _ => false
  have hk1 : (k - 1) * k + (k - 1) = k * k - 1 := by
    zify [show 1 ≤ k by omega, show 1 ≤ k * k by nlinarith]; ring
  have hrestr : (fun u => chakrabortyFn n k (liftSubInput S_init c₀ e u)) = chakrabortyAuxFn k := by
    funext u
    have hiff : chakrabortyFn n k (liftSubInput S_init c₀ e u) = true ↔
        chakrabortyAuxFn k u = true := by
      rw [chakrabortyFn_eq_true_iff]
      constructor
      · rintro ⟨start, hst, haux⟩
        rcases Nat.eq_zero_or_pos start with rfl | hst_pos
        · convert haux using 2
          funext idx
          have hmem : ⟨0 + idx.1, by omega⟩ ∈ S_init :=
            mem_map.mpr ⟨idx, mem_univ _, by ext; simp⟩
          simp only [liftSubInput, hmem, ↓reduceDIte]
          congr 1
          symm
          refine e.symm_apply_eq.mpr (Subtype.ext (Fin.ext ?_))
          simp [e]
        · exfalso
          let plast : Fin (k * k) := ⟨(k - 1) * k + (k - 1), by omega⟩
          have hplast : isChakrabortyConstraint k plast = true := by
            simp only [isChakrabortyConstraint, hk, ↓reduceIte, decide_eq_true_eq, plast]
            right; right; omega
          have hbad := (chakrabortyAuxFn_eq_true_iff hk _).mp haux plast hplast
          have htail_idx : k * k ≤ start + plast.1 := by dsimp [plast]; omega
          have hm_not : (⟨start + plast.1, by omega⟩ : Fin n) ∉ S_init := by
            intro hmem
            obtain ⟨p, _, hp⟩ := mem_map.mp hmem
            have : p.1 = start + plast.1 := congrArg Fin.val hp
            have := p.isLt
            omega
          simp only [liftSubInput, hm_not, ↓reduceDIte, c₀] at hbad
          have hkk_sq : k + 1 ≤ k * k := by nlinarith [hk]
          have hkk_le : k ≤ k * k - 1 := by omega
          have htl : chakrabortyTarget k plast = true := by
            have hk_le : k ≤ plast.1 := by dsimp [plast]; omega
            simp [chakrabortyTarget]; omega
          rw [htl] at hbad
          simp at hbad
      · intro htrue
        refine ⟨0, by omega, ?_⟩
        convert htrue using 2
        funext idx
        have hmem : ⟨0 + idx.1, by omega⟩ ∈ S_init :=
          mem_map.mpr ⟨idx, mem_univ _, by ext; simp⟩
        simp only [liftSubInput, hmem, ↓reduceDIte]
        congr 1
        refine e.symm_apply_eq.mpr (Subtype.ext (Fin.ext ?_))
        simp [e]
    cases ha : chakrabortyFn n k (liftSubInput S_init c₀ e u) <;>
      cases hb : chakrabortyAuxFn k u <;> simp_all
  have hle := liftSubInput_degree_le S_init c₀ e (chakrabortyFn n k)
  rw [hrestr] at hle
  have hsq := (chakrabortyFn_square_measures hk).2.2
  have heq_sq : chakrabortyFn (k * k) k = chakrabortyAuxFn k := by
    funext z
    have hiff : chakrabortyFn (k * k) k z = true ↔ chakrabortyAuxFn k z = true := by
      rw [chakrabortyFn_eq_true_iff]
      constructor
      · rintro ⟨s, hs, ht⟩
        have hs0 : s = 0 := by omega
        subst hs0; simpa using ht
      · intro ht
        exact ⟨0, by omega, by simpa using ht⟩
    cases h : chakrabortyAuxFn k z <;> cases h' : chakrabortyFn (k * k) k z <;> simp_all
  rw [heq_sq] at hsq
  omega

/-- **Refutation of Proposition 22(1) for `s₁`**: under Definition 21 as written,
`s₁(f_{n, k}) > k` (and in fact `s₁(f_{n, k}) ≥ 6k - 2`) for every `k ≥ 8` and `n ≥ k²`,
so `s₁(f_{n, k}) ≠ k`. -/
theorem proposition22_part1_s1_refuted :
    ∃ n k : ℕ, 8 ≤ k ∧ k * k ≤ n ∧ sensitivityFor (chakrabortyFn n k) true ≠ k := by
  refine ⟨64, 8, by omega, by omega, ?_⟩
  have h : sensitivityFor (chakrabortyFn 64 8) true = 46 :=
    (chakrabortyFn_square_measures (k := 8) (by omega)).1
  omega

/-- **Refutation of Proposition 22(1) for `s₀`**: even when `k² ∣ n` (`k = 8`, `n = 2048 = 32*64`),
overlapping substrings yield an input `x₀` with `f_{2048, 8}(x₀) = false` and sensitivity at least
`33 > 32 = 2048 / 64`. -/
theorem proposition22_part1_s0_refuted :
    ∃ n k : ℕ, 8 ≤ k ∧ k * k ≤ n ∧ k * k ∣ n ∧
      sensitivityFor (chakrabortyFn n k) false ≠ n / (k * k) := by
  refine ⟨2048, 8, by omega, by omega, ⟨32, by norm_num⟩, ?_⟩
  let x₀ : BitString 2048 := fun i => decide (i.1 % 62 < 3 ∨ 8 ≤ i.1 % 62)
  have hx₀_false : chakrabortyFn 2048 8 x₀ = false := by
    rw [Bool.eq_false_iff, ne_eq, chakrabortyFn_eq_true_iff]
    rintro ⟨start, hst, haux⟩
    have h0 := (chakrabortyAuxFn_eq_true_iff (k := 8) (by omega) _).mp haux
    have hz : ∀ j : ℕ, 2 ≤ j → ∀ _hj8 : j < 8, x₀ ⟨start + j, by omega⟩ = false := by
      intro j hj2 hj8
      have hbad := h0 ⟨j, by omega⟩ (by simp [isChakrabortyConstraint, hj8])
      have ht : chakrabortyTarget 8 ⟨j, by omega⟩ = false := by
        simp [chakrabortyTarget, hj2, hj8]
      rwa [ht] at hbad
    have hz2 := hz 2 (by omega) (by omega)
    have hz3 := hz 3 (by omega) (by omega)
    have hz4 := hz 4 (by omega) (by omega)
    have hz5 := hz 5 (by omega) (by omega)
    have hz6 := hz 6 (by omega) (by omega)
    have hz7 := hz 7 (by omega) (by omega)
    simp only [x₀, decide_eq_false_iff_not, not_or, not_lt] at hz2 hz3 hz4 hz5 hz6 hz7
    omega
  let coords : Finset (Fin 2048) :=
    (univ : Finset (Fin 33)).image (fun c => ⟨62 * c.1 + 2, by omega⟩)
  have hcard_coords : #coords = 33 := by
    rw [card_image_of_injective _ (fun a b h => by
      have := congrArg Fin.val h
      dsimp at this
      ext; omega), card_univ, Fintype.card_fin]
  have hsens_coords : ∀ i ∈ coords, IsSensitiveCoord (chakrabortyFn 2048 8) x₀ i := by
    intro i hi
    obtain ⟨c, _, rfl⟩ := mem_image.mp hi
    change chakrabortyFn 2048 8 (Function.update x₀ ⟨62 * c.1 + 2, by omega⟩
        (!x₀ ⟨62 * c.1 + 2, by omega⟩)) ≠ chakrabortyFn 2048 8 x₀
    rw [hx₀_false]
    simp only [ne_eq, Bool.not_eq_false, chakrabortyFn_eq_true_iff]
    refine ⟨62 * c.1, by omega, (chakrabortyAuxFn_eq_true_iff (k := 8) (by omega) _).mpr ?_⟩
    intro p _hp
    rcases (show p.1 = 2 ∨ p.1 ≠ 2 from eq_or_ne p.1 2) with hp2 | hpne2
    · have hidx : (⟨62 * c.1 + p.1, by omega⟩ : Fin 2048) = ⟨62 * c.1 + 2, by omega⟩ := by
        ext; exact congrArg (62 * c.1 + ·) hp2
      rw [hidx, Function.update_self]
      have hx1 : x₀ ⟨62 * c.1 + 2, by omega⟩ = true := by
        have hmod : (62 * c.1 + 2) % 62 = 2 := by
          rw [Nat.mul_add_mod_self_left]
        simp only [x₀, decide_eq_true_eq, hmod]; decide
      have ht : chakrabortyTarget 8 p = false := by
        simp [chakrabortyTarget, hp2]
      rw [hx1, ht]; rfl
    · have hne : (⟨62 * c.1 + p.1, by omega⟩ : Fin 2048) ≠ ⟨62 * c.1 + 2, by omega⟩ := by
        intro h; apply hpne2; have hv : 62 * c.1 + p.1 = 62 * c.1 + 2 := congrArg Fin.val h; omega
      rw [Function.update_of_ne hne]
      rcases (show (2 ≤ p.1 ∧ p.1 < 8) ∨ ¬ (2 ≤ p.1 ∧ p.1 < 8) from em _) with ⟨hp2a, hp8⟩ | hnot
      · have hp3 : 3 ≤ p.1 := by omega
        have ht : chakrabortyTarget 8 p = false := by
          simp [chakrabortyTarget, hp2a, hp8]
        rw [ht]
        have hmod : (62 * c.1 + p.1) % 62 = p.1 := by
          rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        simp only [x₀, decide_eq_false_iff_not, not_or, not_lt, hmod]
        omega
      · have ht : chakrabortyTarget 8 p = true := by simp [chakrabortyTarget, hnot]
        rw [ht]
        have hmod : (62 * c.1 + p.1) % 62 = p.1 % 62 := by
          rw [Nat.mul_add_mod_self_left]
        simp only [x₀, decide_eq_true_eq, hmod]
        omega
  have hle33 : 33 ≤ sensitivityFor (chakrabortyFn 2048 8) false := by
    rw [← hcard_coords]
    exact (card_le_sensitivityAt hsens_coords).trans (sensitivityAt_le_sensitivityFor hx₀_false)
  omega

/-- **Refutation of Proposition 22(2)**: at `k = 8, n = 64`, `bs(f_{64, 8}) = 46 ≠ 8 = 64 / 8`. -/
theorem proposition22_part2_refuted :
    ∃ n k : ℕ, 8 ≤ k ∧ k * k ≤ n ∧ blockSensitivity (chakrabortyFn n k) ≠ n / k := by
  refine ⟨64, 8, by omega, by omega, ?_⟩
  have h : blockSensitivity (chakrabortyFn 64 8) = 46 :=
    (chakrabortyFn_square_measures (k := 8) (by omega)).2.1
  omega

/-- **Refutation of Proposition 23(1)**: at `k = 8, n = 64`, `deg(f_{64, 8}) = 46 > 8 = 64 / 8`. -/
theorem proposition23_part1_refuted :
    ∃ n k : ℕ, 8 ≤ k ∧ k * k ≤ n ∧ n / k < degree (chakrabortyFn n k) := by
  refine ⟨64, 8, by omega, by omega, ?_⟩
  have h : degree (chakrabortyFn 64 8) = 46 :=
    (chakrabortyFn_square_measures (k := 8) (by omega)).2.2
  omega

/-- **Proposition 23(2)**: For all `k ≥ 8` and `n ≥ k²`, `deg(f_{n, k})² ≥ n / k` (so
`deg(f_{n, k}) ≥ √(n / k)`). Proved unconditionally via `6k - 2 ≤ deg(f_{n, k})` for small `n`
and Theorem 7 (`bs ≤ deg²`) on disjoint length-`(k - 2)` sensitive blocks at `1ⁿ` for large `n`. -/
theorem proposition23_part2 {n k : ℕ} (hk : 8 ≤ k) (hn : k * k ≤ n) :
    (n : ℝ) / (k : ℝ) ≤ (degree (chakrabortyFn n k) : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [div_le_iff₀ hk_pos]
  by_cases hsmall : n ≤ k * (6 * k - 2) ^ 2
  · have hdeg := degree_chakrabortyFn_ge hk hn
    have hnat : n ≤ (degree (chakrabortyFn n k)) ^ 2 * k := by
      calc n ≤ k * (6 * k - 2) ^ 2 := hsmall
        _ ≤ k * (degree (chakrabortyFn n k)) ^ 2 :=
            Nat.mul_le_mul_left k (Nat.pow_le_pow_left hdeg 2)
        _ = (degree (chakrabortyFn n k)) ^ 2 * k := mul_comm _ _
    exact_mod_cast hnat
  · push Not at hsmall
    let ones : BitString n := fun _ => true
    have hones_false : chakrabortyFn n k ones = false := by
      rw [Bool.eq_false_iff, ne_eq, chakrabortyFn_eq_true_iff]
      rintro ⟨start, hst, haux⟩
      have hbad := (chakrabortyAuxFn_eq_true_iff hk _).mp haux ⟨2, by nlinarith [hk]⟩
        (by simp [isChakrabortyConstraint, hk]; omega)
      have ht : chakrabortyTarget k ⟨2, by nlinarith [hk]⟩ = false := by
        simp [chakrabortyTarget, show 2 < k by omega]
      rw [ht] at hbad
      simp [ones] at hbad
    set Q : ℕ := (n - k * k) / (k - 2) + 1
    have hQ_bound : ∀ q : Fin Q, ∀ m ∈ Ico (q.1 * (k - 2) + 2) (q.1 * (k - 2) + k), m < n := by
      intro q m hm
      have hlt := (mem_Ico.mp hm).2
      have hq : q.1 ≤ (n - k * k) / (k - 2) := Nat.lt_succ_iff.mp q.isLt
      have hmul : q.1 * (k - 2) ≤ n - k * k :=
        (Nat.mul_le_mul_right (k - 2) hq).trans (Nat.div_mul_le_self _ _)
      have hkk : k ≤ k * k := Nat.le_mul_self k
      omega
    let blk : Fin Q → Block n := fun q =>
      (Ico (q.1 * (k - 2) + 2) (q.1 * (k - 2) + k)).attachFin (hQ_bound q)
    have hblk_inj : Function.Injective blk := by
      intro q₁ q₂ heq
      by_contra hne
      have hm_lt : q₁.1 * (k - 2) + 2 < n := by
        have hq : q₁.1 ≤ (n - k * k) / (k - 2) := Nat.lt_succ_iff.mp q₁.isLt
        have hmul : q₁.1 * (k - 2) ≤ n - k * k :=
          (Nat.mul_le_mul_right (k - 2) hq).trans (Nat.div_mul_le_self _ _)
        have hkk : k ≤ k * k := Nat.le_mul_self k
        omega
      have hm : (⟨q₁.1 * (k - 2) + 2, hm_lt⟩ : Fin n) ∈ blk q₁ := by
        simp only [blk, mem_attachFin, mem_Ico]
        omega
      have hm2 : (⟨q₁.1 * (k - 2) + 2, hm_lt⟩ : Fin n) ∈ blk q₂ := by rwa [← heq]
      simp only [blk, mem_attachFin, mem_Ico] at hm hm2
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hstep : q₁.1 * (k - 2) + (k - 2) ≤ q₂.1 * (k - 2) := by
          simpa [add_mul, one_mul] using Nat.mul_le_mul_right (k - 2) hlt
        omega
      · have hstep : q₂.1 * (k - 2) + (k - 2) ≤ q₁.1 * (k - 2) := by
          simpa [add_mul, one_mul] using Nat.mul_le_mul_right (k - 2) hlt
        omega
    let F : Finset (Block n) := univ.image blk
    have hF_card : #F = Q := by
      rw [card_image_of_injective _ hblk_inj, card_univ, Fintype.card_fin]
    have hF_sens : IsSensitiveFamily (chakrabortyFn n k) ones F := by
      refine ⟨?_, ?_⟩
      · intro B hB
        obtain ⟨q, _, rfl⟩ := mem_image.mp hB
        change chakrabortyFn n k (flipBlock (blk q) ones) ≠ chakrabortyFn n k ones
        rw [hones_false]
        simp only [ne_eq, Bool.not_eq_false, chakrabortyFn_eq_true_iff]
        have hq : q.1 ≤ (n - k * k) / (k - 2) := Nat.lt_succ_iff.mp q.isLt
        have hmul : q.1 * (k - 2) ≤ n - k * k :=
          (Nat.mul_le_mul_right (k - 2) hq).trans (Nat.div_mul_le_self _ _)
        refine ⟨q.1 * (k - 2), by omega, (chakrabortyAuxFn_eq_true_iff hk _).mpr ?_⟩
        intro p _hp
        have hmem_iff : (⟨q.1 * (k - 2) + p.1, by omega⟩ : Fin n) ∈ blk q ↔
            2 ≤ p.1 ∧ p.1 < k := by
          simp [blk]
        by_cases hp0 : 2 ≤ p.1 ∧ p.1 < k
        · rw [flipBlock_apply_of_mem (hmem_iff.mpr hp0)]
          simp [ones, chakrabortyTarget, hp0]
        · rw [flipBlock_apply_of_notMem (mt hmem_iff.mp hp0)]
          simp [ones, chakrabortyTarget, hp0]
      · intro B₁ hB₁ B₂ hB₂ hBne
        obtain ⟨q₁, _, rfl⟩ := mem_image.mp hB₁
        obtain ⟨q₂, _, rfl⟩ := mem_image.mp hB₂
        have hqne : q₁.1 ≠ q₂.1 := fun h => hBne (congrArg blk (Fin.ext h))
        dsimp only [Function.onFun, id]
        rw [Finset.disjoint_left]
        intro m hm₁ hm₂
        simp only [blk, mem_attachFin, mem_Ico] at hm₁ hm₂
        rcases Nat.lt_or_gt_of_ne hqne with hlt | hlt
        · have hstep : q₁.1 * (k - 2) + (k - 2) ≤ q₂.1 * (k - 2) := by
            simpa [add_mul, one_mul] using Nat.mul_le_mul_right (k - 2) hlt
          omega
        · have hstep : q₂.1 * (k - 2) + (k - 2) ≤ q₁.1 * (k - 2) := by
            simpa [add_mul, one_mul] using Nat.mul_le_mul_right (k - 2) hlt
          omega
    have hbs_ge : Q ≤ blockSensitivity (chakrabortyFn n k) := by
      rw [← hF_card]
      exact card_le_blockSensitivity hF_sens
    have hrem : n - k * k < Q * (k - 2) := by
      have hdiv := Nat.lt_div_mul_add (a := n - k * k) (b := k - 2) (by omega)
      dsimp [Q]
      nlinarith
    have hk_cubed_le : k ^ 3 ≤ 2 * n := by
      have hk2_le : k ^ 2 ≤ 2 * (6 * k - 2) ^ 2 := by
        have h1 : k ≤ 6 * k - 2 := by omega
        calc k ^ 2 ≤ (6 * k - 2) ^ 2 := Nat.pow_le_pow_left h1 2
          _ ≤ 2 * (6 * k - 2) ^ 2 := by omega
      calc k ^ 3 = k * k ^ 2 := by ring
        _ ≤ k * (2 * (6 * k - 2) ^ 2) := Nat.mul_le_mul_left k hk2_le
        _ = 2 * (k * (6 * k - 2) ^ 2) := by ring
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 hsmall.le
    have hn_le_kQ : n ≤ k * Q := by
      have hmul_ineq : n * (k - 2) ≤ (k * Q) * (k - 2) := by
        have h1 : k * (n - k * k + 1) ≤ k * (Q * (k - 2)) :=
          Nat.mul_le_mul_left k hrem
        have hk3_eq : k * k ^ 2 = k ^ 3 := by ring
        zify [show 2 ≤ k by omega, hn] at h1 hk_cubed_le ⊢
        nlinarith
      exact Nat.le_of_mul_le_mul_right hmul_ineq (by omega)
    have hnat : n ≤ degree (chakrabortyFn n k) ^ 2 * k := by
      calc n ≤ k * Q := hn_le_kQ
        _ = Q * k := mul_comm _ _
        _ ≤ blockSensitivity (chakrabortyFn n k) * k := Nat.mul_le_mul_right k hbs_ge
        _ ≤ degree (chakrabortyFn n k) ^ 2 * k :=
            Nat.mul_le_mul_right k (theorem7_blockSensitivity_le_degree_sq _)
    exact_mod_cast hnat

/-- **Proposition 23(2) (square-root form)**: For all `k ≥ 8` and `n ≥ k²`,
`√(n / k) ≤ deg(f_{n, k})`. -/
theorem proposition23_part2_sqrt {n k : ℕ} (hk : 8 ≤ k) (hn : k * k ≤ n) :
    √((n : ℝ) / (k : ℝ)) ≤ (degree (chakrabortyFn n k) : ℝ) :=
  Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, proposition23_part2 hk hn⟩

end Papers.lipics_mfcs_2020_62

end
