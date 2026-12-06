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
- `Papers.lipics_mfcs_2020_62.sensitivityFor_true_chakrabortyFn_le`,
  `Papers.lipics_mfcs_2020_62.sensitivityFor_true_chakrabortyFn_eq`,
  `Papers.lipics_mfcs_2020_62.sensitivityFor_false_chakrabortyFn_le`,
  `Papers.lipics_mfcs_2020_62.sensitivityFor_false_chakrabortyFn_real_le`,
  `Papers.lipics_mfcs_2020_62.proposition23_part1_repaired`,
  `Papers.lipics_mfcs_2020_62.proposition23_part1_repaired_real`: repaired asymptotic upper
  bounds `s₁ = 6k - 2 = O(k)`, `s₀ ≤ 3n / k² = O(n / k²)`, and `deg ≤ 18n / k = O(n / k)`
  via Corollary 4.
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

/-! ### Repaired asymptotic upper bounds (`s₁ = O(k)`, `s₀ = O(n / k²)`, `deg = O(n / k)`) -/

/-- **Repaired Proposition 22(1) upper bound for `s₁`**: For all `k ≥ 8` and `n ≥ k²`,
every `1`-input has at most `6 * k - 2` sensitive coordinates, so `s₁(f_{n, k}) ≤ 6 * k - 2`. -/
theorem sensitivityFor_true_chakrabortyFn_le {n k : ℕ} (hk : 8 ≤ k) (_hn : k * k ≤ n) :
    sensitivityFor (chakrabortyFn n k) true ≤ 6 * k - 2 := by
  rw [sensitivityFor]
  refine Finset.sup_le fun x hx => ?_
  have hx_true : chakrabortyFn n k x = true := (mem_filter.mp hx).2
  obtain ⟨s, hs, haux⟩ := (chakrabortyFn_eq_true_iff x).mp hx_true
  have haux' := (chakrabortyAuxFn_eq_true_iff hk _).mp haux
  let C : Finset (Fin (k * k)) :=
    univ.filter fun p => isChakrabortyConstraint k p = true
  let shift : Fin (k * k) ↪ Fin n :=
    ⟨fun p => ⟨s + p.1, by omega⟩, fun p q h => Fin.ext (by
      have hv : s + p.1 = s + q.1 := congrArg Fin.val h
      omega)⟩
  have hsub : sensitiveCoords (chakrabortyFn n k) x ⊆ C.map shift := by
    intro i hi
    have hisens : IsSensitiveCoord (chakrabortyFn n k) x i := mem_sensitiveCoords.mp hi
    by_contra hnot
    have hagree : ∀ p : Fin (k * k), isChakrabortyConstraint k p = true →
        (Function.update x i (!x i)) ⟨s + p.1, by omega⟩ = chakrabortyTarget k p := by
      intro p hp
      have hne : (⟨s + p.1, by omega⟩ : Fin n) ≠ i := by
        intro heq
        apply hnot
        exact mem_map.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩, heq⟩
      rw [Function.update_of_ne hne]
      exact haux' p hp
    have htrue' : chakrabortyFn n k (Function.update x i (!x i)) = true :=
      (chakrabortyFn_eq_true_iff _).mpr ⟨s, hs, (chakrabortyAuxFn_eq_true_iff hk _).mpr hagree⟩
    change chakrabortyFn n k (Function.update x i (!x i)) ≠ chakrabortyFn n k x at hisens
    rw [hx_true, htrue'] at hisens
    exact hisens rfl
  calc sensitivityAt (chakrabortyFn n k) x
      = #(sensitiveCoords (chakrabortyFn n k) x) := rfl
    _ ≤ #(C.map shift) := card_le_card hsub
    _ = #C := card_map shift
    _ = 6 * k - 2 := card_filter_isChakrabortyConstraint hk

/-- **Repaired Proposition 22(1) exact `s₁`**: For all `k ≥ 8` and `n ≥ k²`,
`s₁(f_{n, k}) = 6 * k - 2` (in particular `s₁(f_{n, k}) = O(k)`). -/
theorem sensitivityFor_true_chakrabortyFn_eq {n k : ℕ} (hk : 8 ≤ k) (hn : k * k ≤ n) :
    sensitivityFor (chakrabortyFn n k) true = 6 * k - 2 :=
  le_antisymm (sensitivityFor_true_chakrabortyFn_le hk hn)
    (sensitivityFor_true_chakrabortyFn_ge hk hn)

private def IsNearAccepting (n k : ℕ) (x : BitString n) (s : ℕ) : Prop :=
  ∃ hs : s + k * k ≤ n, ∃ p : Fin (k * k),
    isChakrabortyConstraint k p = true ∧
    x ⟨s + p.1, by omega⟩ ≠ chakrabortyTarget k p ∧
    ∀ q : Fin (k * k), isChakrabortyConstraint k q = true → q ≠ p →
      x ⟨s + q.1, by omega⟩ = chakrabortyTarget k q

private theorem nearAccepting_pigeonhole {n k : ℕ} (x : BitString n) {s₁ s₂ : ℕ}
    (h1 : IsNearAccepting n k x s₁) (h2 : IsNearAccepting n k x s₂)
    (M : Finset ℕ)
    (hM : ∀ m ∈ M, ∃ (h1m : s₁ ≤ m ∧ m < s₁ + k * k) (h2m : s₂ ≤ m ∧ m < s₂ + k * k),
      isChakrabortyConstraint k ⟨m - s₁, by omega⟩ = true ∧
      isChakrabortyConstraint k ⟨m - s₂, by omega⟩ = true ∧
      chakrabortyTarget k ⟨m - s₁, by omega⟩ ≠ chakrabortyTarget k ⟨m - s₂, by omega⟩) :
    #M ≤ 2 := by
  obtain ⟨hs1, p₁, _, _, hp1_uniq⟩ := h1
  obtain ⟨hs2, p₂, _, _, hp2_uniq⟩ := h2
  have hsub : M ⊆ ({s₁ + p₁.1, s₂ + p₂.1} : Finset ℕ) := by
    intro m hm
    obtain ⟨h1m, h2m, hc1, hc2, hne⟩ := hM m hm
    by_cases heq1 : m = s₁ + p₁.1
    · simp [heq1]
    · have hq1ne : (⟨m - s₁, by omega⟩ : Fin (k * k)) ≠ p₁ := by
        intro h
        apply heq1
        have hv : m - s₁ = p₁.1 := congrArg Fin.val h
        omega
      have hx1 := hp1_uniq ⟨m - s₁, by omega⟩ hc1 hq1ne
      have hidx1 : (⟨s₁ + (m - s₁), by omega⟩ : Fin n) = ⟨m, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx1] at hx1
      have heq2 : m = s₂ + p₂.1 := by
        by_contra hne2
        have hq2ne : (⟨m - s₂, by omega⟩ : Fin (k * k)) ≠ p₂ := by
          intro h
          apply hne2
          have hv : m - s₂ = p₂.1 := congrArg Fin.val h
          omega
        have hx2 := hp2_uniq ⟨m - s₂, by omega⟩ hc2 hq2ne
        have hidx2 : (⟨s₂ + (m - s₂), by omega⟩ : Fin n) = ⟨m, by omega⟩ := by
          ext; dsimp; omega
        rw [hidx2] at hx2
        exact hne (hx1.symm.trans hx2)
      simp [heq2]
  exact (card_le_card hsub).trans card_le_two

private theorem isConstraint_of_lt_k {k : ℕ} (hk : 8 ≤ k) (p : Fin (k * k)) (hp : p.1 < k) :
    isChakrabortyConstraint k p = true := by
  simp [isChakrabortyConstraint, hk, hp]

private theorem isConstraint_of_mod_lt_five {k : ℕ} (hk : 8 ≤ k) (p : Fin (k * k))
    (hp_ge : k ≤ p.1) (hp_mod : p.1 % k < 5) :
    isChakrabortyConstraint k p = true := by
  simp [isChakrabortyConstraint, hk, hp_ge, hp_mod]

private theorem target_true_of_lt_two {k : ℕ} (p : Fin (k * k)) (hp : p.1 < 2) :
    chakrabortyTarget k p = true := by
  simp [chakrabortyTarget]; omega

private theorem target_true_of_ge_k {k : ℕ} (p : Fin (k * k)) (hp : k ≤ p.1) :
    chakrabortyTarget k p = true := by
  simp [chakrabortyTarget]; omega

private theorem target_false_of_two_le_lt_k {k : ℕ} (p : Fin (k * k))
    (hp1 : 2 ≤ p.1) (hp2 : p.1 < k) :
    chakrabortyTarget k p = false := by
  simp [chakrabortyTarget, hp1, hp2]

private theorem nearAccepting_gap {n k : ℕ} (hk : 8 ≤ k) (x : BitString n) {s₁ s₂ : ℕ}
    (h1 : IsNearAccepting n k x s₁) (h2 : IsNearAccepting n k x s₂)
    (hlt : s₁ < s₂) (hle : s₂ - s₁ ≤ k * k - k) :
    s₂ = s₁ + 1 := by
  by_contra hne1
  have hd2 : 2 ≤ s₂ - s₁ := by omega
  have hkk_ge : 8 * k ≤ k * k := by nlinarith [hk]
  by_cases hsmall : s₂ - s₁ ≤ k - 3
  · let M : Finset ℕ := {s₂, s₂ + 1, s₁ + k, s₁ + k + 1}
    have hMcard : #M = 4 := by
      dsimp [M]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp
      · simp; omega
      · simp; omega
    have hM_le := nearAccepting_pigeonhole x h1 h2 M fun m hm => by
      simp only [M, mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          isConstraint_of_lt_k hk _ (by dsimp; omega),
          isConstraint_of_lt_k hk _ (by dsimp; omega), ?_⟩
        rw [target_false_of_two_le_lt_k _ (by dsimp; omega) (by dsimp; omega),
          target_true_of_lt_two _ (by dsimp; omega)]
        simp
      · refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          isConstraint_of_lt_k hk _ (by dsimp; omega),
          isConstraint_of_lt_k hk _ (by dsimp; omega), ?_⟩
        rw [target_false_of_two_le_lt_k _ (by dsimp; omega) (by dsimp; omega),
          target_true_of_lt_two _ (by dsimp; omega)]
        simp
      · refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          isConstraint_of_mod_lt_five hk _ (by dsimp; omega) (by
            dsimp; rw [Nat.add_sub_cancel_left, Nat.mod_self]; omega),
          isConstraint_of_lt_k hk _ (by dsimp; omega), ?_⟩
        rw [target_true_of_ge_k _ (by dsimp; omega),
          target_false_of_two_le_lt_k _ (by dsimp; omega) (by dsimp; omega)]
        simp
      · refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          isConstraint_of_mod_lt_five hk _ (by dsimp; omega) (by
            dsimp
            rw [show s₁ + k + 1 - s₁ = k + 1 by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
            omega),
          isConstraint_of_lt_k hk _ (by dsimp; omega), ?_⟩
        rw [target_true_of_ge_k _ (by dsimp; omega),
          target_false_of_two_le_lt_k _ (by dsimp; omega) (by dsimp; omega)]
        simp
    omega
  · have hge : k - 2 ≤ s₂ - s₁ := by omega
    let a : ℕ := s₂ - s₁ + 2
    have ha_ge : k ≤ a := by dsimp [a]; omega
    have ha_top : a + (k - 3) ≤ k * k - 1 := by dsimp [a]; omega
    have hk_pos : 0 < k := by omega
    have hex_three : ∃ q₁ q₂ q₃ : ℕ, q₁ < q₂ ∧ q₂ < q₃ ∧
        a ≤ q₁ ∧ q₃ ≤ a + (k - 3) ∧ q₁ % k < 5 ∧ q₂ % k < 5 ∧ q₃ % k < 5 := by
      let q₀ := a / k
      let r₀ := a % k
      have hdiv : q₀ * k + r₀ = a := by rw [mul_comm]; exact Nat.div_add_mod a k
      have hr₀_lt : r₀ < k := Nat.mod_lt a hk_pos
      have hq₀_lt : q₀ < k := by
        by_contra hnot
        have h1 : k * k ≤ q₀ * k := Nat.mul_le_mul_right k (by omega)
        omega
      have hq0k_le : q₀ * k ≤ a := by omega
      by_cases hr2 : r₀ ≤ 2
      · refine ⟨a, a + 1, a + 2, by omega, by omega, le_rfl, by omega, ?_, ?_, ?_⟩
        · change r₀ < 5; omega
        · have hmod1 : (a + 1) % k = r₀ + 1 := by
            rw [← hdiv, add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hmod2 : (a + 2) % k = r₀ + 2 := by
            rw [← hdiv, add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          omega
      · have hq₀1_lt : q₀ + 1 < k := by
          by_contra hnot
          have hqeq : q₀ = k - 1 := by omega
          have hqmul : q₀ * k + k = k * k := by
            rw [hqeq]; zify [show 1 ≤ k by omega]; ring
          omega
        have hq1_mul : (q₀ + 1) * k = q₀ * k + k := by ring
        by_cases hr3 : r₀ = 3
        · refine ⟨a, a + 1, (q₀ + 1) * k, by omega, by omega, le_rfl, by omega, ?_, ?_, ?_⟩
          · change r₀ < 5; omega
          · have hmod1 : (a + 1) % k = 4 := by
              rw [← hdiv, hr3, add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · rw [Nat.mul_mod_left]; omega
        · by_cases hr4 : r₀ = 4
          · refine ⟨a, (q₀ + 1) * k, (q₀ + 1) * k + 1, by omega, by omega, le_rfl, by omega,
              ?_, ?_, ?_⟩
            · change r₀ < 5; omega
            · rw [Nat.mul_mod_left]; omega
            · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
          · have hr5 : 5 ≤ r₀ := by omega
            refine ⟨(q₀ + 1) * k, (q₀ + 1) * k + 1, (q₀ + 1) * k + 2,
              by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
            · rw [Nat.mul_mod_left]; omega
            · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨q₁, q₂, q₃, h12, h23, hq1_ge, hq3_le, hm1, hm2, hm3⟩ := hex_three
    let M : Finset ℕ := {s₁ + q₁, s₁ + q₂, s₁ + q₃}
    have hMcard : #M = 3 := by
      dsimp [M]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      all_goals (simp; omega)
    have hM_le := nearAccepting_pigeonhole x h1 h2 M fun m hm => by
      simp only [M, mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          isConstraint_of_mod_lt_five hk _ (by dsimp; omega) (by
            dsimp; rw [Nat.add_sub_cancel_left]; exact hm1),
          isConstraint_of_lt_k hk _ (by dsimp; omega), ?_⟩
        rw [target_true_of_ge_k _ (by dsimp; omega),
          target_false_of_two_le_lt_k _ (by dsimp; omega) (by dsimp; omega)]
        simp
      · refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          isConstraint_of_mod_lt_five hk _ (by dsimp; omega) (by
            dsimp; rw [Nat.add_sub_cancel_left]; exact hm2),
          isConstraint_of_lt_k hk _ (by dsimp; omega), ?_⟩
        rw [target_true_of_ge_k _ (by dsimp; omega),
          target_false_of_two_le_lt_k _ (by dsimp; omega) (by dsimp; omega)]
        simp
      · refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          isConstraint_of_mod_lt_five hk _ (by dsimp; omega) (by
            dsimp; rw [Nat.add_sub_cancel_left]; exact hm3),
          isConstraint_of_lt_k hk _ (by dsimp; omega), ?_⟩
        rw [target_true_of_ge_k _ (by dsimp; omega),
          target_false_of_two_le_lt_k _ (by dsimp; omega) (by dsimp; omega)]
        simp
    omega

private theorem card_nearAccepting_window_le {n k : ℕ} (hk : 8 ≤ k) (x : BitString n)
    [DecidablePred (IsNearAccepting n k x)] (B : ℕ) :
    #{s ∈ Ico B (B + (k * k - k + 1)) | IsNearAccepting n k x s} ≤ 2 := by
  set S := (Ico B (B + (k * k - k + 1))).filter (fun s => IsNearAccepting n k x s)
  by_contra hgt
  have h3 : 3 ≤ #S := by omega
  have hSne : S.Nonempty := card_pos.mp (by omega)
  let s₁ := S.min' hSne
  let s₃ := S.max' hSne
  have hs1_mem : s₁ ∈ S := min'_mem S hSne
  have hs3_mem : s₃ ∈ S := max'_mem S hSne
  have hrem_ne : ((S.erase s₁).erase s₃).Nonempty := by
    rw [← card_pos]
    have hc1 : #(S.erase s₁) = #S - 1 := card_erase_of_mem hs1_mem
    have hs3_er : s₃ ∈ S.erase s₁ := mem_erase.mpr ⟨by
      intro heq
      have hcard1 : #S ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        have h1 : s₁ ≤ a := min'_le S a ha
        have h2 : a ≤ s₃ := le_max' S a ha
        have h3' : s₁ ≤ b := min'_le S b hb
        have h4' : b ≤ s₃ := le_max' S b hb
        omega
      omega, hs3_mem⟩
    have hc2 : #((S.erase s₁).erase s₃) = #(S.erase s₁) - 1 := card_erase_of_mem hs3_er
    omega
  obtain ⟨s₂, hs2_er⟩ := hrem_ne
  have hs2_ne3 : s₂ ≠ s₃ := (mem_erase.mp hs2_er).1
  have hs2_ne1 : s₂ ≠ s₁ := (mem_erase.mp (mem_erase.mp hs2_er).2).1
  have hs2_mem : s₂ ∈ S := (mem_erase.mp (mem_erase.mp hs2_er).2).2
  have hs12 : s₁ < s₂ := lt_of_le_of_ne (min'_le S s₂ hs2_mem) hs2_ne1.symm
  have hs23 : s₂ < s₃ := lt_of_le_of_ne (le_max' S s₂ hs2_mem) hs2_ne3
  have hs1_Ico := (mem_filter.mp hs1_mem).1
  have hs3_Ico := (mem_filter.mp hs3_mem).1
  rw [mem_Ico] at hs1_Ico hs3_Ico
  have h1 := (mem_filter.mp hs1_mem).2
  have h2 := (mem_filter.mp hs2_mem).2
  have h3' := (mem_filter.mp hs3_mem).2
  have hgap12 := nearAccepting_gap hk x h1 h2 hs12 (by omega)
  have hgap23 := nearAccepting_gap hk x h2 h3' hs23 (by omega)
  have hkk_ge : 8 * k ≤ k * k := by nlinarith [hk]
  have hgap13 := nearAccepting_gap hk x h1 h3' (hs12.trans hs23) (by omega)
  omega

/-- **Repaired Proposition 22(1) upper bound for `s₀`**: For all `k ≥ 8` and `n ≥ k²`,
`k² * s₀(f_{n, k}) ≤ 3 * n` (so `s₀(f_{n, k}) = O(n / k²)`). -/
theorem sensitivityFor_false_chakrabortyFn_le {n k : ℕ} (hk : 8 ≤ k) (hn : k * k ≤ n) :
    k * k * sensitivityFor (chakrabortyFn n k) false ≤ 3 * n := by
  classical
  rw [sensitivityFor]
  have hsup_le : ∀ x ∈ univ.filter (fun x => chakrabortyFn n k x = false),
      k * k * sensitivityAt (chakrabortyFn n k) x ≤ 3 * n := by
    intro x hx
    have hx_false : chakrabortyFn n k x = false := (mem_filter.mp hx).2
    have hex_near : ∀ i ∈ sensitiveCoords (chakrabortyFn n k) x,
        ∃ s : ℕ, IsNearAccepting n k x s ∧ s ≤ i.1 ∧ i.1 < s + k * k ∧
          ∃ hlt : i.1 - s < k * k,
            isChakrabortyConstraint k ⟨i.1 - s, hlt⟩ = true ∧
            x i ≠ chakrabortyTarget k ⟨i.1 - s, hlt⟩ := by
      intro i hi
      have hisens : IsSensitiveCoord (chakrabortyFn n k) x i := mem_sensitiveCoords.mp hi
      change chakrabortyFn n k (Function.update x i (!x i)) ≠ chakrabortyFn n k x at hisens
      rw [hx_false, ne_eq, Bool.not_eq_false] at hisens
      obtain ⟨s, hs, haux⟩ := (chakrabortyFn_eq_true_iff _).mp hisens
      have haux' := (chakrabortyAuxFn_eq_true_iff hk _).mp haux
      have hex_p : ∃ p : Fin (k * k), isChakrabortyConstraint k p = true ∧
          x ⟨s + p.1, by omega⟩ ≠ chakrabortyTarget k p := by
        by_contra hnone
        push Not at hnone
        have htrue_x : chakrabortyFn n k x = true :=
          (chakrabortyFn_eq_true_iff x).mpr ⟨s, hs, (chakrabortyAuxFn_eq_true_iff hk _).mpr hnone⟩
        rw [htrue_x] at hx_false
        simp at hx_false
      obtain ⟨p, hpC, hpne⟩ := hex_p
      have hip : i = ⟨s + p.1, by omega⟩ := by
        by_contra hne
        have hagree := haux' p hpC
        rw [Function.update_of_ne (Ne.symm hne)] at hagree
        exact hpne hagree
      have hi_val : i.1 = s + p.1 := congrArg Fin.val hip
      have hp_lt := p.isLt
      have hlt_sub : i.1 - s < k * k := by omega
      have hp_eq_sub : (⟨i.1 - s, hlt_sub⟩ : Fin (k * k)) = p := by ext; simp [hi_val]
      refine ⟨s, ⟨hs, p, hpC, hpne, fun q hq hqp => ?_⟩, by omega, by omega, hlt_sub, ?_, ?_⟩
      · have hagree := haux' q hq
        have hne_i : (⟨s + q.1, by omega⟩ : Fin n) ≠ i := by
          intro h
          apply hqp
          ext
          have hv : s + q.1 = i.1 := congrArg Fin.val h
          omega
        rwa [Function.update_of_ne hne_i] at hagree
      · rw [hp_eq_sub]; exact hpC
      · rw [hp_eq_sub]
        have hidx : (⟨s + p.1, by omega⟩ : Fin n) = i := hip.symm
        rwa [← hidx]
    let startOf (i : Fin n) : ℕ :=
      if hi : i ∈ sensitiveCoords (chakrabortyFn n k) x then
        Classical.choose (hex_near i hi)
      else 0
    have hstart_inj : Set.InjOn startOf (sensitiveCoords (chakrabortyFn n k) x) := by
      intro i₁ hi₁ i₂ hi₂ heq
      have h1_def : startOf i₁ = Classical.choose (hex_near i₁ hi₁) := by
        dsimp only [startOf]
        split_ifs with h
        · rfl
        · exact absurd (mem_coe.mp hi₁) h
      have h2_def : startOf i₂ = Classical.choose (hex_near i₂ hi₂) := by
        dsimp only [startOf]
        split_ifs with h
        · rfl
        · exact absurd (mem_coe.mp hi₂) h
      set s₁ := Classical.choose (hex_near i₁ hi₁)
      set s₂ := Classical.choose (hex_near i₂ hi₂)
      obtain ⟨hn1, hi1_ge, hi1_lt, hlt1, hc1, hne1⟩ := Classical.choose_spec (hex_near i₁ hi₁)
      obtain ⟨_, hi2_ge, hi2_lt, hlt2, hc2, hne2⟩ := Classical.choose_spec (hex_near i₂ hi₂)
      have hs_eq : s₁ = s₂ := h1_def.symm.trans (heq.trans h2_def)
      obtain ⟨hs1_le, p, _, _, hp_uniq⟩ := hn1
      let q₁ : Fin (k * k) := ⟨i₁.1 - s₁, hlt1⟩
      let q₂ : Fin (k * k) := ⟨i₂.1 - s₁, by omega⟩
      have hq1_p : q₁ = p := by
        by_contra hqne
        have heq_x := hp_uniq q₁ hc1 hqne
        have hidx : (⟨s₁ + q₁.1, by omega⟩ : Fin n) = i₁ := by ext; dsimp [q₁]; omega
        rw [hidx] at heq_x
        exact hne1 heq_x
      have hq2_p : q₂ = p := by
        by_contra hqne
        have hq2_eq : q₂ = ⟨i₂.1 - s₂, hlt2⟩ := by ext; simp [q₂, hs_eq]
        have hc2' : isChakrabortyConstraint k q₂ = true := hq2_eq ▸ hc2
        have heq_x := hp_uniq q₂ hc2' hqne
        have hidx : (⟨s₁ + q₂.1, by omega⟩ : Fin n) = i₂ := by ext; dsimp [q₂]; omega
        rw [hidx] at heq_x
        apply hne2
        rw [← hq2_eq]
        exact heq_x
      have hq_eq : q₁.1 = q₂.1 := congrArg Fin.val (hq1_p.trans hq2_p.symm)
      ext
      dsimp [q₁, q₂] at hq_eq
      omega
    let W : ℕ := k * k - k + 1
    let M : ℕ := (n - k * k) / W + 1
    let starts : Finset ℕ := (Ico 0 (n - k * k + 1)).filter (fun s => IsNearAccepting n k x s)
    have hmap_sub : (sensitiveCoords (chakrabortyFn n k) x).image startOf ⊆ starts := by
      intro s hs
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
      have hs_def : startOf i = Classical.choose (hex_near i hi) := by
        dsimp only [startOf]; split_ifs; rfl
      rw [hs_def]
      obtain ⟨hnear, _⟩ := Classical.choose_spec (hex_near i hi)
      have hs_le := hnear.1
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, hnear⟩
    have hcard_sens : sensitivityAt (chakrabortyFn n k) x ≤ #starts := by
      calc sensitivityAt (chakrabortyFn n k) x
          = #(sensitiveCoords (chakrabortyFn n k) x) := rfl
        _ = #((sensitiveCoords (chakrabortyFn n k) x).image startOf) :=
            (card_image_of_injOn hstart_inj).symm
        _ ≤ #starts := card_le_card hmap_sub
    have hstarts_cov : starts ⊆ (range M).biUnion
        (fun m => (Ico (m * W) (m * W + W)).filter (fun s => IsNearAccepting n k x s)) := by
      intro s hs
      have hs_Ico := (mem_filter.mp hs).1
      have hs_near := (mem_filter.mp hs).2
      rw [mem_Ico] at hs_Ico
      have hW_pos : 0 < W := by dsimp [W]; nlinarith [hk]
      refine mem_biUnion.mpr ⟨s / W, mem_range.mpr ?_, mem_filter.mpr ⟨mem_Ico.mpr ?_, hs_near⟩⟩
      · have hdiv_le : s / W ≤ (n - k * k) / W := Nat.div_le_div_right (by omega)
        dsimp [M]; omega
      · have hdm := Nat.div_add_mod s W
        have hmod := Nat.mod_lt s hW_pos
        rw [mul_comm] at hdm
        omega
    have hstarts_le : #starts ≤ 2 * M := by
      calc #starts
          ≤ #((range M).biUnion (fun m =>
              (Ico (m * W) (m * W + W)).filter (fun s => IsNearAccepting n k x s))) :=
            card_le_card hstarts_cov
        _ ≤ ∑ m ∈ range M,
              #((Ico (m * W) (m * W + W)).filter (fun s => IsNearAccepting n k x s)) :=
            card_biUnion_le
        _ ≤ ∑ _m ∈ range M, 2 :=
            sum_le_sum fun m _ => card_nearAccepting_window_le hk x (m * W)
        _ = 2 * M := by rw [sum_const, card_range, smul_eq_mul, mul_comm]
    have hkk_le : k * k * (2 * M) ≤ 3 * n := by
      have hqW : ((n - k * k) / W) * W ≤ n - k * k := Nat.div_mul_le_self _ _
      have h78 : 7 * (k * k) ≤ 8 * W := by
        dsimp [W]
        zify [show k ≤ k * k by nlinarith [hk]]
        nlinarith [hk]
      have h7q : 7 * (k * k * ((n - k * k) / W)) ≤ 8 * (n - k * k) := by
        calc 7 * (k * k * ((n - k * k) / W))
            = (7 * (k * k)) * ((n - k * k) / W) := by ring
          _ ≤ (8 * W) * ((n - k * k) / W) := Nat.mul_le_mul_right _ h78
          _ = 8 * (((n - k * k) / W) * W) := by ring
          _ ≤ 8 * (n - k * k) := Nat.mul_le_mul_left 8 hqW
      have h7mul : 7 * (k * k * (2 * M)) ≤ 7 * (3 * n) := by
        dsimp [M]
        zify [hn] at h7q ⊢
        nlinarith [hk]
      omega
    calc k * k * sensitivityAt (chakrabortyFn n k) x
        ≤ k * k * #starts := Nat.mul_le_mul_left _ hcard_sens
      _ ≤ k * k * (2 * M) := Nat.mul_le_mul_left _ hstarts_le
      _ ≤ 3 * n := hkk_le
  refine Finset.sup_induction (p := fun y => k * k * y ≤ 3 * n) ?_ ?_ fun x hx => hsup_le x hx
  · simp
  · intro a ha b hb
    rcases le_total a b with h | h
    · simpa [sup_of_le_right h] using hb
    · simpa [sup_of_le_left h] using ha

/-- **Repaired Proposition 22(1) (`s₀ = O(n / k²)`, real form)**: For all `k ≥ 8` and `n ≥ k²`,
`s₀(f_{n, k}) ≤ 3 * (n / k²)`. -/
theorem sensitivityFor_false_chakrabortyFn_real_le {n k : ℕ} (hk : 8 ≤ k) (hn : k * k ≤ n) :
    (sensitivityFor (chakrabortyFn n k) false : ℝ) ≤ 3 * ((n : ℝ) / (k : ℝ) ^ 2) := by
  have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  rw [mul_div_assoc', le_div_iff₀ hk2_pos]
  have hnat := sensitivityFor_false_chakrabortyFn_le hk hn
  have hR : ((k * k * sensitivityFor (chakrabortyFn n k) false : ℕ) : ℝ) ≤ ((3 * n : ℕ) : ℝ) :=
    by exact_mod_cast hnat
  push_cast at hR
  linarith

/-- **Repaired Proposition 23(1) (`deg = O(n / k)` via Corollary 4)**: Combining
`corollary4_degree_le_sensitivityFor_mul` (`deg ≤ s₀ * s₁`) with the repaired sensitivity bounds
(`s₀ ≤ 3n / k²` and `s₁ ≤ 6k - 2`) yields `k * deg(f_{n, k}) ≤ 18 * n` for all `k ≥ 8`,
`n ≥ k²`. -/
theorem proposition23_part1_repaired {n k : ℕ} (hk : 8 ≤ k) (hn : k * k ≤ n) :
    k * degree (chakrabortyFn n k) ≤ 18 * n := by
  have hcor4 := corollary4_degree_le_sensitivityFor_mul (chakrabortyFn n k)
  have hs0 := sensitivityFor_false_chakrabortyFn_le hk hn
  have hs1 := sensitivityFor_true_chakrabortyFn_le hk hn
  have hkk : k * (k * degree (chakrabortyFn n k)) ≤ k * (18 * n) := by
    calc k * (k * degree (chakrabortyFn n k))
        = (k * k) * degree (chakrabortyFn n k) := by ring
      _ ≤ (k * k) * (sensitivityFor (chakrabortyFn n k) false *
            sensitivityFor (chakrabortyFn n k) true) := Nat.mul_le_mul_left _ hcor4
      _ = (k * k * sensitivityFor (chakrabortyFn n k) false) *
            sensitivityFor (chakrabortyFn n k) true := by ring
      _ ≤ (3 * n) * (6 * k - 2) := Nat.mul_le_mul hs0 hs1
      _ ≤ (3 * n) * (6 * k) := Nat.mul_le_mul_left _ (by omega)
      _ = k * (18 * n) := by ring
  exact Nat.le_of_mul_le_mul_left hkk (by omega)

/-- **Repaired Proposition 23(1) (`deg = O(n / k)`, real form)**: For all `k ≥ 8` and `n ≥ k²`,
`deg(f_{n, k}) ≤ 18 * (n / k)`. -/
theorem proposition23_part1_repaired_real {n k : ℕ} (hk : 8 ≤ k) (hn : k * k ≤ n) :
    (degree (chakrabortyFn n k) : ℝ) ≤ 18 * ((n : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [mul_div_assoc', le_div_iff₀ hk_pos]
  have hnat := proposition23_part1_repaired hk hn
  have hR : ((k * degree (chakrabortyFn n k) : ℕ) : ℝ) ≤ ((18 * n : ℕ) : ℝ) :=
    by exact_mod_cast hnat
  push_cast at hR
  linarith

end Papers.lipics_mfcs_2020_62

end
