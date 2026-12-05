module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Nikhil S. Mande, Rajat
   Mittal, Tulasimohan Molli, Manaswi Paraashar, Swagato Sanyal, "Tight Chang's-lemma-type
   bounds for Boolean functions", arXiv:2012.02335, https://arxiv.org/abs/2012.02335. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02335.Constructions

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier Parameters of Standard Addressing Constructions (`arXiv:2012.02335`, Section 6.2)

This module proves the exact Fourier parameters (`weight`, `sparsity`, `rank`, `maxSuppEntropy`,
and `maxRankEntropy`) of the Addressing-of-AND function `AD_{t, t'}` (`claim:properties of AD` and
`obs:Fourier coeff of AD`), the AND-of-Bent function `AB_{t', ℓ}` (`claim:properties of AND of
Bent`), the Addressing-of-AND-of-Bent function `AAB_{t, t', ℓ}` (`claim:properties of AAB`), and
the Addressing-of-Huge-AND function `AD_{t, t', a}` (`claim:properties of AD_3`), together with
the concrete counterexample witnesses `andOfBent_sparsity_ne_literal` and
`adAndOfBent_sparsity_ne_literal` documented in `Papers/arxiv_2012_02335/README.md`.
-/

public section

namespace Papers.arxiv_2012_02335

open Cslib Cslib.BitString Finset PaperLib PaperLib.BooleanFunction
open scoped BigOperators

section PropertiesOfAdAndAndBent

/-- Claim `claim:properties of ADtt'` (`main.tex:1682`): for `m ≥ 1` (`t = 2^m ≥ 2`) and `m' ≥ 3`
(`t' = 2^{m'} > 4`), the function `AD_{t, t'} = adAnd m m'` satisfies:
* `r(AD_{t, t'}) = t * m' + m`,
* `k(AD_{t, t'}) = 1 + t^2 * (t' - 1)`,
* `k'(AD_{t, t'}) = k''(AD_{t, t'}) = t * t' / 2`,
* `δ(AD_{t, t'}) = 1 / t'`. -/
public theorem properties_of_adAnd {m m' : ℕ} (hm : 1 ≤ m) (hm' : 3 ≤ m') :
    let t := 2 ^ m
    let t' := 2 ^ m'
    rank (adAnd m m') = t * m' + m ∧
    sparsity (adAnd m m') = 1 + t ^ 2 * (t' - 1) ∧
    maxSuppEntropy (adAnd m m') = (t : ℝ) * (t' : ℝ) / 2 ∧
    maxRankEntropy (adAnd m m') = (t : ℝ) * (t' : ℝ) / 2 ∧
    weight (adAnd m m') = 1 / (t' : ℝ) := by
  intro t t'
  have hm'2 : 2 ≤ m' := by omega
  have hm'1 : 1 ≤ m' := by omega
  obtain ⟨hr, hk, hk', hk'', hδ⟩ := properties_of_boolAnd hm'2
  have ht'_ge8 : (8 : ℝ) ≤ (t' : ℝ) := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (2 : ℝ) ^ m' := pow_le_pow_right₀ (by norm_num) hm'
      _ = (t' : ℝ) := by dsimp [t']; push_cast; rfl
  have hnonconst : ∃ x y : Fin m' → Bool, boolAnd m' x ≠ boolAnd m' y := by
    refine ⟨fun _ ↦ false, fun _ ↦ true, ?_⟩
    have i₀ : Fin m' := ⟨0, hm'1⟩
    have hf : boolAnd m' (fun _ ↦ false) = false :=
      decide_eq_false fun h ↦ Bool.false_ne_true (h i₀)
    have ht' : boolAnd m' (fun _ ↦ true) = true := decide_eq_true fun _ ↦ rfl
    rw [hf, ht']; exact Bool.false_ne_true
  let S₀ : Finset (Fin m') := {⟨0, by omega⟩}
  have hS₀_abs : |boolFourierCoeff (boolAnd m') S₀| = 2 / (t' : ℝ) := by
    rw [fourierCoeff_boolAnd hm'1 S₀, ite_eq_right (singleton_ne_empty _), abs_div, abs_mul,
      abs_neg_one_pow]
    simp [t', abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m')]
  have h0_abs : |boolFourierCoeff (boolAnd m') ∅| = 1 - 2 / (t' : ℝ) := by
    have hle : 2 / (2 : ℝ) ^ m' ≤ 1 / 4 := by
      have : (2 : ℝ) ^ m' = (t' : ℝ) := by dsimp [t']; push_cast; rfl
      rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [fourierCoeff_boolAnd hm'1 ∅, ite_eq_left rfl, abs_of_pos (by linarith)]
    dsimp [t']; push_cast; rfl
  have hS₀ : ∃ S : Finset (Fin m'), S ≠ ∅ ∧ boolFourierCoeff (boolAnd m') S ≠ 0 ∧
      |boolFourierCoeff (boolAnd m') S| ≤ |boolFourierCoeff (boolAnd m') ∅| := by
    refine ⟨S₀, singleton_ne_empty _, ?_, ?_⟩
    · rw [← abs_pos, hS₀_abs]; positivity
    · rw [hS₀_abs, h0_abs]
      have : 2 / (t' : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
  obtain ⟨cr, ck, ck', ck'', cδ⟩ := composition_lemma hm hnonconst hS₀
  change rank (adAnd m m') = _ at cr
  change sparsity (adAnd m m') = _ at ck
  change maxSuppEntropy (adAnd m m') = _ at ck'
  change maxRankEntropy (adAnd m m') = _ at ck''
  change weight (adAnd m m') = _ at cδ
  rw [hr] at cr
  rw [hk] at ck
  rw [hk'] at ck'
  rw [hk''] at ck''
  rw [hδ] at cδ
  exact ⟨cr, ck, by simpa [t, t', mul_div_assoc] using ck',
    by simpa [t, t', mul_div_assoc] using ck'', by simpa [t'] using cδ⟩

/-- Exact magnitude of every nonempty Fourier coefficient of `AD_{t, t'}` (Equation
`eq:all fcoeffs except emptyset equal adtt'`, `main.tex:2750`). -/
public theorem abs_fourierCoeff_adAnd_of_mem_supp {m m' : ℕ} (hm' : 1 ≤ m')
    {W : Finset (Fin m ⊕ ((Fin m → Bool) × Fin m'))}
    (hW : W ∈ supp (adAnd m m')) (hne : W ≠ ∅) :
    |boolFourierCoeff (adAnd m m') W| = 2 / ((2 : ℝ) ^ m * (2 : ℝ) ^ m') := by
  have hfc := fourierCoeff_uniformComposedAddressing m (boolAnd m') W
  dsimp only at hfc
  rw [ite_eq_right hne] at hfc
  change boolFourierCoeff (adAnd m m') W = _ at hfc
  have hnz : boolFourierCoeff (adAnd m m') W ≠ 0 := mem_boolSupport.1 hW
  rw [hfc] at hnz ⊢
  obtain ⟨b, _, hb_nz⟩ := exists_ne_zero_of_sum_ne_zero hnz
  have hcond : (univ.filter fun j ↦ Sum.inr (b, j) ∈ W) ≠ ∅ ∧
      ∀ b', b' ≠ b → (univ.filter fun j ↦ Sum.inr (b', j) ∈ W) = ∅ := by
    by_contra hc; rw [ite_eq_right hc] at hb_nz; exact hb_nz rfl
  rw [sum_eq_single b]
  · rw [ite_eq_left hcond, fourierCoeff_boolAnd hm' _, ite_eq_right hcond.1, abs_div, abs_mul,
    abs_chi,
      mul_one, abs_div, abs_mul, abs_neg_one_pow]
    simp only [Nat.abs_ofNat, mul_one, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m'),
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
    rw [div_div, mul_comm ((2 : ℝ) ^ m') ((2 : ℝ) ^ m)]
  · intro b' _ hb'
    exact ite_eq_right fun h ↦ h.1 (hcond.2 b' hb')
  · simp

/-- Exact Fourier coefficients of `firstBitTwistAnd m' g` for `m' ≥ 1` (unifying Equation
`eq: abFourier` at `main.tex:1905` and Claim `claim:mAND Fourier expansion` at `main.tex:2189`). -/
public theorem fourierCoeff_firstBitTwistAnd {m' : ℕ} (hm' : 1 ≤ m') {κ : Type*} [Fintype κ]
    [DecidableEq κ] (g : (κ → Bool) → Bool) (W : Finset (Fin m' ⊕ κ)) :
    let S : Finset (Fin m') := univ.filter fun i ↦ Sum.inl i ∈ W
    let T : Finset κ := univ.filter fun j ↦ Sum.inr j ∈ W
    let i₀ : Fin m' := ⟨0, hm'⟩
    boolFourierCoeff (firstBitTwistAnd m' g) W =
      if i₀ ∈ S then
        2 * (-1 : ℝ) ^ (#S + 1) * boolFourierCoeff g T / (2 : ℝ) ^ m'
      else if T = ∅ then
        if S = ∅ then 1 - 2 / (2 : ℝ) ^ m'
        else 2 * (-1 : ℝ) ^ (#S + 1) / (2 : ℝ) ^ m'
      else 0 := by
  intro S T i₀
  let splitEquiv : ((Fin m' → Bool) × (κ → Bool)) ≃ ((Fin m' ⊕ κ) → Bool) :=
    { toFun := fun p ↦ Sum.elim p.1 p.2
      invFun := fun w ↦ (fun i ↦ w (Sum.inl i), fun j ↦ w (Sum.inr j))
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun w ↦ by ext (i | j) <;> rfl }
  have hchi : ∀ (y : Fin m' → Bool) (z : κ → Bool),
      chi ℝ W (splitEquiv (y, z)) = chi ℝ S y * chi ℝ T z := by
    intro y z
    rw [chi_eq_prod_signVal, chi_eq_prod_signVal, chi_eq_prod_signVal]
    have hW : W = S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ T.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (i | j) <;> simp [S, T]
    conv_lhs => rw [hW]
    rw [prod_union (by simp [disjoint_left]), prod_map, prod_map]; rfl
  have hcard : (2 : ℝ) ^ Fintype.card (Fin m' ⊕ κ) =
      (2 : ℝ) ^ m' * (2 : ℝ) ^ Fintype.card κ := by
    rw [Fintype.card_sum, Fintype.card_fin, pow_add]
  -- For fixed z, firstBitTwistAnd m' g (Sum.elim y z) = decide (y = target z)
  let target : (κ → Bool) → (Fin m' → Bool) :=
    fun z i ↦ if i = i₀ then !(g z) else true
  have htwist : ∀ (y : Fin m' → Bool) (z : κ → Bool),
      firstBitTwistAnd m' g (splitEquiv (y, z)) = decide (y = target z) := by
    intro y z
    change decide _ = decide _
    rw [decide_eq_decide]
    simp only [splitEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, funext_iff, target]
    refine forall_congr' fun i ↦ ?_
    have hi : i.1 = 0 ↔ i = i₀ := by
      constructor
      · intro h; ext; exact h
      · rintro rfl; rfl
    simp only [hi]
    by_cases h : i = i₀
    · subst h
      cases y i₀ <;> cases g z <;> simp
    · simp [h]
  have hinner : ∀ z : κ → Bool,
      (∑ y : Fin m' → Bool,
        signVal (firstBitTwistAnd m' g (splitEquiv (y, z))) * chi ℝ S y) =
      (2 : ℝ) ^ m' *
        if S = ∅ then 1 - 2 / (2 : ℝ) ^ m'
        else if i₀ ∈ S then 2 * (-1 : ℝ) ^ (#S + 1) * signVal (g z) / (2 : ℝ) ^ m'
        else 2 * (-1 : ℝ) ^ (#S + 1) / (2 : ℝ) ^ m' := by
    intro z
    simp_rw [htwist]
    have hsum : (∑ y : Fin m' → Bool, signVal (decide (y = target z)) * chi ℝ S y) =
        (2 : ℝ) ^ m' *
          ((if S = ∅ then (1 : ℝ) else 0) - 2 * chi ℝ S (target z) / (2 : ℝ) ^ m') := by
      have hne : (2 : ℝ) ^ m' ≠ 0 := by positivity
      have hmul : (∑ y : Fin m' → Bool, signVal (decide (y = target z)) * chi ℝ S y) =
          (2 : ℝ) ^ m' * fourierCoeff (fun y ↦ signVal (decide (y = target z))) S := by
        rw [fourierCoeff_eq_sum, Fintype.card_fin]; field_simp
      rw [hmul, fourierCoeff_signVal_decide_eq, Fintype.card_fin, ← mul_div_assoc]
    rw [hsum]
    congr 1
    by_cases hS0 : S = ∅
    · rw [hS0]; simp
    · rw [ite_eq_right hS0, ite_eq_right hS0, zero_sub]
      by_cases hi₀ : i₀ ∈ S
      · rw [ite_eq_left hi₀, chi_eq_prod_signVal, ← prod_erase_mul S _ hi₀]
        have her : (∏ i ∈ S.erase i₀, signVal (target z i)) = (-1 : ℝ) ^ (#S - 1) := by
          calc (∏ i ∈ S.erase i₀, signVal (target z i))
              = ∏ _ ∈ S.erase i₀, (-1 : ℝ) :=
                  prod_congr rfl fun i hi ↦ by simp [target, ne_of_mem_erase hi, signVal]
            _ = (-1 : ℝ) ^ #(S.erase i₀) := by simp
            _ = (-1 : ℝ) ^ (#S - 1) := by rw [card_erase_of_mem hi₀]
        have hnot : signVal (target z i₀) = -signVal (g z) := by
          simp only [target, ↓reduceIte]
          cases g z <;> simp [signVal]
        have hcardS : #S = (#S - 1) + 1 := (Nat.sub_add_cancel (card_pos.2 ⟨i₀, hi₀⟩)).symm
        have hpow : (-1 : ℝ) ^ (#S + 1) = (-1 : ℝ) ^ (#S - 1) := by
          conv_lhs => rw [hcardS, pow_succ, pow_succ]
          ring
        rw [her, hnot, hpow]
        ring
      · rw [ite_eq_right hi₀, chi_eq_prod_signVal]
        have hall : (∏ i ∈ S, signVal (target z i)) = (-1 : ℝ) ^ #S := by
          calc (∏ i ∈ S, signVal (target z i))
              = ∏ _ ∈ S, (-1 : ℝ) :=
                  prod_congr rfl fun i hi ↦ by
                    have hne : i ≠ i₀ := fun he ↦ hi₀ (he ▸ hi)
                    simp [target, hne, signVal]
            _ = (-1 : ℝ) ^ #S := by simp
        rw [hall, pow_succ]
        ring
  change fourierCoeff _ W = _
  rw [fourierCoeff_eq_sum, hcard, ← Equiv.sum_comp splitEquiv, Fintype.sum_prod_type, sum_comm]
  simp_rw [hchi]
  have hpull : ∀ z : κ → Bool,
      (∑ y : Fin m' → Bool,
        signVal (firstBitTwistAnd m' g (splitEquiv (y, z))) * (chi ℝ S y * chi ℝ T z)) =
      (∑ y : Fin m' → Bool,
        signVal (firstBitTwistAnd m' g (splitEquiv (y, z))) * chi ℝ S y) * chi ℝ T z := by
    intro z; rw [sum_mul]; refine sum_congr rfl fun y _ ↦ by ring
  simp_rw [hpull, hinner]
  have h2m' : (2 : ℝ) ^ m' ≠ 0 := by positivity
  have h2κ : (2 : ℝ) ^ Fintype.card κ ≠ 0 := by positivity
  by_cases hi₀ : i₀ ∈ S
  · have hS0 : S ≠ ∅ := fun h ↦ by simp [h] at hi₀
    simp only [hS0, hi₀, ↓reduceIte]
    have hsum : (∑ z : κ → Bool,
        (2 : ℝ) ^ m' * (2 * (-1 : ℝ) ^ (#S + 1) * signVal (g z) / (2 : ℝ) ^ m') * chi ℝ T z) =
        2 * (-1 : ℝ) ^ (#S + 1) * (∑ z : κ → Bool, signVal (g z) * chi ℝ T z) := by
      rw [mul_sum]
      refine sum_congr rfl fun z _ ↦ by field_simp
    rw [hsum]
    change _ = 2 * (-1 : ℝ) ^ (#S + 1) * fourierCoeff _ T / (2 : ℝ) ^ m'
    rw [fourierCoeff_eq_sum]
    field_simp
  · simp only [hi₀, ↓reduceIte]
    by_cases hS0 : S = ∅
    · simp only [hS0, ↓reduceIte, ← mul_sum, sum_chi]
      by_cases hT0 : T = ∅
      · simp only [hT0, ↓reduceIte]; field_simp
      · simp [hT0]
    · simp only [hS0, ↓reduceIte, ← mul_sum, sum_chi]
      by_cases hT0 : T = ∅
      · simp only [hT0, ↓reduceIte]; field_simp
      · simp [hT0]

/-- Claim `claim:properties of AND of Bent` (`main.tex:1702`, with exact sparsity
`t' / 2 + ℓ * t' / 2` from Equation (12) and `main.tex:1932`): for `m' ≥ 2` (`t' = 2^{m'} > 3`),
`mℓ ≥ 1` (`ℓ = 2^{mℓ} ≥ 2`), and any bent function `B : (Fin mℓ → Bool) → Bool`, the function
`AB_{t', ℓ} = andOfBent m' mℓ B` satisfies:
* `r(AB_{t', ℓ}) = m' + mℓ`,
* `k(AB_{t', ℓ}) = t' / 2 + ℓ * t' / 2`,
* `k'(AB_{t', ℓ}) = k''(AB_{t', ℓ}) = t' * √ℓ / 2`,
* `δ(AB_{t', ℓ}) = 1 / t'`. -/
public theorem properties_of_andOfBent {m' mℓ : ℕ} (hm' : 2 ≤ m') (hmℓ : 1 ≤ mℓ)
    {B : (Fin mℓ → Bool) → Bool} (hB : IsBentFunction B) :
    let t' := 2 ^ m'
    let ℓ := 2 ^ mℓ
    let f := andOfBent m' mℓ B
    rank f = m' + mℓ ∧
    sparsity f = t' / 2 + ℓ * t' / 2 ∧
    maxSuppEntropy f = (t' : ℝ) * Real.sqrt (ℓ : ℝ) / 2 ∧
    maxRankEntropy f = (t' : ℝ) * Real.sqrt (ℓ : ℝ) / 2 ∧
    weight f = 1 / (t' : ℝ) := by
  intro t' ℓ f
  have hm'1 : 1 ≤ m' := by omega
  let i₀ : Fin m' := ⟨0, hm'1⟩
  have hfeq : f = firstBitTwistAnd m' B := rfl
  have ht'_ge4 : (4 : ℝ) ≤ (t' : ℝ) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ m' := pow_le_pow_right₀ (by norm_num) hm'
      _ = (t' : ℝ) := by dsimp [t']; push_cast; rfl
  have hℓ_ge2 : (2 : ℝ) ≤ (ℓ : ℝ) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ mℓ := pow_le_pow_right₀ (by norm_num) hmℓ
      _ = (ℓ : ℝ) := by dsimp [ℓ]; push_cast; rfl
  have ht'_pos : (0 : ℝ) < t' := by linarith
  have hℓ_pos : (0 : ℝ) < ℓ := by linarith
  have hsqrtℓ_gt1 : (1 : ℝ) < Real.sqrt (ℓ : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hB_abs : ∀ T : Finset (Fin mℓ), |boolFourierCoeff B T| = 1 / Real.sqrt (ℓ : ℝ) := fun T ↦ by
    have hb := abs_fourierCoeff_bent hB T
    have hc : (2 : ℝ) ^ mℓ = (ℓ : ℝ) := by dsimp [ℓ]; push_cast; rfl
    rwa [hc] at hb
  have hfc : ∀ W : Finset (Fin m' ⊕ Fin mℓ),
      let S : Finset (Fin m') := univ.filter fun i ↦ Sum.inl i ∈ W
      let T : Finset (Fin mℓ) := univ.filter fun j ↦ Sum.inr j ∈ W
      boolFourierCoeff f W =
        if i₀ ∈ S then 2 * (-1 : ℝ) ^ (#S + 1) * boolFourierCoeff B T / (t' : ℝ)
        else if T = ∅ then
          if S = ∅ then 1 - 2 / (t' : ℝ) else 2 * (-1 : ℝ) ^ (#S + 1) / (t' : ℝ)
        else 0 := fun W ↦ by
    have h0 := fourierCoeff_firstBitTwistAnd hm'1 B W
    dsimp only at h0
    have hc : (2 : ℝ) ^ m' = (t' : ℝ) := by dsimp [t']; push_cast; rfl
    rwa [hc] at h0
  have hsupp_iff : ∀ W : Finset (Fin m' ⊕ Fin mℓ),
      let S : Finset (Fin m') := univ.filter fun i ↦ Sum.inl i ∈ W
      let T : Finset (Fin mℓ) := univ.filter fun j ↦ Sum.inr j ∈ W
      W ∈ supp f ↔ i₀ ∈ S ∨ T = ∅ := by
    intro W S T
    rw [mem_boolSupport, hfc W]
    by_cases hi₀ : i₀ ∈ S
    · rw [ite_eq_left hi₀]
      refine iff_of_true ?_ (Or.inl hi₀)
      rw [← abs_pos, abs_div, abs_mul, abs_mul, abs_neg_one_pow, hB_abs]
      positivity
    · rw [ite_eq_right hi₀]
      simp only [hi₀, false_or]
      by_cases hT : T = ∅
      · rw [ite_eq_left hT]
        simp only [hT, iff_true]
        split_ifs
        · have : 2 / (t' : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ ht'_pos (by norm_num)]; linarith
          exact ne_of_gt (by linarith)
        · rw [← abs_pos, abs_div, abs_mul, abs_neg_one_pow]; positivity
      · rw [ite_eq_right hT]; simp [hT]
  -- 1. Rank: r(AB) = m' + mℓ via basis ({i}, ∅) and ({i₀}, {j})
  have hrank : rank f = m' + mℓ := by
    have htop : paritySpan (supp f : Set (Finset (Fin m' ⊕ Fin mℓ))) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hunit : ∀ u : Fin m' ⊕ Fin mℓ,
          parityVec {u} ∈ paritySpan (supp f : Set (Finset (Fin m' ⊕ Fin mℓ))) := by
        rintro (i | j)
        · exact Submodule.subset_span ⟨{Sum.inl i}, (hsupp_iff _).2 (Or.inr (by ext k; simp)), rfl⟩
        · have h1 : parityVec ({Sum.inl i₀, Sum.inr j} : Finset (Fin m' ⊕ Fin mℓ)) ∈
              paritySpan (supp f : Set (Finset (Fin m' ⊕ Fin mℓ))) :=
            Submodule.subset_span ⟨_, (hsupp_iff _).2 (Or.inl (by simp)), rfl⟩
          have h2 : parityVec ({Sum.inl i₀} : Finset (Fin m' ⊕ Fin mℓ)) ∈
              paritySpan (supp f : Set (Finset (Fin m' ⊕ Fin mℓ))) :=
            Submodule.subset_span ⟨_, (hsupp_iff _).2 (Or.inl (by simp)), rfl⟩
          have hadd : parityVec ({Sum.inl i₀, Sum.inr j} : Finset (Fin m' ⊕ Fin mℓ)) +
              parityVec ({Sum.inl i₀} : Finset (Fin m' ⊕ Fin mℓ)) = parityVec {Sum.inr j} := by
            ext (i' | j')
            · by_cases h : i' = i₀ <;> simp [parityVec_apply, h, CharTwo.add_self_eq_zero]
            · by_cases h : j' = j <;> simp [parityVec_apply, h]
          rw [← hadd]; exact Submodule.add_mem _ h1 h2
      rw [← sum_smul_parityVec_singleton v]
      exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ (v u) (hunit u)
    change Module.finrank (ZMod 2) (paritySpan (supp f : Set (Finset (Fin m' ⊕ Fin mℓ)))) = _
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
  -- 2. Sparsity: k(AB) = t' / 2 + ℓ * t' / 2
  have hsp : sparsity f = t' / 2 + ℓ * t' / 2 := by
    let splitSet : Finset (Fin m' ⊕ Fin mℓ) ≃ Finset (Fin m') × Finset (Fin mℓ) :=
      { toFun := fun W ↦ (univ.filter fun i ↦ Sum.inl i ∈ W, univ.filter fun j ↦ Sum.inr j ∈ W)
        invFun := fun p ↦ p.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ p.2.map ⟨Sum.inr,
          Sum.inr_injective⟩
        left_inv := fun W ↦ by ext (i | j) <;> simp
        right_inv := fun ⟨S, T⟩ ↦ by apply Prod.ext <;> (ext k; simp) }
    let A : Finset (Finset (Fin m')) := univ.filter fun S ↦ i₀ ∈ S
    let Ac : Finset (Finset (Fin m')) := univ.filter fun S ↦ i₀ ∉ S
    have hcard_Ac : #Ac = 2 ^ (m' - 1) := by
      have heq : Ac = (univ.erase i₀).powerset := by
        ext S
        simp only [Ac, mem_filter, mem_univ, true_and, mem_powerset, subset_erase, subset_univ]
      rw [heq, card_powerset, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
    have hcard_A : #A = 2 ^ (m' - 1) := by
      have htot : #A + #Ac = 2 ^ m' := by
        rw [Finset.card_filter_add_card_filter_not, card_univ, Fintype.card_finset,
          Fintype.card_fin]
      have h2m' : 2 ^ m' = 2 ^ (m' - 1) + 2 ^ (m' - 1) := by
        conv_lhs => rw [show m' = (m' - 1) + 1 by omega, pow_succ]
        omega
      omega
    let target : Finset (Finset (Fin m') × Finset (Fin mℓ)) :=
      Ac ×ˢ ({∅} : Finset (Finset (Fin mℓ))) ∪ A ×ˢ univ
    have hdisj : Disjoint (Ac ×ˢ ({∅} : Finset (Finset (Fin mℓ)))) (A ×ˢ univ) := by
      simp only [disjoint_left, mem_product, Ac, A, mem_filter, mem_univ, true_and]
      rintro ⟨S, _⟩ ⟨hni, _⟩ ⟨hi, _⟩
      exact hni hi
    have hmap : (supp f).map splitSet.toEmbedding = target := by
      ext ⟨S, T⟩
      simp only [mem_map, Function.Embedding.coeFn_mk, target, mem_union, mem_product, Ac, A,
        mem_filter, mem_univ, true_and, mem_singleton, and_true]
      constructor
      · rintro ⟨W, hW, heq⟩
        have hiff := (hsupp_iff W).1 hW
        have hS : (univ.filter fun i ↦ Sum.inl i ∈ W) = S := congrArg Prod.fst heq
        have hT : (univ.filter fun j ↦ Sum.inr j ∈ W) = T := congrArg Prod.snd heq
        rw [hS, hT] at hiff
        by_cases hi : i₀ ∈ S
        · exact Or.inr hi
        · exact Or.inl ⟨hi, hiff.resolve_left hi⟩
      · intro h
        refine ⟨splitSet.symm (S, T), ?_, splitSet.apply_symm_apply _⟩
        have hST := splitSet.apply_symm_apply (S, T)
        have hs := hsupp_iff (splitSet.symm (S, T)); dsimp only at hs
        rw [hs]
        change i₀ ∈ (splitSet (splitSet.symm (S, T))).1 ∨
          (splitSet (splitSet.symm (S, T))).2 = ∅
        rw [hST]
        rcases h with ⟨_, rfl⟩ | hi
        · exact Or.inr rfl
        · exact Or.inl hi
    have hsp_eq : sparsity f = #target := by
      change #(supp f) = #target
      rw [← hmap, card_map]
    rw [hsp_eq, card_union_of_disjoint hdisj, card_product, card_product, card_singleton, mul_one,
      card_univ, Fintype.card_finset, Fintype.card_fin, hcard_Ac, hcard_A]
    have ht'_eq : t' = 2 * 2 ^ (m' - 1) := by
      change 2 ^ m' = 2 * 2 ^ (m' - 1)
      conv_lhs => rw [show m' = (m' - 1) + 1 by omega, pow_succ]
      ring
    have h1 : t' / 2 = 2 ^ (m' - 1) := by omega
    have h2 : ℓ * t' / 2 = 2 ^ (m' - 1) * ℓ := by
      rw [ht'_eq]
      have : ℓ * (2 * 2 ^ (m' - 1)) = 2 * (2 ^ (m' - 1) * ℓ) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    change 2 ^ (m' - 1) + 2 ^ (m' - 1) * ℓ = t' / 2 + ℓ * t' / 2
    omega
  -- 3. Max-supp-entropy: k'(AB) = t' * √ℓ / 2
  have hk' : maxSuppEntropy f = (t' : ℝ) * Real.sqrt (ℓ : ℝ) / 2 := by
    rw [maxSuppEntropy_eq_iff (by positivity)]
    have hval : 1 / ((t' : ℝ) * Real.sqrt (ℓ : ℝ) / 2) = 2 / ((t' : ℝ) * Real.sqrt (ℓ : ℝ)) :=
      one_div_div _ _
    rw [hval]
    have hle1 : 2 / ((t' : ℝ) * Real.sqrt (ℓ : ℝ)) ≤ 2 / (t' : ℝ) := by
      rw [div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by positivity)]
      exact le_mul_of_one_le_right (by positivity) hsqrtℓ_gt1.le
    have hle2 : 2 / (t' : ℝ) ≤ 1 - 2 / (t' : ℝ) := by
      have : 2 / (t' : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ ht'_pos (by norm_num)]; linarith
      linarith
    refine ⟨fun W hW ↦ ?_, {Sum.inl i₀}, (hsupp_iff _).2 (Or.inl (by simp)), ?_⟩
    · have hiff := (hsupp_iff W).1 hW
      rw [hfc W]
      by_cases hi : i₀ ∈ (univ.filter fun i ↦ Sum.inl i ∈ W)
      · rw [ite_eq_left hi, abs_div, abs_mul, abs_mul, abs_neg_one_pow, hB_abs]
        simp only [Nat.abs_ofNat, mul_one, abs_of_pos ht'_pos]
        rw [mul_one_div, div_div, mul_comm (Real.sqrt (ℓ : ℝ)) (t' : ℝ)]
      · rw [ite_eq_right hi, ite_eq_left (hiff.resolve_left hi)]
        split_ifs
        · rw [abs_of_pos (by linarith : 0 < 1 - 2 / (t' : ℝ))]
          exact hle1.trans hle2
        · rw [abs_div, abs_mul, abs_neg_one_pow]
          simp only [Nat.abs_ofNat, mul_one, abs_of_pos ht'_pos]
          exact hle1
    · rw [hfc {Sum.inl i₀}]
      have hi : i₀ ∈
          (univ.filter fun i ↦ Sum.inl i ∈ ({Sum.inl i₀} : Finset (Fin m' ⊕ Fin mℓ))) := by
        simp
      rw [ite_eq_left hi, abs_div, abs_mul, abs_mul, abs_neg_one_pow, hB_abs]
      simp only [Nat.abs_ofNat, mul_one, abs_of_pos ht'_pos]
      rw [mul_one_div, div_div, mul_comm (Real.sqrt (ℓ : ℝ)) (t' : ℝ)]
  -- 4. Max-rank-entropy: k''(AB) = t' * √ℓ / 2
  have hk'' : maxRankEntropy f = (t' : ℝ) * Real.sqrt (ℓ : ℝ) / 2 := by
    refine maxRankEntropy_eq_of_bounds (by positivity)
      (by rw [← hk', largeSpectrum_maxSuppEntropy]; rfl) fun θ hθ hlt ↦ ?_
    let j₀ : Fin mℓ := ⟨0, hmℓ⟩
    have hno_z : ∀ W ∈ largeSpectrum f θ, Sum.inr j₀ ∉ W := by
      intro W hW hmem
      have hm := mem_largeSpectrum.1 hW
      have hWs := largeSpectrum_subset_boolSupport hθ hW
      have hiff := (hsupp_iff W).1 hWs
      have hTne : (univ.filter fun j ↦ Sum.inr j ∈ W) ≠ ∅ :=
        nonempty_iff_ne_empty.1 ⟨j₀, by simp [hmem]⟩
      have hi : i₀ ∈ (univ.filter fun i ↦ Sum.inl i ∈ W) := hiff.resolve_right hTne
      rw [hfc W, ite_eq_left hi, abs_div, abs_mul, abs_mul, abs_neg_one_pow, hB_abs] at hm
      simp only [Nat.abs_ofNat, mul_one, abs_of_pos ht'_pos] at hm
      rw [mul_one_div, div_div, mul_comm (Real.sqrt (ℓ : ℝ)) (t' : ℝ)] at hm
      have hstrict : 2 / ((t' : ℝ) * Real.sqrt (ℓ : ℝ)) < 1 / θ := by
        rw [← one_div_div ((t' : ℝ) * Real.sqrt (ℓ : ℝ)) 2]
        exact one_div_lt_one_div_of_lt hθ hlt
      linarith
    let hyp : Submodule (ZMod 2) ((Fin m' ⊕ Fin mℓ) → ZMod 2) :=
      LinearMap.ker (LinearMap.proj (R := ZMod 2) (Sum.inr j₀))
    have hle_hyp : paritySpan (largeSpectrum f θ : Set _) ≤ hyp := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨W, hW, rfl⟩
      change parityVec W (Sum.inr j₀) = 0
      exact parityVec_of_notMem (hno_z W hW)
    have hnot_top : hyp < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      have : parityVec ({Sum.inr j₀} : Finset (Fin m' ⊕ Fin mℓ)) ∈ hyp := htop ▸ Submodule.mem_top
      change parityVec ({Sum.inr j₀} : Finset (Fin m' ⊕ Fin mℓ)) (Sum.inr j₀) = 0 at this
      rw [parityVec_of_mem (mem_singleton_self _)] at this
      exact one_ne_zero this
    have hdim_lt : parityDim (largeSpectrum f θ) < m' + mℓ := by
      calc parityDim (largeSpectrum f θ)
          ≤ Module.finrank (ZMod 2) hyp := Submodule.finrank_mono hle_hyp
        _ < Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) ((Fin m' ⊕ Fin mℓ) → ZMod 2)) :=
            Submodule.finrank_lt_finrank_of_lt hnot_top
        _ = m' + mℓ := by
            rw [finrank_top, Module.finrank_pi, Fintype.card_sum, Fintype.card_fin,
              Fintype.card_fin]
    rwa [hrank]
  -- 5. Weight: δ(AB) = 1 / t'
  have hwt : weight f = 1 / (t' : ℝ) := by
    have h0 := fourierCoeff_empty_eq_one_sub_two_weight f
    change boolFourierCoeff f ∅ = 1 - 2 * weight f at h0
    have hf0 := hfc ∅
    dsimp only at hf0
    rw [ite_eq_right (by simp), ite_eq_left (by ext j; simp), ite_eq_left (by ext i; simp)] at hf0
    have h2w : 2 * weight f = 2 / (t' : ℝ) := by linarith
    calc weight f = (2 * weight f) / 2 := by ring
      _ = (2 / (t' : ℝ)) / 2 := by rw [h2w]
      _ = 1 / (t' : ℝ) := by ring
  exact ⟨hrank, hsp, hk', hk'', hwt⟩

/-- Concrete counterexample witness for the minor `+ 1` display typo in Claim
`claim:properties of AND of Bent` (`main.tex:1707`, which writes `1 + t'/2 + ℓ t'/2`, vs. its proof
at `main.tex:1932`, which computes `t'/2 + ℓ t'/2`): at `t' = 4` (`m' = 2`), `ℓ = 4` (`mℓ = 2`),
and `B = innerProductBent 1`, we have `k(AB_{4, 4}) = 10 ≠ 11`. -/
public theorem andOfBent_sparsity_ne_literal :
    IsBentFunction (innerProductBent 1) ∧
    sparsity (andOfBent 2 2 (innerProductBent 1)) = 10 ∧
    sparsity (andOfBent 2 2 (innerProductBent 1)) ≠ 1 + 4 / 2 + 4 * 4 / 2 := by
  have hB : IsBentFunction (innerProductBent 1) := isBent_innerProductBent 1
  have hsp := (properties_of_andOfBent (by norm_num : 2 ≤ 2) (by norm_num : 1 ≤ 2) hB).2.1
  refine ⟨hB, by norm_num at hsp; exact hsp, by omega⟩

/-- Claim `claim:properties of AAB` (`main.tex:1716`, with exact sparsity
`1 + t^2 * ((ℓ + 1) * t' / 2 - 1)` following from Lemma `composition_lemma` and
`properties_of_andOfBent`): for `m ≥ 1` (`t = 2^m ≥ 2`), `m' ≥ 2` (`t' = 2^{m'} > 3`), `mℓ ≥ 1`
(`ℓ = 2^{mℓ} ≥ 2`), and any bent function `B : (Fin mℓ → Bool) → Bool`, the function
`AAB_{t, t', ℓ} = adAndOfBent m m' mℓ B` satisfies:
* `r(AAB_{t, t', ℓ}) = t * (m' + mℓ) + m`,
* `k(AAB_{t, t', ℓ}) = 1 + t^2 * ((ℓ + 1) * t' / 2 - 1)`,
* `k'(AAB_{t, t', ℓ}) = k''(AAB_{t, t', ℓ}) = t * t' * √ℓ / 2`,
* `δ(AAB_{t, t', ℓ}) = 1 / t'`. -/
public theorem properties_of_adAndOfBent {m m' mℓ : ℕ} (hm : 1 ≤ m) (hm' : 2 ≤ m')
    (hmℓ : 1 ≤ mℓ) {B : (Fin mℓ → Bool) → Bool} (hB : IsBentFunction B) :
    let t := 2 ^ m
    let t' := 2 ^ m'
    let ℓ := 2 ^ mℓ
    let f := adAndOfBent m m' mℓ B
    rank f = t * (m' + mℓ) + m ∧
    sparsity f = 1 + t ^ 2 * ((ℓ + 1) * t' / 2 - 1) ∧
    maxSuppEntropy f = (t : ℝ) * (t' : ℝ) * Real.sqrt (ℓ : ℝ) / 2 ∧
    maxRankEntropy f = (t : ℝ) * (t' : ℝ) * Real.sqrt (ℓ : ℝ) / 2 ∧
    weight f = 1 / (t' : ℝ) := by
  intro t t' ℓ f
  obtain ⟨hr, hk, hk', hk'', hδ⟩ := properties_of_andOfBent hm' hmℓ hB
  let g := andOfBent m' mℓ B
  have ht'_ge4 : (4 : ℝ) ≤ (t' : ℝ) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ m' := pow_le_pow_right₀ (by norm_num) hm'
      _ = (t' : ℝ) := by dsimp [t']; push_cast; rfl
  have hsqrtℓ_ge1 : (1 : ℝ) ≤ Real.sqrt (ℓ : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ ℓ from Nat.one_le_two_pow))
  have hg0 : |boolFourierCoeff g ∅| = 1 - 2 / (t' : ℝ) := by
    have h0 := fourierCoeff_empty_eq_one_sub_two_weight g
    change boolFourierCoeff g ∅ = 1 - 2 * weight g at h0
    rw [hδ] at h0
    have : 2 / (t' : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [h0, show 1 - 2 * (1 / (t' : ℝ)) = 1 - 2 / (t' : ℝ) by ring, abs_of_pos (by linarith)]
  let S₀ : Finset (Fin m' ⊕ Fin mℓ) := {Sum.inl ⟨0, by omega⟩}
  have hS₀_abs : |boolFourierCoeff g S₀| = 2 / ((t' : ℝ) * Real.sqrt (ℓ : ℝ)) := by
    have hfc := fourierCoeff_firstBitTwistAnd (by omega : 1 ≤ m') B S₀
    dsimp only at hfc
    change boolFourierCoeff g S₀ = _ at hfc
    have hi : (⟨0, by omega⟩ : Fin m') ∈ (univ.filter fun i ↦ Sum.inl i ∈ S₀) := by simp [S₀]
    rw [hfc, ite_eq_left hi, abs_div, abs_mul, abs_mul, abs_neg_one_pow, abs_fourierCoeff_bent hB]
    simp only [Nat.abs_ofNat, mul_one, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m')]
    have hc1 : (2 : ℝ) ^ m' = (t' : ℝ) := by dsimp [t']; push_cast; rfl
    have hc2 : (2 : ℝ) ^ mℓ = (ℓ : ℝ) := by dsimp [ℓ]; push_cast; rfl
    rw [hc1, hc2, mul_one_div, div_div, mul_comm (Real.sqrt (ℓ : ℝ)) (t' : ℝ)]
  have hnonconst : ∃ x y, g x ≠ g y := by
    have hpos : 0 < weight g := by rw [hδ]; positivity
    obtain ⟨x, hx⟩ : ∃ x, g x = true := by
      by_contra h
      have hall : g = fun _ ↦ false := funext fun x ↦ Bool.eq_false_iff.2 fun ht ↦ h ⟨x, ht⟩
      have h0 := fourierCoeff_empty_eq_one_sub_two_weight g
      have hc : boolFourierCoeff g ∅ = 1 := by
        rw [hall]; change fourierCoeff _ ∅ = 1; rw [fourierCoeff_eq_sum]; simp [signVal]
      linarith
    obtain ⟨y, hy⟩ : ∃ y, g y = false := by
      by_contra h
      have hall : g = fun _ ↦ true := funext fun y ↦ by
        cases hy : g y
        · exact absurd hy fun hf' ↦ h ⟨y, hf'⟩
        · rfl
      have h0 := fourierCoeff_empty_eq_one_sub_two_weight g
      have hc : boolFourierCoeff g ∅ = -1 := by
        rw [hall]; change fourierCoeff _ ∅ = -1; rw [fourierCoeff_eq_sum]; simp [signVal]
      have hlt1 : weight g < 1 := by rw [hδ]; exact (div_lt_one (by positivity)).2 (by linarith)
      linarith
    exact ⟨x, y, by rw [hx, hy]; exact Bool.false_ne_true.symm⟩
  have hS₀_cond : ∃ S : Finset (Fin m' ⊕ Fin mℓ), S ≠ ∅ ∧ boolFourierCoeff g S ≠ 0 ∧
      |boolFourierCoeff g S| ≤ |boolFourierCoeff g ∅| := by
    refine ⟨S₀, singleton_ne_empty _, ?_, ?_⟩
    · rw [← abs_pos, hS₀_abs]; positivity
    · rw [hS₀_abs, hg0]
      have h1 : 2 / ((t' : ℝ) * Real.sqrt (ℓ : ℝ)) ≤ 2 / (t' : ℝ) := by
        rw [div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by positivity)]
        exact le_mul_of_one_le_right (by positivity) hsqrtℓ_ge1
      have h2 : 2 / (t' : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
  obtain ⟨cr, ck, ck', ck'', cδ⟩ := composition_lemma hm hnonconst hS₀_cond
  change rank f = _ at cr
  change sparsity f = _ at ck
  change maxSuppEntropy f = _ at ck'
  change maxRankEntropy f = _ at ck''
  change weight f = _ at cδ
  have hkeq : t' / 2 + ℓ * t' / 2 = (ℓ + 1) * t' / 2 := by
    have heven : 2 ∣ t' := by
      change 2 ∣ 2 ^ m'
      exact dvd_pow_self 2 (by omega)
    rcases heven with ⟨q, hq⟩
    rw [hq]
    have h1 : 2 * q / 2 = q := by omega
    have h2 : ℓ * (2 * q) / 2 = ℓ * q := by
      rw [show ℓ * (2 * q) = 2 * (ℓ * q) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
    have h3 : (ℓ + 1) * (2 * q) / 2 = (ℓ + 1) * q := by
      rw [show (ℓ + 1) * (2 * q) = 2 * ((ℓ + 1) * q) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [h1, h2, h3]; ring
  rw [hr] at cr
  rw [hk, hkeq] at ck
  rw [hk'] at ck'
  rw [hk''] at ck''
  rw [hδ] at cδ
  exact ⟨cr, ck, by rw [ck']; ring, by rw [ck'']; ring, cδ⟩

/-- Concrete counterexample witness for the propagated sparsity display in Claim
`claim:properties of AAB` (`main.tex:1721`, which writes `1 + t^2 (ℓ + 1) t' / 2` instead of
`1 + t^2 ((ℓ + 1) t' / 2 - 1)`): at `t = 2` (`m = 1`), `t' = 4` (`m' = 2`), `ℓ = 4` (`mℓ = 2`),
and `B = innerProductBent 1`, `k(AAB_{2, 4, 4}) = 37 ≠ 41`. -/
public theorem adAndOfBent_sparsity_ne_literal :
    sparsity (adAndOfBent 1 2 2 (innerProductBent 1)) = 37 ∧
    sparsity (adAndOfBent 1 2 2 (innerProductBent 1)) ≠ 1 + 2 ^ 2 * (4 + 1) * 4 / 2 := by
  have hB : IsBentFunction (innerProductBent 1) := isBent_innerProductBent 1
  have hsp := (properties_of_adAndOfBent (by norm_num : 1 ≤ 1) (by norm_num : 2 ≤ 2)
    (by norm_num : 1 ≤ 2) hB).2.1
  refine ⟨by norm_num at hsp; exact hsp, by omega⟩

end PropertiesOfAdAndAndBent

section PropertiesOfAdHugeAnd

/-- Claim `claim:properties of ADtt'a` (`main.tex:1736`): for `m ≥ 1` (`t = 2^m ≥ 2`),
`m' ≥ 1` (`t' = 2^{m'} ≥ 2`), and `ma ≥ m' + 1` (`a = 2^{ma} ≥ 2 t'`), the function
`AD_{t, t', a} = adHugeAnd m m' ma` satisfies:
* `r(AD_{t, t', a}) = (t - 1) * m' + ma + m`,
* `k(AD_{t, t', a}) = (t - 1) * (t' - 1) * t + t * a`,
* `k'(AD_{t, t', a}) = k''(AD_{t, t', a}) = t * a / 2`,
* `δ(AD_{t, t', a}) = 1 / t' + 1 / (a * t) - 1 / (t * t')`. -/
public theorem properties_of_adHugeAnd {m m' ma : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m')
    (hma : m' + 1 ≤ ma) :
    let t := 2 ^ m
    let t' := 2 ^ m'
    let a := 2 ^ ma
    let f := adHugeAnd m m' ma
    rank f = (t - 1) * m' + ma + m ∧
    sparsity f = (t - 1) * (t' - 1) * t + t * a ∧
    maxSuppEntropy f = (t : ℝ) * (a : ℝ) / 2 ∧
    maxRankEntropy f = (t : ℝ) * (a : ℝ) / 2 ∧
    weight f = 1 / (t' : ℝ) + 1 / ((a : ℝ) * (t : ℝ)) - 1 / ((t : ℝ) * (t' : ℝ)) := by
  intro t t' a f
  let b₀ : Fin m → Bool := allPlus m
  let ar : (Fin m → Bool) → ℕ := adHugeAndArity m m' ma
  have har_pos : ∀ b, 1 ≤ ar b := fun b ↦ by
    by_cases hb : b = b₀
    · subst hb; dsimp only [ar, b₀]; rw [adHugeAndArity_allPlus]; omega
    · dsimp only [ar]; rw [adHugeAndArity_of_ne m m' ma hb]; exact hm'
  have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
      _ = (t : ℝ) := by dsimp [t]; push_cast; rfl
  have ht'_ge2 : (2 : ℝ) ≤ (t' : ℝ) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ m' := pow_le_pow_right₀ (by norm_num) hm'
      _ = (t' : ℝ) := by dsimp [t']; push_cast; rfl
  have ha_ge_2t' : 2 * (t' : ℝ) ≤ (a : ℝ) := by
    calc 2 * (t' : ℝ) = (2 : ℝ) ^ (m' + 1) := by dsimp [t']; push_cast; rw [pow_succ]; ring
      _ ≤ (2 : ℝ) ^ ma := pow_le_pow_right₀ (by norm_num) hma
      _ = (a : ℝ) := by dsimp [a]; push_cast; rfl
  have ht_pos : (0 : ℝ) < t := by positivity
  have ht'_pos : (0 : ℝ) < t' := by positivity
  have ha_pos : (0 : ℝ) < a := by positivity
  have hchi_b₀ : ∀ T : Finset (Fin m), chi ℝ T b₀ = 1 := by
    intro T; rw [chi_eq_prod_signVal]; exact prod_eq_one fun _ _ ↦ by simp [b₀, signVal]
  -- Exact Fourier expansion of adHugeAnd (Equations eq:c0, eq:cU, eq:cbsbt, eq:c1s1t)
  have hfc : ∀ W : Finset (Fin m ⊕ Σ b : Fin m → Bool, Fin (ar b)),
      let Wx : Finset (Fin m) := univ.filter fun i ↦ Sum.inl i ∈ W
      let Wb : ∀ b, Finset (Fin (ar b)) := fun b ↦ univ.filter fun j ↦ Sum.inr ⟨b, j⟩ ∈ W
      boolFourierCoeff f W =
        if ∀ b, Wb b = ∅ then
          if Wx = ∅ then
            1 + 2 / ((t : ℝ) * (t' : ℝ)) - 2 / ((a : ℝ) * (t : ℝ)) - 2 / (t' : ℝ)
          else
            2 / ((t : ℝ) * (t' : ℝ)) - 2 / ((a : ℝ) * (t : ℝ))
        else
          ∑ b : Fin m → Bool,
            if Wb b ≠ ∅ ∧ ∀ b', b' ≠ b → Wb b' = ∅ then
              2 * (-1 : ℝ) ^ (#(Wb b) + 1) * chi ℝ Wx b /
                ((t : ℝ) * (2 : ℝ) ^ ar b)
            else 0 := by
    intro W Wx Wb
    have hbase := fourierCoeff_composedAddressing m (fun b ↦ boolAnd (ar b)) W
    dsimp only at hbase
    change boolFourierCoeff f W = _ at hbase
    rw [hbase]
    by_cases hall0 : ∀ b, Wb b = ∅
    · rw [ite_eq_left hall0]
      have hseq : (∑ b : Fin m → Bool,
          if ∀ b', b' ≠ b → Wb b' = ∅ then boolFourierCoeff (boolAnd (ar b)) (Wb b) * chi ℝ Wx b
          else 0) = ∑ b, boolFourierCoeff (boolAnd (ar b)) ∅ * chi ℝ Wx b :=
        sum_congr rfl fun b _ ↦ by rw [ite_eq_left (fun b' _ ↦ hall0 b'), hall0 b]
      rw [hseq, ← sum_erase_add univ _ (mem_univ b₀)]
      have hb₀_term : boolFourierCoeff (boolAnd (ar b₀)) ∅ * chi ℝ Wx b₀ = 1 - 2 / (a : ℝ) := by
        have har0 : ar b₀ = ma := adHugeAndArity_allPlus m m' ma
        rw [hchi_b₀, mul_one, fourierCoeff_boolAnd (har_pos b₀) ∅, ite_eq_left rfl, har0]
        dsimp [a]; push_cast; rfl
      have hrest : ∀ b ∈ univ.erase b₀,
          boolFourierCoeff (boolAnd (ar b)) ∅ * chi ℝ Wx b =
            (1 - 2 / (t' : ℝ)) * chi ℝ Wx b := by
        intro b hb
        have harb : ar b = m' := adHugeAndArity_of_ne m m' ma (ne_of_mem_erase hb)
        rw [fourierCoeff_boolAnd (har_pos b) ∅, ite_eq_left rfl, harb]
        dsimp [t']; push_cast; rfl
      rw [sum_congr rfl hrest, ← mul_sum, hb₀_term]
      have hsum_er : (∑ b ∈ univ.erase b₀, chi ℝ Wx b) =
          (if Wx = ∅ then (t : ℝ) else 0) - 1 := by
        have htot := sum_erase_add univ (fun b ↦ chi ℝ Wx b) (mem_univ b₀)
        rw [sum_chi, hchi_b₀, Fintype.card_fin] at htot
        have htcast : ((2 : ℝ) ^ m) = (t : ℝ) := by dsimp [t]; push_cast; rfl
        rw [htcast] at htot
        linarith
      rw [hsum_er]
      have htcast : ((2 : ℝ) ^ m) = (t : ℝ) := by dsimp [t]; push_cast; rfl
      rw [htcast]
      split_ifs
      · field_simp; ring
      · field_simp; ring
    · rw [ite_eq_right hall0, mul_sum]
      have htcast : ((2 : ℝ) ^ m) = (t : ℝ) := by dsimp [t]; push_cast; rfl
      rw [htcast]
      obtain ⟨b₁, hb₁⟩ := not_forall.1 hall0
      refine sum_congr rfl fun b _ ↦ ?_
      by_cases hbb₁ : b = b₁
      · subst hbb₁
        by_cases hrest : ∀ b', b' ≠ b → Wb b' = ∅
        · rw [ite_eq_left hrest, ite_eq_left ⟨hb₁, hrest⟩, fourierCoeff_boolAnd (har_pos b) (Wb b),
            ite_eq_right hb₁, one_div_mul_eq_div, div_mul_eq_mul_div, div_div,
            mul_comm ((2 : ℝ) ^ ar b) (t : ℝ)]
        · rw [ite_eq_right hrest, ite_eq_right (fun h ↦ hrest h.2)]; ring
      · have hnot : ¬ ∀ b', b' ≠ b → Wb b' = ∅ := fun h ↦ hb₁ (h b₁ (Ne.symm hbb₁))
        rw [ite_eq_right hnot, ite_eq_right (fun h ↦ hnot h.2)]; ring
  -- Magnitude inequalities (valid for ALL t ≥ 2, t' ≥ 2, a ≥ 2 t')
  have hmin_pos : 0 < 2 / ((a : ℝ) * (t : ℝ)) := by positivity
  have hcU_ge : 2 / ((a : ℝ) * (t : ℝ)) ≤
      2 / ((t : ℝ) * (t' : ℝ)) - 2 / ((a : ℝ) * (t : ℝ)) := by
    have h4 : 2 * (2 / ((a : ℝ) * (t : ℝ))) ≤ 2 / ((t : ℝ) * (t' : ℝ)) := by
      rw [show 2 * (2 / ((a : ℝ) * (t : ℝ))) = 4 / ((a : ℝ) * (t : ℝ)) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hc0_ge : 2 / ((t : ℝ) * (t' : ℝ)) - 2 / ((a : ℝ) * (t : ℝ)) ≤
      1 + 2 / ((t : ℝ) * (t' : ℝ)) - 2 / ((a : ℝ) * (t : ℝ)) - 2 / (t' : ℝ) := by
    have : 2 / (t' : ℝ) ≤ 1 := by
      rw [div_le_one ht'_pos]; exact ht'_ge2
    linarith
  have hcb_ge : 2 / ((a : ℝ) * (t : ℝ)) ≤ 2 / ((t : ℝ) * (t' : ℝ)) := by
    rw [div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by positivity)]
    nlinarith
  -- Characterization of supp f: at most one block has Wb b ≠ ∅!
  have hsupp_iff : ∀ W : Finset (Fin m ⊕ Σ b : Fin m → Bool, Fin (ar b)),
      let Wb : ∀ b, Finset (Fin (ar b)) := fun b ↦ univ.filter fun j ↦ Sum.inr ⟨b, j⟩ ∈ W
      W ∈ supp f ↔ (∀ b, Wb b = ∅) ∨ ∃ b, Wb b ≠ ∅ ∧ ∀ b', b' ≠ b → Wb b' = ∅ := by
    intro W Wb
    rw [mem_boolSupport, hfc W]
    dsimp only
    by_cases hall0 : ∀ b, Wb b = ∅
    · rw [ite_eq_left hall0]
      refine iff_of_true (by split_ifs <;> exact ne_of_gt (by linarith)) (Or.inl hall0)
    · rw [ite_eq_right hall0]
      simp only [hall0, false_or]
      constructor
      · intro hnz
        obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero hnz
        split_ifs at hb with hcond
        · exact ⟨b, hcond⟩
        · exact absurd rfl hb
      · rintro ⟨b, hcond⟩
        rw [sum_eq_single b]
        · rw [ite_eq_left hcond, ← abs_pos, abs_div, abs_mul, abs_mul, abs_neg_one_pow, abs_chi]
          positivity
        · intro b' _ hb'
          exact ite_eq_right fun h ↦ h.1 (hcond.2 b' hb')
        · simp
  -- 1. Rank: r(f) = (t - 1) * m' + ma + m (every singleton lies in supp f!)
  have hcard_idx : Fintype.card (Fin m ⊕ Σ b : Fin m → Bool, Fin (ar b)) =
      (t - 1) * m' + ma + m := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    rw [← sum_erase_add univ ar (mem_univ b₀)]
    have har0 : ar b₀ = ma := ite_eq_left rfl
    have hrest : (∑ b ∈ univ.erase b₀, ar b) = (t - 1) * m' := by
      have hc : ∀ b ∈ univ.erase b₀, ar b = m' := fun b hb ↦ ite_eq_right (ne_of_mem_erase hb)
      rw [sum_congr rfl hc, sum_const, card_erase_of_mem (mem_univ b₀), card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]
    rw [hrest, har0]; omega
  have hrank : rank f = (t - 1) * m' + ma + m := by
    have htop :
        paritySpan (supp f : Set (Finset (Fin m ⊕ Σ b : Fin m → Bool, Fin (ar b)))) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hunit : ∀ u : Fin m ⊕ Σ b, Fin (ar b),
          parityVec {u} ∈
            paritySpan (supp f : Set (Finset (Fin m ⊕ Σ b : Fin m → Bool, Fin (ar b)))) := by
        rintro (i | ⟨b, j⟩)
        · refine Submodule.subset_span ⟨{Sum.inl i}, (hsupp_iff _).2 (Or.inl fun b ↦ ?_), rfl⟩
          ext k; simp
        · refine Submodule.subset_span
            ⟨{Sum.inr ⟨b, j⟩}, (hsupp_iff _).2 (Or.inr ⟨b, ?_, ?_⟩), rfl⟩
          · exact nonempty_iff_ne_empty.1 ⟨j, by simp⟩
          · intro b' hb'; ext k; simp [hb']
      rw [← sum_smul_parityVec_singleton v]
      exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ (v u) (hunit u)
    change Module.finrank (ZMod 2)
      (paritySpan (supp f : Set (Finset (Fin m ⊕ Σ b : Fin m → Bool, Fin (ar b))))) = _
    rw [htop, finrank_top, Module.finrank_pi, hcard_idx]
  -- 2. Sparsity: k(f) = (t - 1) * (t' - 1) * t + t * a
  have hsp : sparsity f = (t - 1) * (t' - 1) * t + t * a := by
    let inlS : Fin m ↪ Fin m ⊕ Σ b, Fin (ar b) := ⟨Sum.inl, Sum.inl_injective⟩
    let inrS : ∀ b, Fin (ar b) ↪ Fin m ⊕ Σ b, Fin (ar b) := fun b ↦
      ⟨fun j ↦ Sum.inr ⟨b, j⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2⟩
    have hm_inl : ∀ b (S : Finset (Fin (ar b))) (T : Finset (Fin m)) i,
        Sum.inl i ∈ T.map inlS ∪ S.map (inrS b) ↔ i ∈ T := fun b S T i ↦ by
      rw [mem_union, mem_map, mem_map]
      refine ⟨?_, fun hi ↦ Or.inl ⟨i, hi, rfl⟩⟩
      rintro (⟨i', hi', h⟩ | ⟨_, _, h⟩)
      · exact Sum.inl.inj h ▸ hi'
      · cases h
    have hm_inr_same : ∀ b (S : Finset (Fin (ar b))) (T : Finset (Fin m)) j,
        Sum.inr (⟨b, j⟩ : Σ b, Fin (ar b)) ∈ T.map inlS ∪ S.map (inrS b) ↔ j ∈ S :=
      fun b S T j ↦ by
        rw [mem_union, mem_map, mem_map]
        refine ⟨?_, fun hj ↦ Or.inr ⟨j, hj, rfl⟩⟩
        rintro (⟨_, _, h⟩ | ⟨j', hj', h⟩)
        · cases h
        · exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2 ▸ hj'
    have hm_pure_inl : ∀ (T : Finset (Fin m)) i, Sum.inl i ∈ T.map inlS ↔ i ∈ T := fun T i ↦ by
      simpa using hm_inl b₀ ∅ T i
    have hm_pure_inr : ∀ (T : Finset (Fin m)) b (j : Fin (ar b)),
        Sum.inr (⟨b, j⟩ : Σ b, Fin (ar b)) ∉ T.map inlS := fun T b j hm' ↦ by
      rcases mem_map.1 hm' with ⟨_, _, h⟩; cases h
    have hm_inr_ne : ∀ b (S : Finset (Fin (ar b))) (T : Finset (Fin m)) b' (j : Fin (ar b')),
        b' ≠ b → Sum.inr (⟨b', j⟩ : Σ b, Fin (ar b)) ∉ T.map inlS ∪ S.map (inrS b) :=
      fun b S T b' j hne hm' ↦ by
        rw [mem_union, mem_map, mem_map] at hm'
        rcases hm' with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · cases h
        · exact hne (Sigma.mk.inj (Sum.inr.inj h)).1.symm
    let pureX : Finset (Fin m) ↪ Finset (Fin m ⊕ Σ b, Fin (ar b)) :=
      ⟨fun T ↦ T.map inlS, fun T₁ T₂ h ↦ Finset.map_injective inlS h⟩
    let blockTerm : (Σ b : Fin m → Bool, {S : Finset (Fin (ar b)) // S ≠ ∅}) × Finset (Fin m) ↪
        Finset (Fin m ⊕ Σ b, Fin (ar b)) :=
      { toFun := fun ⟨⟨b, S⟩, T⟩ ↦ T.map inlS ∪ S.1.map (inrS b)
        inj' := by
          rintro ⟨⟨b₁, ⟨S₁, hS₁⟩⟩, T₁⟩ ⟨⟨b₂, ⟨S₂, hS₂⟩⟩, T₂⟩ h
          have hT : T₁ = T₂ := by
            ext i; have := Finset.ext_iff.1 h (Sum.inl i); rwa [hm_inl, hm_inl] at this
          obtain ⟨j₁, hj₁⟩ := nonempty_iff_ne_empty.2 hS₁
          have hmem := (Finset.ext_iff.1 h (Sum.inr ⟨b₁, j₁⟩)).1
            ((hm_inr_same b₁ S₁ T₁ j₁).2 hj₁)
          have hb : b₁ = b₂ := by
            by_contra hne; exact hm_inr_ne b₂ S₂ T₂ b₁ j₁ hne hmem
          subst hb hT
          have hS : S₁ = S₂ := by
            ext j; have := Finset.ext_iff.1 h (Sum.inr ⟨b₁, j⟩)
            rwa [hm_inr_same, hm_inr_same] at this
          have hsub : (⟨S₁, hS₁⟩ : {S : Finset (Fin (ar b₁)) // S ≠ ∅}) = ⟨S₂, hS₂⟩ :=
            Subtype.ext hS
          rw [hsub] }
    have hdisj : Disjoint (univ.map pureX) (univ.map blockTerm) := by
      simp only [disjoint_left, mem_map, mem_univ, true_and]
      rintro _ ⟨T₁, rfl⟩ ⟨⟨⟨b, ⟨S, hS⟩⟩, T₂⟩, heq⟩
      obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 hS
      have hmem := (Finset.ext_iff.1 heq (Sum.inr ⟨b, j⟩)).1 ((hm_inr_same b S T₂ j).2 hj)
      exact hm_pure_inr T₁ b j hmem
    have hsupp_decomp : supp f = univ.map pureX ∪ univ.map blockTerm := by
      ext W
      have hsiff := hsupp_iff W; dsimp only at hsiff
      rw [hsiff, mem_union, mem_map, mem_map]
      constructor
      · intro h
        let T := univ.filter fun i ↦ Sum.inl i ∈ W
        rcases h with hall0 | ⟨b, hbne, hrest⟩
        · left
          refine ⟨T, mem_univ _, ?_⟩
          ext (i | ⟨b', j⟩)
          · change Sum.inl i ∈ T.map inlS ↔ _; rw [hm_pure_inl]; simp [T]
          · have hnw : Sum.inr (⟨b', j⟩ : Σ b, Fin (ar b)) ∉ W := by
              have := Finset.ext_iff.1 (hall0 b') j; simpa using this
            exact iff_of_false (hm_pure_inr T b' j) hnw
        · right
          let S := univ.filter fun j ↦ Sum.inr ⟨b, j⟩ ∈ W
          refine ⟨(⟨b, ⟨S, hbne⟩⟩, T), mem_univ _, ?_⟩
          ext (i | ⟨b', j⟩)
          · change Sum.inl i ∈ T.map inlS ∪ S.map (inrS b) ↔ _
            rw [hm_inl]; simp [T]
          · by_cases hbb' : b' = b
            · subst hbb'
              change Sum.inr ⟨b', j⟩ ∈ T.map inlS ∪ S.map (inrS b') ↔ _
              rw [hm_inr_same]; simp [S]
            · have hem : Sum.inr (⟨b', j⟩ : Σ b, Fin (ar b)) ∉ W := by
                have := Finset.ext_iff.1 (hrest b' hbb') j; simpa using this
              exact iff_of_false (hm_inr_ne b S T b' j hbb') hem
      · rintro (⟨T, _, rfl⟩ | ⟨⟨⟨b, ⟨S, hS⟩⟩, T⟩, _, rfl⟩)
        · left; intro b; ext j
          simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          exact hm_pure_inr T b j
        · right
          refine ⟨b, ?_, fun b' hb' ↦ ?_⟩
          · obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 hS
            exact nonempty_iff_ne_empty.1 ⟨j, mem_filter.2 ⟨mem_univ j,
              (hm_inr_same b S T j).2 hj⟩⟩
          · ext j
            simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
            exact hm_inr_ne b S T b' j hb'
    change #(supp f) = _
    rw [hsupp_decomp, card_union_of_disjoint hdisj, card_map, card_map, card_univ, card_univ,
      Fintype.card_finset, Fintype.card_fin, Fintype.card_prod, Fintype.card_finset,
      Fintype.card_fin, Fintype.card_sigma]
    have hne_card : ∀ b, Fintype.card {S : Finset (Fin (ar b)) // S ≠ ∅} = 2 ^ ar b - 1 := by
      intro b
      rw [Fintype.card_subtype_compl, Fintype.card_finset, Fintype.card_fin, Fintype.card_unique]
    simp_rw [hne_card]
    rw [← sum_erase_add univ (fun b ↦ 2 ^ ar b - 1) (mem_univ b₀)]
    have har0 : 2 ^ ar b₀ - 1 = a - 1 := by
      rw [show ar b₀ = ma from adHugeAndArity_allPlus m m' ma]
    have hrest : (∑ b ∈ univ.erase b₀, (2 ^ ar b - 1)) = (t - 1) * (t' - 1) := by
      have hc : ∀ b ∈ univ.erase b₀, 2 ^ ar b - 1 = t' - 1 := fun b hb ↦ by
        rw [show ar b = m' from adHugeAndArity_of_ne m m' ma (ne_of_mem_erase hb)]
      rw [sum_congr rfl hc, sum_const, card_erase_of_mem (mem_univ b₀), card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]
    rw [har0, hrest]
    have ha1 : 1 ≤ a := Nat.one_le_two_pow
    change t + ((t - 1) * (t' - 1) + (a - 1)) * t = (t - 1) * (t' - 1) * t + t * a
    calc t + ((t - 1) * (t' - 1) + (a - 1)) * t
        = (t - 1) * (t' - 1) * t + (a - 1 + 1) * t := by ring
      _ = (t - 1) * (t' - 1) * t + t * a := by rw [Nat.sub_add_cancel ha1, mul_comm a t]
  -- 3. Max-supp-entropy: k'(f) = t * a / 2
  let j₀ : Fin (ar b₀) := ⟨0, har_pos b₀⟩
  have har0_eq : (2 : ℝ) ^ ar b₀ = (a : ℝ) := by
    rw [show ar b₀ = ma from adHugeAndArity_allPlus m m' ma]; dsimp [a]; push_cast; rfl
  have habs_b₀ : ∀ W : Finset (Fin m ⊕ Σ b, Fin (ar b)),
      W ∈ supp f → Sum.inr ⟨b₀, j₀⟩ ∈ W → |boolFourierCoeff f W| = 2 / ((a : ℝ) * (t : ℝ)) := by
    intro W hW hmem
    have hiff := (hsupp_iff W).1 hW
    have hb₀_ne : (univ.filter fun j ↦ Sum.inr ⟨b₀, j⟩ ∈ W) ≠ ∅ :=
      nonempty_iff_ne_empty.1 ⟨j₀, by simp [hmem]⟩
    have hnot_all : ¬ ∀ b, (univ.filter fun j ↦ Sum.inr ⟨b, j⟩ ∈ W) = ∅ := fun h ↦ hb₀_ne (h b₀)
    rcases hiff.resolve_left hnot_all with ⟨b, hb_ne, hrest⟩
    have hbb₀ : b = b₀ := by
      by_contra hne; exact hb₀_ne (hrest b₀ (Ne.symm hne))
    subst hbb₀
    rw [hfc W]
    dsimp only
    rw [ite_eq_right hnot_all, sum_eq_single b₀, ite_eq_left ⟨hb₀_ne, hrest⟩, har0_eq, abs_div,
      abs_mul,
      abs_mul, abs_neg_one_pow, abs_chi]
    · simp only [Nat.abs_ofNat, mul_one, abs_of_pos (mul_pos ht_pos ha_pos)]
      rw [mul_comm (t : ℝ) (a : ℝ)]
    · intro b' _ hb'
      exact ite_eq_right fun h ↦ h.1 (hrest b' hb')
    · simp
  have hk' : maxSuppEntropy f = (t : ℝ) * (a : ℝ) / 2 := by
    rw [maxSuppEntropy_eq_iff (by positivity), one_div_div, mul_comm (t : ℝ) (a : ℝ)]
    have hw₀_supp : ({Sum.inr ⟨b₀, j₀⟩} : Finset (Fin m ⊕ Σ b, Fin (ar b))) ∈ supp f := by
      refine (hsupp_iff _).2 (Or.inr ⟨b₀, nonempty_iff_ne_empty.1 ⟨j₀, by simp⟩, fun b' hb' ↦ ?_⟩)
      ext k; simp [hb']
    refine ⟨fun W hW ↦ ?_, {Sum.inr ⟨b₀, j₀⟩}, hw₀_supp,
      habs_b₀ _ hw₀_supp (mem_singleton_self _)⟩
    have hiff := (hsupp_iff W).1 hW
    rw [hfc W]
    dsimp only at hiff ⊢
    rcases hiff with hall0 | ⟨b, hcond⟩
    · rw [ite_eq_left hall0]
      split_ifs
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact hcU_ge
    · have hnot : ¬ ∀ b', (univ.filter fun j ↦ Sum.inr ⟨b', j⟩ ∈ W) = ∅ :=
        fun h ↦ hcond.1 (h b)
      rw [ite_eq_right hnot, sum_eq_single b, ite_eq_left hcond, abs_div, abs_mul, abs_mul,
        abs_neg_one_pow, abs_chi]
      · simp only [Nat.abs_ofNat, mul_one,
          abs_of_pos (by positivity : (0 : ℝ) < (t : ℝ) * (2 : ℝ) ^ ar b)]
        by_cases hbb₀ : b = b₀
        · subst hbb₀; rw [har0_eq, mul_comm]
        · have harb : (2 : ℝ) ^ ar b = (t' : ℝ) := by
            rw [show ar b = m' from adHugeAndArity_of_ne m m' ma hbb₀]; dsimp [t']; push_cast; rfl
          rw [harb]; exact hcb_ge
      · intro b' _ hb'; exact ite_eq_right fun h ↦ h.1 (hcond.2 b' hb')
      · simp
  -- 4. Max-rank-entropy: k''(f) = t * a / 2
  have hk'' : maxRankEntropy f = (t : ℝ) * (a : ℝ) / 2 := by
    refine maxRankEntropy_eq_of_bounds (by positivity)
      (by rw [← hk', largeSpectrum_maxSuppEntropy]; rfl) fun θ hθ hlt ↦ ?_
    have hno : ∀ W ∈ largeSpectrum f θ, Sum.inr ⟨b₀, j₀⟩ ∉ W := by
      intro W hW hmem
      have hm := mem_largeSpectrum.1 hW
      rw [habs_b₀ W (largeSpectrum_subset_boolSupport hθ hW) hmem] at hm
      have hstrict : 2 / ((a : ℝ) * (t : ℝ)) < 1 / θ := by
        rw [mul_comm (a : ℝ) (t : ℝ), ← one_div_div ((t : ℝ) * (a : ℝ)) 2]
        exact one_div_lt_one_div_of_lt hθ hlt
      linarith
    let hyp : Submodule (ZMod 2) ((Fin m ⊕ Σ b, Fin (ar b)) → ZMod 2) :=
      LinearMap.ker (LinearMap.proj (R := ZMod 2) (Sum.inr ⟨b₀, j₀⟩))
    have hle : paritySpan (largeSpectrum f θ : Set _) ≤ hyp := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨W, hW, rfl⟩
      change parityVec W (Sum.inr ⟨b₀, j₀⟩) = 0
      exact parityVec_of_notMem (hno W hW)
    have hlt_top : hyp < ⊤ := by
      rw [lt_top_iff_ne_top]; intro htop
      let u₀ : Fin m ⊕ Σ b, Fin (ar b) := Sum.inr ⟨b₀, j₀⟩
      have hmem0 : parityVec ({u₀} : Finset (Fin m ⊕ Σ b, Fin (ar b))) ∈ hyp :=
        htop ▸ Submodule.mem_top
      change parityVec ({u₀} : Finset _) u₀ = 0 at hmem0
      rw [parityVec_of_mem (mem_singleton_self _)] at hmem0
      exact one_ne_zero hmem0
    calc parityDim (largeSpectrum f θ)
        ≤ Module.finrank (ZMod 2) hyp := Submodule.finrank_mono hle
      _ < Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) ((Fin m ⊕ Σ b, Fin (ar b)) → ZMod 2)) :=
          Submodule.finrank_lt_finrank_of_lt hlt_top
      _ = (t - 1) * m' + ma + m := by rw [finrank_top, Module.finrank_pi, hcard_idx]
      _ = rank f := hrank.symm
  -- 5. Weight: δ(f) = 1 / t' + 1 / (a * t) - 1 / (t * t')
  have hwt : weight f = 1 / (t' : ℝ) + 1 / ((a : ℝ) * (t : ℝ)) - 1 / ((t : ℝ) * (t' : ℝ)) := by
    have h0 := fourierCoeff_empty_eq_one_sub_two_weight f
    change boolFourierCoeff f ∅ = 1 - 2 * weight f at h0
    have hf0 := hfc ∅
    dsimp only at hf0
    rw [ite_eq_left (fun b ↦ by ext j; simp), ite_eq_left (by ext i; simp)] at hf0
    have h2w : 2 * weight f =
        2 / (t' : ℝ) + 2 / ((a : ℝ) * (t : ℝ)) - 2 / ((t : ℝ) * (t' : ℝ)) := by linarith
    calc weight f = (2 * weight f) / 2 := by ring
      _ = (2 / (t' : ℝ) + 2 / ((a : ℝ) * (t : ℝ)) - 2 / ((t : ℝ) * (t' : ℝ))) / 2 := by rw [h2w]
      _ = 1 / (t' : ℝ) + 1 / ((a : ℝ) * (t : ℝ)) - 1 / ((t : ℝ) * (t' : ℝ)) := by ring
  exact ⟨hrank, hsp, hk', hk'', hwt⟩

end PropertiesOfAdHugeAnd

end Papers.arxiv_2012_02335
