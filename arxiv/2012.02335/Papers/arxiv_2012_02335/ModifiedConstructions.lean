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

public import Papers.arxiv_2012_02335.StandardConstructions

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modified AND, Modified Addressing, and Construction Summary (`arXiv:2012.02335`, Section 6.2)

This module establishes the full Walsh–Fourier expansion of Modified AND `mAND_{t', p}`
(`claim:mAND Fourier expansion`, together with the sign witness
`modifiedAnd_fourierCoeff_sign_counterexample`), the exact and asymptotic Fourier parameters of
Modified Addressing `mAD_{t, t', p}` (`claim:properties of mAD`), and the summary table theorem
`constructed_functions_summary` (`tab:properties of new functions`, Section 6.2) of
`arXiv:2012.02335`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2012_02335

open Cslib Cslib.BitString Finset PaperLib PaperLib.BooleanFunction
open scoped BigOperators

section PropertiesOfModifiedAd

/-- Claim `claim:mAND Fourier expansion` (`main.tex:2189`, with the exact `(-1)` sign factors
matching Fact `fact:Fourier AND` at `main.tex:911`): for `m' ≥ 1` (`t' = 2^{m'} ≥ 2`) and `p ≥ 1`,
every Fourier coefficient of `modifiedAnd m' p` is given by:
* `1 - 2 / t'` if `S = ∅` and `T = ∅`,
* `2 * (-1)^{|S| + 1} / t'` if `T = ∅`, `0 ∉ S`, and `S ≠ ∅`,
* `2 * (-1)^{|S| + 1} * (1 - 2 / 2^p) / t'` if `T = ∅` and `0 ∈ S`,
* `4 * (-1)^{|S| + |T|} / (2^p * t')` if `T ≠ ∅` and `0 ∈ S`,
* `0` otherwise (`T ≠ ∅` and `0 ∉ S`). -/
public theorem fourierCoeff_modifiedAnd {m' p : ℕ} (hm' : 1 ≤ m') (hp : 1 ≤ p)
    (W : Finset (Fin m' ⊕ Fin p)) :
    let S : Finset (Fin m') := univ.filter fun i ↦ Sum.inl i ∈ W
    let T : Finset (Fin p) := univ.filter fun j ↦ Sum.inr j ∈ W
    let i₀ : Fin m' := ⟨0, hm'⟩
    let t' : ℝ := (2 : ℝ) ^ m'
    boolFourierCoeff (modifiedAnd m' p) W =
      if S = ∅ ∧ T = ∅ then 1 - 2 / t'
      else if T = ∅ ∧ i₀ ∉ S then 2 * (-1 : ℝ) ^ (#S + 1) / t'
      else if T = ∅ ∧ i₀ ∈ S then 2 * (-1 : ℝ) ^ (#S + 1) * (1 - 2 / (2 : ℝ) ^ p) / t'
      else if T ≠ ∅ ∧ i₀ ∈ S then 4 * (-1 : ℝ) ^ (#S + #T) / ((2 : ℝ) ^ p * t')
      else 0 := by
  intro S T i₀ t'
  have hbase := fourierCoeff_firstBitTwistAnd hm' (boolAnd p) W
  dsimp only at hbase
  change boolFourierCoeff (modifiedAnd m' p) W = _ at hbase
  rw [hbase, fourierCoeff_boolAnd hp T]
  by_cases hi₀ : i₀ ∈ S
  · have hS0 : S ≠ ∅ := fun h ↦ by simp [h] at hi₀
    rw [ite_eq_left hi₀]
    by_cases hT0 : T = ∅
    · rw [ite_eq_left hT0, ite_eq_right (fun h ↦ hS0 h.1), ite_eq_right (fun h ↦ h.2 hi₀),
        ite_eq_left ⟨hT0, hi₀⟩]
    · rw [ite_eq_right hT0, ite_eq_right (fun h ↦ hT0 h.2), ite_eq_right (fun h ↦ hT0 h.1),
        ite_eq_right (fun h ↦ hT0 h.1), ite_eq_left ⟨hT0, hi₀⟩]
      have hpow : (-1 : ℝ) ^ (#S + 1) * (-1 : ℝ) ^ (#T + 1) = (-1 : ℝ) ^ (#S + #T) := by
        rw [pow_succ, pow_succ, mul_mul_mul_comm, ← pow_add]; ring
      change 2 * (-1 : ℝ) ^ (#S + 1) * (2 * (-1 : ℝ) ^ (#T + 1) / (2 : ℝ) ^ p) / t' = _
      rw [← mul_div_assoc, div_div, mul_comm ((2 : ℝ) ^ p) t']
      congr 1
      calc 2 * (-1 : ℝ) ^ (#S + 1) * (2 * (-1 : ℝ) ^ (#T + 1))
          = 4 * ((-1 : ℝ) ^ (#S + 1) * (-1 : ℝ) ^ (#T + 1)) := by ring
        _ = 4 * (-1 : ℝ) ^ (#S + #T) := by rw [hpow]
  · rw [ite_eq_right hi₀]
    by_cases hT0 : T = ∅
    · rw [ite_eq_left hT0]
      by_cases hS0 : S = ∅
      · rw [ite_eq_left hS0, ite_eq_left ⟨hS0, hT0⟩]
      · rw [ite_eq_right hS0, ite_eq_right (fun h ↦ hS0 h.1), ite_eq_left ⟨hT0, hi₀⟩]
    · rw [ite_eq_right hT0, ite_eq_right (fun h ↦ hT0 h.2), ite_eq_right (fun h ↦ hT0 h.1),
        ite_eq_right (fun h ↦ hT0 h.1), ite_eq_right (fun h ↦ hi₀ h.2)]

/-- Concrete counterexample witness for the sign shift in Claim `claim:mAND Fourier expansion`
(`main.tex:2196`): at `t' = 4` (`m' = 2`), `p = 2`, `S = {1}` (`0 ∉ S`, `|S| = 1`), and `T = ∅`,
the Fourier coefficient of `mAND_{4, 2}` equals `+1/2`, whereas `2 * (-1)^{|S|} / t' = -1/2`. -/
public theorem modifiedAnd_fourierCoeff_sign_counterexample :
    let W : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 1}
    boolFourierCoeff (modifiedAnd 2 2) W = 1 / 2 ∧
    boolFourierCoeff (modifiedAnd 2 2) W ≠ 2 * (-1 : ℝ) ^ (1 : ℕ) / 4 := by
  intro W
  have hfc := fourierCoeff_modifiedAnd (by norm_num : 1 ≤ 2) (by norm_num : 1 ≤ 2) W
  dsimp only at hfc
  have hS : (univ.filter fun i : Fin 2 ↦ Sum.inl i ∈ W) = {1} := by ext i; fin_cases i <;> simp [W]
  have hT : (univ.filter fun j : Fin 2 ↦ Sum.inr j ∈ W) = ∅ := by ext j; simp [W]
  rw [hS, hT] at hfc
  have hni : (⟨0, by norm_num⟩ : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hne : ({1} : Finset (Fin 2)) ≠ ∅ := singleton_ne_empty _
  rw [ite_eq_right (fun h ↦ hne h.1), ite_eq_left ⟨rfl, hni⟩, card_singleton] at hfc
  norm_num at hfc
  exact ⟨hfc, by rw [hfc]; norm_num⟩

/-- Exact Fourier coefficients of `modifiedAd m m' p u` for `m ≥ 1`, `m' ≥ 1`, `p ≥ 1`, and any
embedding `u : Fin p ↪ NonFirstTargetVar m m'` (Equations `eq:Fourier ADtt'p T1` and
`eq:Fourier ADtt'p Tb`, `main.tex:2231–2239`). -/
private theorem fourierCoeff_modifiedAd {m m' p : ℕ} (hm' : 1 ≤ m') (hp : 1 ≤ p)
    (u : Fin p ↪ NonFirstTargetVar m m') (W : Finset (Fin m ⊕ ((Fin m → Bool) × Fin m'))) :
    let b₀ := allPlus m
    let i₀ : Fin m' := ⟨0, hm'⟩
    let t : ℝ := (2 : ℝ) ^ m
    let t' : ℝ := (2 : ℝ) ^ m'
    let Wx : Finset (Fin m) := univ.filter fun i ↦ Sum.inl i ∈ W
    let W₁ : Finset (Fin m') := univ.filter fun j ↦ Sum.inr (b₀, j) ∈ W
    let Wother : Finset (NonFirstTargetVar m m') := univ.filter fun q ↦ Sum.inr q.1 ∈ W
    let Wu : Finset (Fin p) := univ.filter fun ℓ ↦ u ℓ ∈ Wother
    let Wb : (Fin m → Bool) → Finset (Fin m') := fun b ↦ univ.filter fun j ↦ Sum.inr (b, j) ∈ W
    boolFourierCoeff (modifiedAd m m' p u) W =
      if W₁ = ∅ ∧ Wother = ∅ then
        if Wx = ∅ then 1 - 2 / t' else 0
      else if W₁ = ∅ then
        ∑ b ∈ univ.erase b₀,
          if Wb b ≠ ∅ ∧ ∀ b' ∈ univ.erase b₀, b' ≠ b → Wb b' = ∅ then
            2 * (-1 : ℝ) ^ (#(Wb b) + 1) * chi ℝ Wx b / (t * t')
          else 0
      else if i₀ ∉ W₁ then
        if Wother = ∅ then 2 * (-1 : ℝ) ^ (#W₁ + 1) / (t * t') else 0
      else if Wother = ∅ then
        2 * (-1 : ℝ) ^ (#W₁ + 1) * (1 - 2 / (2 : ℝ) ^ p) / (t * t')
      else if Wother = Wu.map u then
        4 * (-1 : ℝ) ^ (#W₁ + #Wu) / ((2 : ℝ) ^ p * t * t')
      else 0 := by
  intro b₀ i₀ t t' Wx W₁ Wother Wu Wb
  let splitEquiv : ((Fin m → Bool) × (Fin m' → Bool) × (NonFirstTargetVar m m' → Bool)) ≃
      ((Fin m ⊕ ((Fin m → Bool) × Fin m')) → Bool) :=
    { toFun := fun ⟨x, y₁, yo⟩ ↦
        Sum.elim x fun q ↦ if h : q.1 = b₀ then y₁ q.2 else yo ⟨q, h⟩
      invFun := fun w ↦
        (fun i ↦ w (Sum.inl i), fun j ↦ w (Sum.inr (b₀, j)), fun q ↦ w (Sum.inr q.1))
      left_inv := fun ⟨x, y₁, yo⟩ ↦ by
        apply Prod.ext; · rfl
        apply Prod.ext
        · ext j; exact dite_eq_left rfl
        · ext ⟨q, hq⟩; exact dite_eq_right hq
      right_inv := fun w ↦ by
        ext (i | ⟨b, j⟩)
        · rfl
        · dsimp only [Sum.elim_inr]
          by_cases h : b = b₀
          · subst h; exact dite_eq_left rfl
          · exact dite_eq_right h }
  have hchi : ∀ x y₁ yo,
      chi ℝ W (splitEquiv (x, y₁, yo)) = chi ℝ Wx x * chi ℝ W₁ y₁ * chi ℝ Wother yo := by
    intro x y₁ yo
    simp_rw [chi_eq_prod_signVal]
    let eX : Fin m ↪ Fin m ⊕ ((Fin m → Bool) × Fin m') := ⟨Sum.inl, Sum.inl_injective⟩
    let e1 : Fin m' ↪ Fin m ⊕ ((Fin m → Bool) × Fin m') :=
      ⟨fun j ↦ Sum.inr (b₀, j), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
    let eO : NonFirstTargetVar m m' ↪ Fin m ⊕ ((Fin m → Bool) × Fin m') :=
      ⟨fun q ↦ Sum.inr q.1, fun _ _ h ↦ Subtype.ext (Sum.inr.inj h)⟩
    have hW : W = (Wx.map eX ∪ W₁.map e1) ∪ Wother.map eO := by
      ext (i | ⟨b, j⟩)
      · rw [mem_union, mem_union, mem_map, mem_map, mem_map]
        refine ⟨fun hi ↦ Or.inl (Or.inl ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩, rfl⟩), ?_⟩
        rintro ((⟨i', hi', h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩)
        · exact Sum.inl.inj h ▸ (mem_filter.1 hi').2
        · cases h
        · cases h
      · rw [mem_union, mem_union, mem_map, mem_map, mem_map]
        by_cases hb : b = b₀
        · subst hb
          refine ⟨fun hj ↦ Or.inl (Or.inr ⟨j, mem_filter.2 ⟨mem_univ j, hj⟩, rfl⟩), ?_⟩
          rintro ((⟨_, _, h⟩ | ⟨j', hj', h⟩) | ⟨⟨⟨_, _⟩, hb'⟩, _, h⟩)
          · cases h
          · exact (Prod.mk.inj (Sum.inr.inj h)).2 ▸ (mem_filter.1 hj').2
          · exact (hb' (Prod.mk.inj (Sum.inr.inj h)).1).elim
        · refine ⟨fun hj ↦ Or.inr ⟨⟨(b, j), hb⟩, mem_filter.2 ⟨mem_univ _, hj⟩, rfl⟩, ?_⟩
          rintro ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨q, hq, h⟩)
          · cases h
          · exact (hb (Prod.mk.inj (Sum.inr.inj h)).1.symm).elim
          · exact Sum.inr.inj h ▸ (mem_filter.1 hq).2
    conv_lhs => rw [hW]
    rw [prod_union, prod_union, prod_map, prod_map, prod_map]
    · congr 1
      · refine congrArg (_ * ·) (prod_congr rfl fun j _ ↦ ?_)
        exact congrArg signVal (dite_eq_left (rfl : b₀ = b₀))
      · refine prod_congr rfl fun ⟨q, hq⟩ _ ↦ ?_
        exact congrArg signVal (dite_eq_right hq)
    · simp only [disjoint_left, mem_map]
      rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
    · simp only [disjoint_left, mem_union, mem_map]
      rintro _ (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) ⟨⟨q, hq⟩, _, heq⟩
      · cases heq
      · exact hq (Prod.mk.inj (Sum.inr.inj heq)).1
  have hcard : (2 : ℝ) ^ Fintype.card (Fin m ⊕ ((Fin m → Bool) × Fin m')) =
      t * t' * (2 : ℝ) ^ Fintype.card (NonFirstTargetVar m m') := by
    have hci : Fintype.card (Fin m ⊕ ((Fin m → Bool) × Fin m')) =
        m + m' + Fintype.card (NonFirstTargetVar m m') := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, Fintype.card_fin, card_nonFirstTargetVar]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      calc m + 2 ^ m * m' = m + (1 + (2 ^ m - 1)) * m' := by rw [Nat.add_sub_of_le h1]
        _ = m + m' + (2 ^ m - 1) * m' := by ring
    rw [hci, pow_add, pow_add]
  have ht_nz : t ≠ 0 := by positivity
  have ht'_nz : t' ≠ 0 := by positivity
  let No : ℝ := (2 : ℝ) ^ Fintype.card (NonFirstTargetVar m m')
  have hNo_nz : No ≠ 0 := by positivity
  -- Inner average for x = b₀
  have hinner_b₀ :
      (∑ p_y : (Fin m' → Bool) × (NonFirstTargetVar m m' → Bool),
        signVal (modifiedAd m m' p u (splitEquiv (b₀, p_y.1, p_y.2))) *
          (chi ℝ W₁ p_y.1 * chi ℝ Wother p_y.2)) =
      t' * No *
        if Wother = Wu.map u then
          boolFourierCoeff (modifiedAnd m' p)
            (W₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Wu.map ⟨Sum.inr, Sum.inr_injective⟩)
        else 0 := by
    have hval : ∀ y₁ yo, modifiedAd m m' p u (splitEquiv (b₀, y₁, yo)) =
        modifiedAnd m' p (Sum.elim y₁ (yo ∘ u)) := by
      intro y₁ yo
      rw [modifiedAd_of_eq_allPlus m m' p u rfl]
      congr 1; ext (j | ℓ)
      · exact dite_eq_left (rfl : b₀ = b₀)
      · exact dite_eq_right (u ℓ).2
    simp_rw [hval]
    let complT := {q : NonFirstTargetVar m m' // q ∉ univ.map u}
    let splitYo : ((Fin p → Bool) × (complT → Bool)) ≃ (NonFirstTargetVar m m' → Bool) :=
      { toFun := fun ⟨yu, yc⟩ q ↦
          if h : q ∈ univ.map u then yu (Classical.choose (mem_map.1 h)) else yc ⟨q, h⟩
        invFun := fun yo ↦ (yo ∘ u, fun q ↦ yo q.1)
        left_inv := fun ⟨yu, yc⟩ ↦ by
          apply Prod.ext
          · ext ℓ
            have hmu : u ℓ ∈ univ.map u := mem_map_of_mem u (mem_univ ℓ)
            change (if h : u ℓ ∈ univ.map u then yu (Classical.choose (mem_map.1 h))
              else yc ⟨u ℓ, h⟩) = yu ℓ
            rw [dite_eq_left hmu]
            exact congrArg yu (u.injective (Classical.choose_spec (mem_map.1 hmu)).2)
          · ext ⟨q, hq⟩; exact dite_eq_right hq
        right_inv := fun yo ↦ by
          ext q; dsimp only
          by_cases h : q ∈ univ.map u
          · rw [dite_eq_left h]
            exact congrArg yo (Classical.choose_spec (mem_map.1 h)).2
          · rw [dite_eq_right h] }
    let Wc : Finset complT := univ.filter fun q ↦ q.1 ∈ Wother
    have hchi_yo : ∀ yu yc, chi ℝ Wother (splitYo (yu, yc)) = chi ℝ Wu yu * chi ℝ Wc yc := by
      intro yu yc
      simp_rw [chi_eq_prod_signVal]
      let eC : complT ↪ NonFirstTargetVar m m' := ⟨Subtype.val, Subtype.val_injective⟩
      have hWo : Wother = Wu.map u ∪ Wc.map eC := by
        ext q
        rw [mem_union, mem_map, mem_map]
        by_cases hq : q ∈ univ.map u
        · rcases mem_map.1 hq with ⟨ℓ, _, rfl⟩
          refine ⟨fun h ↦ Or.inl ⟨ℓ, mem_filter.2 ⟨mem_univ ℓ, h⟩, rfl⟩, ?_⟩
          rintro (⟨ℓ', hℓ', h⟩ | ⟨⟨q', hq'⟩, _, h⟩)
          · exact u.injective h ▸ (mem_filter.1 hℓ').2
          · change q' = u ℓ at h
            exact (hq' (h ▸ mem_map_of_mem u (mem_univ ℓ))).elim
        · refine ⟨fun h ↦ Or.inr ⟨⟨q, hq⟩, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩, ?_⟩
          rintro (⟨ℓ, _, h⟩ | ⟨q', hq', h⟩)
          · exact (hq (h ▸ mem_map_of_mem u (mem_univ ℓ))).elim
          · exact h ▸ (mem_filter.1 hq').2
      conv_lhs => rw [hWo]
      rw [prod_union, prod_map, prod_map]
      · congr 1
        · refine prod_congr rfl fun ℓ _ ↦ ?_
          have hmu : u ℓ ∈ univ.map u := mem_map_of_mem u (mem_univ ℓ)
          refine congrArg signVal ?_
          dsimp only [splitYo, Equiv.coe_fn_mk]
          rw [dite_eq_left hmu]
          exact congrArg yu (u.injective (Classical.choose_spec (mem_map.1 hmu)).2)
        · exact prod_congr rfl fun ⟨q, hq⟩ _ ↦ congrArg signVal (dite_eq_right hq)
      · simp only [disjoint_left, mem_map]
        rintro _ ⟨ℓ, _, rfl⟩ ⟨⟨q, hq⟩, _, heq⟩
        change q = u ℓ at heq
        exact hq (heq ▸ mem_map_of_mem u (mem_univ ℓ))
    have hNo_split : No = (2 : ℝ) ^ p * (2 : ℝ) ^ Fintype.card complT := by
      have hci : Fintype.card (NonFirstTargetVar m m') = p + Fintype.card complT := by
        have hle : p ≤ Fintype.card (NonFirstTargetVar m m') := by
          have := card_le_univ (univ.map u)
          rwa [card_map, card_univ, Fintype.card_fin] at this
        have hc : Fintype.card complT = Fintype.card (NonFirstTargetVar m m') - p := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe, card_map, card_univ, Fintype.card_fin]
        omega
      change (2 : ℝ) ^ Fintype.card (NonFirstTargetVar m m') = _
      rw [hci, pow_add]
    have hWc_iff : Wc = ∅ ↔ Wother = Wu.map u := by
      constructor
      · intro h0
        ext q
        simp only [mem_map, Wu, mem_filter, mem_univ, true_and]
        constructor
        · intro hq
          by_cases hm' : q ∈ univ.map u
          · rcases mem_map.1 hm' with ⟨ℓ, _, rfl⟩
            exact ⟨ℓ, hq, rfl⟩
          · have : (⟨q, hm'⟩ : complT) ∈ Wc := by simp [Wc, hq]
            rw [h0] at this; exact (notMem_empty _ this).elim
        · rintro ⟨ℓ, hℓ, rfl⟩; exact hℓ
      · intro heq
        ext ⟨q, hq⟩
        simp only [Wc, mem_filter, mem_univ, true_and, notMem_empty, iff_false, heq]
        intro hm'
        exact hq (map_subset_map.2 (subset_univ Wu) hm')
    rw [Fintype.sum_prod_type]
    have hstep : ∀ y₁ : Fin m' → Bool,
        (∑ yo, signVal (modifiedAnd m' p (Sum.elim y₁ (yo ∘ u))) *
          (chi ℝ W₁ y₁ * chi ℝ Wother yo)) =
        (∑ yu : Fin p → Bool, signVal (modifiedAnd m' p (Sum.elim y₁ yu)) *
          (chi ℝ W₁ y₁ * chi ℝ Wu yu)) *
        if Wother = Wu.map u then (2 : ℝ) ^ Fintype.card complT else 0 := by
      intro y₁
      rw [← Equiv.sum_comp splitYo, Fintype.sum_prod_type]
      have hcomp : ∀ yu yc, splitYo (yu, yc) ∘ u = yu := fun yu yc ↦
        congrArg Prod.fst (splitYo.left_inv (yu, yc))
      have hinner : ∀ yu : Fin p → Bool,
          (∑ yc : complT → Bool, signVal (modifiedAnd m' p (Sum.elim y₁ (splitYo (yu, yc) ∘ u))) *
            (chi ℝ W₁ y₁ * chi ℝ Wother (splitYo (yu, yc)))) =
          (signVal (modifiedAnd m' p (Sum.elim y₁ yu)) * (chi ℝ W₁ y₁ * chi ℝ Wu yu)) *
            if Wother = Wu.map u then (2 : ℝ) ^ Fintype.card complT else 0 := by
        intro yu
        simp_rw [hcomp, hchi_yo, ← mul_assoc]
        rw [← mul_sum, sum_chi]
        simp only [hWc_iff]
      simp_rw [hinner]
      rw [← sum_mul]
    simp_rw [hstep, ← sum_mul]
    let Wm : Finset (Fin m' ⊕ Fin p) :=
      W₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Wu.map ⟨Sum.inr, Sum.inr_injective⟩
    have hmfc : (∑ y₁ : Fin m' → Bool, ∑ yu : Fin p → Bool,
        signVal (modifiedAnd m' p (Sum.elim y₁ yu)) * (chi ℝ W₁ y₁ * chi ℝ Wu yu)) =
        t' * (2 : ℝ) ^ p * boolFourierCoeff (modifiedAnd m' p) Wm := by
      let em : ((Fin m' → Bool) × (Fin p → Bool)) ≃ ((Fin m' ⊕ Fin p) → Bool) :=
        { toFun := fun q ↦ Sum.elim q.1 q.2
          invFun := fun z ↦ (fun i ↦ z (Sum.inl i), fun j ↦ z (Sum.inr j))
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun z ↦ by ext (i | j) <;> rfl }
      change _ = t' * (2 : ℝ) ^ p * fourierCoeff _ Wm
      rw [fourierCoeff_eq_sum, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin, pow_add, ← Equiv.sum_comp em, Fintype.sum_prod_type]
      have h2p : (2 : ℝ) ^ p ≠ 0 := by positivity
      have hcm : ∀ y₁ yu, chi ℝ Wm (em (y₁, yu)) = chi ℝ W₁ y₁ * chi ℝ Wu yu := by
        intro y₁ yu
        simp_rw [chi_eq_prod_signVal, Wm]
        rw [prod_union (by simp [disjoint_left]), prod_map, prod_map]; rfl
      simp_rw [hcm]
      dsimp only [t']
      field_simp
      rfl
    rw [hmfc, hNo_split]
    split_ifs <;> ring
  -- Inner average for x = b ≠ b₀
  have hinner_other : ∀ b ∈ univ.erase b₀,
      (∑ p_y : (Fin m' → Bool) × (NonFirstTargetVar m m' → Bool),
        signVal (modifiedAd m m' p u (splitEquiv (b, p_y.1, p_y.2))) *
          (chi ℝ W₁ p_y.1 * chi ℝ Wother p_y.2)) =
      t' * No *
        if W₁ = ∅ ∧ ∀ b' ∈ univ.erase b₀, b' ≠ b → Wb b' = ∅ then
          boolFourierCoeff (boolAnd m') (Wb b)
        else 0 := by
    intro b hb
    have hb_ne : b ≠ b₀ := ne_of_mem_erase hb
    have hval : ∀ y₁ yo, modifiedAd m m' p u (splitEquiv (b, y₁, yo)) =
        boolAnd m' (fun j ↦ yo ⟨(b, j), hb_ne⟩) := by
      intro y₁ yo
      rw [modifiedAd_of_ne_allPlus m m' p u hb_ne]
      congr 1; ext j; exact dite_eq_right hb_ne
    simp_rw [hval]
    rw [Fintype.sum_prod_type, sum_comm]
    have hpull1 : ∀ yo,
        (∑ y₁ : Fin m' → Bool,
          signVal (boolAnd m' fun j ↦ yo ⟨(b, j), hb_ne⟩) * (chi ℝ W₁ y₁ * chi ℝ Wother yo)) =
        (if W₁ = ∅ then t' else 0) *
          (signVal (boolAnd m' fun j ↦ yo ⟨(b, j), hb_ne⟩) * chi ℝ Wother yo) := by
      intro yo
      have : (∑ y₁ : Fin m' → Bool,
          signVal (boolAnd m' fun j ↦ yo ⟨(b, j), hb_ne⟩) * (chi ℝ W₁ y₁ * chi ℝ Wother yo)) =
          (∑ y₁ : Fin m' → Bool, chi ℝ W₁ y₁) *
            (signVal (boolAnd m' fun j ↦ yo ⟨(b, j), hb_ne⟩) * chi ℝ Wother yo) := by
        rw [sum_mul]; refine sum_congr rfl fun y₁ _ ↦ by ring
      rw [this, sum_chi, Fintype.card_fin]
    simp_rw [hpull1, ← mul_sum]
    let restT := {q : NonFirstTargetVar m m' // q.1.1 ≠ b}
    let eB : Fin m' ↪ NonFirstTargetVar m m' :=
      ⟨fun j ↦ ⟨(b, j), hb_ne⟩, fun _ _ h ↦ (Prod.mk.inj (Subtype.mk.inj h)).2⟩
    let splitYo : ((Fin m' → Bool) × (restT → Bool)) ≃ (NonFirstTargetVar m m' → Bool) :=
      { toFun := fun ⟨yb, yr⟩ q ↦ if h : q.1.1 = b then yb q.1.2 else yr ⟨q, h⟩
        invFun := fun yo ↦ (fun j ↦ yo ⟨(b, j), hb_ne⟩, fun q ↦ yo q.1)
        left_inv := fun ⟨yb, yr⟩ ↦ by
          apply Prod.ext
          · ext j; exact dite_eq_left rfl
          · ext ⟨q, hq⟩; exact dite_eq_right hq
        right_inv := fun yo ↦ by
          ext ⟨⟨b', j⟩, hb'⟩; dsimp only
          by_cases h : b' = b
          · subst h; exact dite_eq_left rfl
          · exact dite_eq_right h }
    let Wr : Finset restT := univ.filter fun q ↦ q.1 ∈ Wother
    have hWr_iff : Wr = ∅ ↔ ∀ b' ∈ univ.erase b₀, b' ≠ b → Wb b' = ∅ := by
      simp only [Finset.ext_iff, Wr, Wb, Wother, mem_filter, mem_univ, true_and, notMem_empty,
        iff_false, mem_erase, ne_eq]
      constructor
      · intro h b' hb'0 hb' j hj
        exact h ⟨⟨(b', j), hb'0.1⟩, hb'⟩ hj
      · intro h ⟨⟨⟨b', j⟩, hb'0⟩, hb'⟩ hj
        exact h b' ⟨hb'0, trivial⟩ hb' j hj
    have hchi_yo : ∀ yb yr, chi ℝ Wother (splitYo (yb, yr)) = chi ℝ (Wb b) yb * chi ℝ Wr yr := by
      intro yb yr
      simp_rw [chi_eq_prod_signVal]
      let eR : restT ↪ NonFirstTargetVar m m' := ⟨Subtype.val, Subtype.val_injective⟩
      have hWo : Wother = (Wb b).map eB ∪ Wr.map eR := by
        ext ⟨⟨b', j⟩, hb'0⟩
        rw [mem_union, mem_map, mem_map]
        by_cases h : b' = b
        · subst h
          refine ⟨fun hj ↦ Or.inl ⟨j, mem_filter.2 ⟨mem_univ j, (mem_filter.1 hj).2⟩, rfl⟩, ?_⟩
          rintro (⟨j', hj', heq⟩ | ⟨⟨_, hq⟩, _, heq⟩)
          · have hje : j' = j := (Prod.mk.inj (Subtype.mk.inj heq)).2
            exact mem_filter.2 ⟨mem_univ _, hje ▸ (mem_filter.1 hj').2⟩
          · exact (hq (congrArg (Prod.fst ∘ Subtype.val) heq)).elim
        · refine ⟨fun hj ↦ Or.inr ⟨⟨⟨(b', j), hb'0⟩, h⟩, mem_filter.2 ⟨mem_univ _, hj⟩, rfl⟩, ?_⟩
          rintro (⟨_, _, heq⟩ | ⟨r, hr, heq⟩)
          · exact (h (congrArg (Prod.fst ∘ Subtype.val) heq).symm).elim
          · exact heq ▸ (mem_filter.1 hr).2
      conv_lhs => rw [hWo]
      rw [prod_union, prod_map, prod_map]
      · congr 1
        · exact prod_congr rfl fun j _ ↦ congrArg signVal (dite_eq_left (rfl : b = b))
        · exact prod_congr rfl fun ⟨q, hq⟩ _ ↦ congrArg signVal (dite_eq_right hq)
      · simp only [disjoint_left, mem_map]
        rintro _ ⟨j, _, rfl⟩ ⟨⟨q, hq⟩, _, heq⟩
        exact hq (congrArg (Prod.fst ∘ Subtype.val) heq)
    have hNo_split : No = t' * (2 : ℝ) ^ Fintype.card restT := by
      have hsub_eq : Fintype.card {q : NonFirstTargetVar m m' // q.1.1 = b} = m' :=
        Fintype.card_congr
          { toFun := fun q ↦ q.1.1.2
            invFun := fun j ↦ ⟨⟨(b, j), hb_ne⟩, rfl⟩
            left_inv := fun ⟨⟨⟨_, _⟩, _⟩, h⟩ ↦ by subst h; rfl
            right_inv := fun _ ↦ rfl } |>.trans (Fintype.card_fin m')
      have hci : Fintype.card (NonFirstTargetVar m m') = m' + Fintype.card restT := by
        have hc : Fintype.card restT = Fintype.card (NonFirstTargetVar m m') - m' := by
          rw [Fintype.card_subtype_compl, hsub_eq]
        have hle : m' ≤ Fintype.card (NonFirstTargetVar m m') := by
          have := card_le_univ (univ.map eB); rwa [card_map, card_univ, Fintype.card_fin] at this
        omega
      change (2 : ℝ) ^ Fintype.card (NonFirstTargetVar m m') = _
      rw [hci, pow_add]
    rw [← Equiv.sum_comp splitYo, Fintype.sum_prod_type]
    have hsb : ∀ yb yr, (fun j ↦ splitYo (yb, yr) ⟨(b, j), hb_ne⟩) = yb :=
      fun yb yr ↦ congrArg Prod.fst (splitYo.left_inv (yb, yr))
    have hin : ∀ yb : Fin m' → Bool,
        (∑ yr : restT → Bool,
          signVal (boolAnd m' fun j ↦ splitYo (yb, yr) ⟨(b, j), hb_ne⟩) *
            chi ℝ Wother (splitYo (yb, yr))) =
        (signVal (boolAnd m' yb) * chi ℝ (Wb b) yb) *
          if ∀ b' ∈ univ.erase b₀, b' ≠ b → Wb b' = ∅ then (2 : ℝ) ^ Fintype.card restT else 0 := by
      intro yb
      simp_rw [hsb, hchi_yo, ← mul_assoc]
      rw [← mul_sum, sum_chi]
      simp only [hWr_iff]
    simp_rw [hin]
    rw [← sum_mul]
    have hfc_and : (∑ yb : Fin m' → Bool, signVal (boolAnd m' yb) * chi ℝ (Wb b) yb) =
        t' * boolFourierCoeff (boolAnd m') (Wb b) := by
      change _ = t' * fourierCoeff _ (Wb b)
      rw [fourierCoeff_eq_sum, Fintype.card_fin]
      dsimp only [t']; field_simp
    rw [hfc_and, hNo_split]
    by_cases hW1 : W₁ = ∅
    · by_cases hrest : ∀ b' ∈ univ.erase b₀, b' ≠ b → Wb b' = ∅
      · rw [ite_eq_left hW1, ite_eq_left hrest, ite_eq_left ⟨hW1, hrest⟩]; ring
      · rw [ite_eq_left hW1, ite_eq_right hrest, ite_eq_right (fun h ↦ hrest h.2)]; ring
    · rw [ite_eq_right hW1, zero_mul, ite_eq_right (fun h ↦ hW1 h.1), mul_zero]
  -- Assemble full sum over x : Fin m → Bool
  change fourierCoeff _ W = _
  rw [fourierCoeff_eq_sum, hcard, ← Equiv.sum_comp splitEquiv, Fintype.sum_prod_type,
    ← sum_erase_add univ _ (mem_univ b₀)]
  have hpull_x : ∀ x : Fin m → Bool,
      (∑ py : (Fin m' → Bool) × (NonFirstTargetVar m m' → Bool),
        signVal (modifiedAd m m' p u (splitEquiv (x, py.1, py.2))) *
          chi ℝ W (splitEquiv (x, py.1, py.2))) =
      chi ℝ Wx x * ∑ py : (Fin m' → Bool) × (NonFirstTargetVar m m' → Bool),
        signVal (modifiedAd m m' p u (splitEquiv (x, py.1, py.2))) *
          (chi ℝ W₁ py.1 * chi ℝ Wother py.2) := by
    intro x; rw [mul_sum]
    refine sum_congr rfl fun py _ ↦ by rw [hchi]; ring
  simp_rw [hpull_x]
  have hchi_b₀ : chi ℝ Wx b₀ = 1 := by
    rw [chi_eq_prod_signVal]; exact prod_eq_one fun _ _ ↦ by simp [b₀, signVal]
  rw [hinner_b₀, hchi_b₀, one_mul]
  have hsum_er_rw : (∑ x ∈ univ.erase b₀,
      chi ℝ Wx x * ∑ py : (Fin m' → Bool) × (NonFirstTargetVar m m' → Bool),
        signVal (modifiedAd m m' p u (splitEquiv (x, py.1, py.2))) *
          (chi ℝ W₁ py.1 * chi ℝ Wother py.2)) =
      t' * No * ∑ b ∈ univ.erase b₀,
        chi ℝ Wx b * if W₁ = ∅ ∧ ∀ b' ∈ univ.erase b₀, b' ≠ b → Wb b' = ∅ then
          boolFourierCoeff (boolAnd m') (Wb b) else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun b hb ↦ by rw [hinner_other b hb]; ring
  rw [hsum_er_rw]
  have hcancel : ∀ A B : ℝ, (t' * No * A + t' * No * B) / (t * t' * No) = (B + A) / t := by
    intro A B; field_simp; ring
  rw [hcancel]
  -- Simplify slices of Wm = W₁.inl ∪ Wu.inr
  let Wm : Finset (Fin m' ⊕ Fin p) :=
    W₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Wu.map ⟨Sum.inr, Sum.inr_injective⟩
  have hfm := fourierCoeff_modifiedAnd hm' hp Wm
  dsimp only at hfm
  have hWm_S : (univ.filter fun i ↦ Sum.inl i ∈ Wm) = W₁ := by ext i; simp [Wm]
  have hWm_T : (univ.filter fun j ↦ Sum.inr j ∈ Wm) = Wu := by ext j; simp [Wm]
  rw [hWm_S, hWm_T] at hfm
  change boolFourierCoeff (modifiedAnd m' p)
    (W₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Wu.map ⟨Sum.inr, Sum.inr_injective⟩) = _ at hfm
  rw [hfm]
  by_cases hW1 : W₁ = ∅
  · by_cases hWo : Wother = ∅
    · have hWu0 : Wu = ∅ := by ext ℓ; simp [Wu, hWo]
      have hWb0 : ∀ b ∈ univ.erase b₀, Wb b = ∅ := by
        intro b hb; ext j
        have := Finset.ext_iff.1 hWo ⟨(b, j), ne_of_mem_erase hb⟩
        simpa [Wb, Wother] using this
      have hwo_eq : Wother = Wu.map u := by rw [hWo, hWu0, map_empty]
      rw [ite_eq_left hwo_eq, ite_eq_left ⟨hW1, hWu0⟩, ite_eq_left ⟨hW1, hWo⟩]
      have hcond : ∀ b ∈ univ.erase b₀,
          chi ℝ Wx b * (if W₁ = ∅ ∧ ∀ b' ∈ univ.erase b₀, b' ≠ b → Wb b' = ∅ then
            boolFourierCoeff (boolAnd m') (Wb b) else 0) =
          chi ℝ Wx b * (1 - 2 / t') := fun b hb ↦ by
        rw [ite_eq_left ⟨hW1, fun b' hb' _ ↦ hWb0 b' hb'⟩, hWb0 b hb,
          fourierCoeff_boolAnd hm' ∅, ite_eq_left rfl]
      rw [sum_congr rfl hcond, ← sum_mul]
      have htot := sum_erase_add univ (fun b ↦ chi ℝ Wx b) (mem_univ b₀)
      rw [sum_chi, hchi_b₀, Fintype.card_fin] at htot
      change (∑ b ∈ univ.erase b₀, chi ℝ Wx b) + 1 = if Wx = ∅ then t else 0 at htot
      have hadd : (1 - 2 / t') + (∑ b ∈ univ.erase b₀, chi ℝ Wx b) * (1 - 2 / t') =
          ((∑ b ∈ univ.erase b₀, chi ℝ Wx b) + 1) * (1 - 2 / t') := by ring
      rw [hadd, htot]
      split_ifs
      · field_simp
      · simp
    · conv_rhs => rw [ite_eq_right (fun h ↦ hWo h.2), ite_eq_left hW1]
      have hB0 : ∀ x : ℝ,
          ((if Wother = Wu.map u then
            if W₁ = ∅ ∧ Wu = ∅ then 1 - 2 / t'
            else if Wu = ∅ ∧ i₀ ∉ W₁ then 2 * (-1 : ℝ) ^ (#W₁ + 1) / t'
            else if Wu = ∅ ∧ i₀ ∈ W₁ then 2 * (-1 : ℝ) ^ (#W₁ + 1) * (1 - 2 / (2 : ℝ) ^ p) / t'
            else if Wu ≠ ∅ ∧ i₀ ∈ W₁ then 4 * (-1 : ℝ) ^ (#W₁ + #Wu) / ((2 : ℝ) ^ p * t')
            else 0
          else 0) + x) = x := fun x ↦ by
        by_cases heq : Wother = Wu.map u
        · have hWu_ne : Wu ≠ ∅ := fun h0 ↦ hWo (by simp [heq, h0])
          have hni : i₀ ∉ W₁ := hW1 ▸ notMem_empty i₀
          rw [ite_eq_left heq, ite_eq_right (fun h ↦ hWu_ne h.2),
            ite_eq_right (fun h ↦ hWu_ne h.1), ite_eq_right (fun h ↦ hWu_ne h.1),
            ite_eq_right (fun h ↦ hni h.2), zero_add]
        · rw [ite_eq_right heq, zero_add]
      change _ = ∑ b ∈ univ.erase b₀, _
      rw [hB0, div_eq_mul_inv, Finset.sum_mul]
      simp_rw [← div_eq_mul_inv]
      obtain ⟨⟨⟨b₁, j₁⟩, hb₁0⟩, hj₁⟩ := nonempty_iff_ne_empty.2 hWo
      have hb₁_ne : Wb b₁ ≠ ∅ := nonempty_iff_ne_empty.1 ⟨j₁, by simpa [Wb, Wother] using hj₁⟩
      have hb₁_mem : b₁ ∈ univ.erase b₀ := mem_erase.2 ⟨hb₁0, mem_univ _⟩
      refine sum_congr rfl fun b hb ↦ ?_
      by_cases hbb₁ : b = b₁
      · subst hbb₁
        by_cases hrest : ∀ b' ∈ univ.erase b₀, b' ≠ b → Wb b' = ∅
        · rw [ite_eq_left ⟨hW1, hrest⟩, ite_eq_left ⟨hb₁_ne, hrest⟩,
            fourierCoeff_boolAnd hm' (Wb b), ite_eq_right hb₁_ne]
          field_simp; ring
        · rw [ite_eq_right (fun h ↦ hrest h.2), ite_eq_right (fun h ↦ hrest h.2)]; simp
      · have hnot : ¬ ∀ b' ∈ univ.erase b₀, b' ≠ b → Wb b' = ∅ :=
          fun h ↦ hb₁_ne (h b₁ hb₁_mem (Ne.symm hbb₁))
        rw [ite_eq_right (fun h ↦ hnot h.2), ite_eq_right (fun h ↦ hnot h.2)]; simp
  · have hsum0 : (∑ b ∈ univ.erase b₀,
        chi ℝ Wx b * if W₁ = ∅ ∧ ∀ b' ∈ univ.erase b₀, b' ≠ b → Wb b' = ∅ then
          boolFourierCoeff (boolAnd m') (Wb b) else 0) = 0 :=
      sum_eq_zero fun b _ ↦ by rw [ite_eq_right (fun h ↦ hW1 h.1), mul_zero]
    rw [hsum0, add_zero]
    conv_rhs => rw [ite_eq_right (fun h ↦ hW1 h.1), ite_eq_right hW1]
    by_cases hi₀ : i₀ ∈ W₁
    · conv_rhs => rw [ite_eq_right (not_not.2 hi₀)]
      by_cases hWo : Wother = ∅
      · have hWu0 : Wu = ∅ := by ext ℓ; simp [Wu, hWo]
        have hwo_eq : Wother = Wu.map u := by rw [hWo, hWu0, map_empty]
        conv_rhs => rw [ite_eq_left hWo]
        rw [ite_eq_left hwo_eq, ite_eq_right (fun h ↦ hW1 h.1),
          ite_eq_right (fun h ↦ h.2 hi₀), ite_eq_left ⟨hWu0, hi₀⟩, div_div, mul_comm t' t]
      · conv_rhs => rw [ite_eq_right hWo]
        by_cases heq : Wother = Wu.map u
        · have hWu_ne : Wu ≠ ∅ := fun h0 ↦ hWo (by simp [heq, h0])
          conv_rhs => rw [ite_eq_left heq]
          rw [ite_eq_left heq, ite_eq_right (fun h ↦ hW1 h.1),
            ite_eq_right (fun h ↦ hWu_ne h.1), ite_eq_right (fun h ↦ hWu_ne h.1),
            ite_eq_left ⟨hWu_ne, hi₀⟩, div_div]
          congr 1; dsimp only [t, t']; ring
        · conv_rhs => rw [ite_eq_right heq]
          rw [ite_eq_right heq, zero_div]
    · conv_rhs => rw [ite_eq_left hi₀]
      by_cases hWo : Wother = ∅
      · have hWu0 : Wu = ∅ := by ext ℓ; simp [Wu, hWo]
        have hwo_eq : Wother = Wu.map u := by rw [hWo, hWu0, map_empty]
        conv_rhs => rw [ite_eq_left hWo]
        rw [ite_eq_left hwo_eq, ite_eq_right (fun h ↦ hW1 h.1),
          ite_eq_left ⟨hWu0, hi₀⟩, div_div, mul_comm t' t]
      · conv_rhs => rw [ite_eq_right hWo]
        by_cases heq : Wother = Wu.map u
        · have hWu_ne : Wu ≠ ∅ := fun h0 ↦ hWo (by simp [heq, h0])
          rw [ite_eq_left heq, ite_eq_right (fun h ↦ hW1 h.1),
            ite_eq_right (fun h ↦ hWu_ne h.1), ite_eq_right (fun h ↦ hWu_ne h.1),
            ite_eq_right (fun h ↦ hi₀ h.2), zero_div]
        · rw [ite_eq_right heq, zero_div]

private theorem sparsity_modifiedAd_bounds {m m' p : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m')
    (hp : 2 ≤ p) (u : Fin p ↪ NonFirstTargetVar m m')
    (h2_inl : ∀ (b : Fin m → Bool) (Tx : Finset (Fin m)) (S : Finset (Fin m')) i,
      Sum.inl i ∈ Tx.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        S.map ⟨fun j ↦ Sum.inr (b, j), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩ ↔ i ∈ Tx)
    (h2_inr : ∀ (b : Fin m → Bool) (Tx : Finset (Fin m)) (S : Finset (Fin m')) b' j,
      Sum.inr (b', j) ∈ Tx.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        S.map ⟨fun j ↦ Sum.inr (b, j), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩ ↔
        b' = b ∧ j ∈ S)
    (h3_inl : ∀ (Tx : Finset (Fin m)) (S : Finset (Fin m')) (Tu : Finset (Fin p)) i,
      Sum.inl i ∈ (Tx.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        S.map ⟨fun j ↦ Sum.inr (allPlus m, j), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩) ∪
        Tu.map ⟨fun ℓ ↦ Sum.inr (u ℓ).1, fun _ _ h ↦ u.injective (Subtype.ext (Sum.inr.inj h))⟩ ↔
        i ∈ Tx)
    (h3_b₀ : ∀ (Tx : Finset (Fin m)) (S : Finset (Fin m')) (Tu : Finset (Fin p)) j,
      Sum.inr (allPlus m, j) ∈ (Tx.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        S.map ⟨fun j ↦ Sum.inr (allPlus m, j), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩) ∪
        Tu.map ⟨fun ℓ ↦ Sum.inr (u ℓ).1, fun _ _ h ↦ u.injective (Subtype.ext (Sum.inr.inj h))⟩ ↔
        j ∈ S)
    (h3_other : ∀ (Tx : Finset (Fin m)) (S : Finset (Fin m')) (Tu : Finset (Fin p))
      (q : NonFirstTargetVar m m'),
      Sum.inr q.1 ∈ (Tx.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        S.map ⟨fun j ↦ Sum.inr (allPlus m, j), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩) ∪
        Tu.map ⟨fun ℓ ↦ Sum.inr (u ℓ).1, fun _ _ h ↦ u.injective (Subtype.ext (Sum.inr.inj h))⟩ ↔
        q ∈ Tu.map u)
    (habs_other_block : ∀ (b : Fin m → Bool), b ≠ allPlus m → ∀ (S : Finset (Fin m')), S ≠ ∅ →
      ∀ (Tx : Finset (Fin m)),
      |boolFourierCoeff (modifiedAd m m' p u) (Tx.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        S.map ⟨fun j ↦ Sum.inr (b, j), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩)| =
        2 / (((2 ^ m : ℕ) : ℝ) * ((2 ^ m' : ℕ) : ℝ)))
    (habs_u_term : ∀ (S : Finset (Fin m')), ⟨0, hm'⟩ ∈ S → ∀ (Tu : Finset (Fin p)), Tu ≠ ∅ →
      ∀ (Tx : Finset (Fin m)),
      |boolFourierCoeff (modifiedAd m m' p u) ((Tx.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        S.map ⟨fun j ↦ Sum.inr (allPlus m, j), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩) ∪
        Tu.map ⟨fun ℓ ↦ Sum.inr (u ℓ).1, fun _ _ h ↦ u.injective (Subtype.ext (Sum.inr.inj h))⟩)| =
        4 / ((2 : ℝ) ^ p * ((2 ^ m : ℕ) : ℝ) * ((2 ^ m' : ℕ) : ℝ))) :
    let t : ℕ := 2 ^ m
    let t' : ℕ := 2 ^ m'
    let f := modifiedAd m m' p u
    (1 / 4 : ℝ) * ((2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ) + (t : ℝ) ^ 2 * (t' : ℝ)) ≤
      (sparsity f : ℝ) ∧
    (sparsity f : ℝ) ≤ (2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ) + (t : ℝ) ^ 2 * (t' : ℝ) := by
  intro t t' f
  have hp1 : 1 ≤ p := by omega
  let b₀ : Fin m → Bool := allPlus m
  let i₀ : Fin m' := ⟨0, hm'⟩
  have htc : (2 : ℝ) ^ m = (t : ℝ) := by dsimp [t]; push_cast; rfl
  have ht'c : (2 : ℝ) ^ m' = (t' : ℝ) := by dsimp [t']; push_cast; rfl
  have ht_pos : (0 : ℝ) < t := by positivity
  have h2p_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ p :=
    (show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hp
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have h1sub_pos : 0 < 1 - 2 / (2 : ℝ) ^ p := by
    have : 2 / (2 : ℝ) ^ p ≤ 1 / 2 := by rw [div_le_div_iff₀ h2p_pos (by norm_num)]; linarith
    linarith
  let inlM : Fin m ↪ Fin m ⊕ ((Fin m → Bool) × Fin m') := ⟨Sum.inl, Sum.inl_injective⟩
  let inrM : (Fin m → Bool) → (Fin m' ↪ Fin m ⊕ ((Fin m → Bool) × Fin m')) :=
    fun b ↦ ⟨fun j ↦ Sum.inr (b, j), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
  let inrU : Fin p ↪ Fin m ⊕ ((Fin m → Bool) × Fin m') :=
    ⟨fun ℓ ↦ Sum.inr (u ℓ).1, fun _ _ h ↦ u.injective (Subtype.ext (Sum.inr.inj h))⟩
  let A_i₀ : Finset (Finset (Fin m')) := univ.filter fun S ↦ i₀ ∈ S
  have hcard_Ai₀ : #A_i₀ = 2 ^ (m' - 1) := by
    let Ac : Finset (Finset (Fin m')) := univ.filter fun S ↦ i₀ ∉ S
    have hAc : #Ac = 2 ^ (m' - 1) := by
      have heq : Ac = (univ.erase i₀).powerset := by ext S; simp [Ac, subset_erase]
      rw [heq, card_powerset, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
    have htot : #A_i₀ + #Ac = 2 ^ m' := by
      rw [Finset.card_filter_add_card_filter_not, card_univ, Fintype.card_finset, Fintype.card_fin]
    have h2m' : 2 ^ m' = 2 ^ (m' - 1) + 2 ^ (m' - 1) := by
      conv_lhs => rw [show m' = (m' - 1) + 1 by omega, pow_succ]
      omega
    omega
  have ht'_half : (2 : ℝ) * (2 : ℝ) ^ (m' - 1) = (t' : ℝ) := by
    rw [← ht'c]; conv_rhs => rw [show m' = (m' - 1) + 1 by omega, pow_succ]
    ring
  let emb1 : Finset (Fin m) × {S : Finset (Fin m') // S ∈ A_i₀} × Finset (Fin p) ↪
      Finset (Fin m ⊕ ((Fin m → Bool) × Fin m')) :=
    { toFun := fun ⟨Tx, S, Tu⟩ ↦ (Tx.map inlM ∪ S.1.map (inrM b₀)) ∪ Tu.map inrU
      inj' := by
        rintro ⟨Tx₁, ⟨S₁, _⟩, Tu₁⟩ ⟨Tx₂, ⟨S₂, _⟩, Tu₂⟩ heq
        have hTx : Tx₁ = Tx₂ := by
          ext i; have := Finset.ext_iff.1 heq (Sum.inl i); rwa [h3_inl, h3_inl] at this
        have hS : S₁ = S₂ := by
          ext j; have := Finset.ext_iff.1 heq (Sum.inr (b₀, j)); rwa [h3_b₀, h3_b₀] at this
        have hTu : Tu₁ = Tu₂ := by
          ext ℓ; have := Finset.ext_iff.1 heq (Sum.inr (u ℓ).1)
          rw [h3_other, h3_other] at this
          simpa only [mem_map, u.injective.eq_iff, exists_eq_right] using this
        subst hTx hS hTu; rfl }
  let emb2 : Finset (Fin m) × {b : Fin m → Bool // b ≠ b₀} × {S : Finset (Fin m') // S ≠ ∅} ↪
      Finset (Fin m ⊕ ((Fin m → Bool) × Fin m')) :=
    { toFun := fun ⟨Tx, b, S⟩ ↦ Tx.map inlM ∪ S.1.map (inrM b.1)
      inj' := by
        rintro ⟨Tx₁, ⟨b₁', _⟩, ⟨S₁, hS₁⟩⟩ ⟨Tx₂, ⟨b₂', _⟩, ⟨S₂, hS₂⟩⟩ heq
        have hTx : Tx₁ = Tx₂ := by
          ext i; have := Finset.ext_iff.1 heq (Sum.inl i); rwa [h2_inl, h2_inl] at this
        obtain ⟨j₁, hj₁⟩ := nonempty_iff_ne_empty.2 hS₁
        have hmem := (Finset.ext_iff.1 heq (Sum.inr (b₁', j₁))).1
          ((h2_inr b₁' Tx₁ S₁ b₁' j₁).2 ⟨rfl, hj₁⟩)
        have hb : b₁' = b₂' := ((h2_inr b₂' Tx₂ S₂ b₁' j₁).1 hmem).1
        subst hTx hb
        have hS : S₁ = S₂ := by
          ext j; have := Finset.ext_iff.1 heq (Sum.inr (b₁', j))
          rw [h2_inr, h2_inr] at this; simpa using this
        have hsub : (⟨S₁, hS₁⟩ : {S : Finset (Fin m') // S ≠ ∅}) = ⟨S₂, hS₂⟩ := Subtype.ext hS
        rw [hsub] }
  let Ac_ne : Finset (Finset (Fin m')) := univ.filter fun S ↦ S ≠ ∅ ∧ i₀ ∉ S
  have hcard_Ac_ne : #Ac_ne = 2 ^ (m' - 1) - 1 := by
    have heq : Ac_ne = (univ.erase i₀).powerset.erase ∅ := by ext S; simp [Ac_ne, subset_erase]
    rw [heq, card_erase_of_mem (empty_mem_powerset _), card_powerset,
      card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
  let emb3 : Finset (Fin m) × {S : Finset (Fin m') // S ∈ Ac_ne} ↪
      Finset (Fin m ⊕ ((Fin m → Bool) × Fin m')) :=
    { toFun := fun ⟨Tx, S⟩ ↦ Tx.map inlM ∪ S.1.map (inrM b₀)
      inj' := by
        rintro ⟨Tx₁, ⟨S₁, _⟩⟩ ⟨Tx₂, ⟨S₂, _⟩⟩ heq
        have hTx : Tx₁ = Tx₂ := by
          ext i; have := Finset.ext_iff.1 heq (Sum.inl i); rwa [h2_inl, h2_inl] at this
        have hS : S₁ = S₂ := by
          ext j; have := Finset.ext_iff.1 heq (Sum.inr (b₀, j))
          rw [h2_inr, h2_inr] at this; simpa using this
        subst hTx hS; rfl }
  let F1 := univ.map emb1; let F2 := univ.map emb2; let F3 := univ.map emb3
  have hdisj12 : Disjoint F1 F2 := by
    simp only [F1, F2, disjoint_left, mem_map, mem_univ, true_and]
    rintro _ ⟨⟨Tx₁, ⟨S₁, hS₁⟩, Tu₁⟩, rfl⟩ ⟨⟨Tx₂, ⟨b₂, hb₂⟩, ⟨S₂, _⟩⟩, heq⟩
    have hmem := (Finset.ext_iff.1 heq.symm (Sum.inr (b₀, i₀))).1
      ((h3_b₀ Tx₁ S₁ Tu₁ i₀).2 (mem_filter.1 hS₁).2)
    exact hb₂ ((h2_inr b₂ Tx₂ S₂ b₀ i₀).1 hmem).1.symm
  have hF1_sub : F1 ⊆ supp f := by
    intro W hW; rcases mem_map.1 hW with ⟨⟨Tx, ⟨S, hS⟩, Tu⟩, _, rfl⟩
    have hi : i₀ ∈ S := (mem_filter.1 hS).2
    by_cases hTu : Tu = ∅
    · subst hTu
      have hfc := fourierCoeff_modifiedAd hm' hp1 u (emb1 (Tx, ⟨S, hS⟩, ∅))
      dsimp only at hfc; rw [htc, ht'c] at hfc; change boolFourierCoeff f _ = _ at hfc
      have hW1 : (univ.filter fun k ↦ Sum.inr (b₀, k) ∈ emb1 (Tx, ⟨S, hS⟩, ∅)) = S := by
        ext k; simp only [mem_filter, mem_univ, true_and]; exact h3_b₀ Tx S ∅ k
      have hWo : (univ.filter fun q : NonFirstTargetVar m m' ↦
          Sum.inr q.1 ∈ emb1 (Tx, ⟨S, hS⟩, ∅)) = ∅ := by
        ext q; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        exact fun h ↦ notMem_empty q (by simpa using (h3_other Tx S ∅ q).1 h)
      have hSne : S ≠ ∅ := nonempty_iff_ne_empty.1 ⟨i₀, hi⟩
      rw [mem_boolSupport, hfc, hW1, hWo, ite_eq_right (fun h ↦ hSne h.1), ite_eq_right hSne,
        ite_eq_right (not_not.2 hi), ite_eq_left rfl, ← abs_pos, abs_div, abs_mul, abs_mul,
        abs_neg_one_pow, abs_of_pos h1sub_pos]
      positivity
    · rw [mem_boolSupport, ← abs_pos]
      change 0 < |boolFourierCoeff f ((Tx.map inlM ∪ S.map (inrM b₀)) ∪ Tu.map inrU)|
      rw [habs_u_term S hi Tu hTu Tx]; positivity
  have hF2_sub : F2 ⊆ supp f := by
    intro W hW; rcases mem_map.1 hW with ⟨⟨Tx, ⟨b, hb⟩, ⟨S, hS⟩⟩, _, rfl⟩
    rw [mem_boolSupport, ← abs_pos]
    change 0 < |boolFourierCoeff f (Tx.map inlM ∪ S.map (inrM b))|
    rw [habs_other_block b hb S hS Tx]; positivity
  have hsupp_sub : supp f ⊆ insert ∅ ((F1 ∪ F2) ∪ F3) := by
    intro W hW
    have hnz := mem_boolSupport.1 hW
    have hfc := fourierCoeff_modifiedAd hm' hp1 u W
    dsimp only at hfc; rw [htc, ht'c] at hfc; change boolFourierCoeff f W = _ at hfc
    rw [hfc] at hnz
    let Tx : Finset (Fin m) := univ.filter fun i ↦ Sum.inl i ∈ W
    let W₁ : Finset (Fin m') := univ.filter fun j ↦ Sum.inr (b₀, j) ∈ W
    let Wo : Finset (NonFirstTargetVar m m') := univ.filter fun q ↦ Sum.inr q.1 ∈ W
    let Wu : Finset (Fin p) := univ.filter fun ℓ ↦ u ℓ ∈ Wo
    by_cases hW1 : W₁ = ∅
    · by_cases hWo : Wo = ∅
      · rw [ite_eq_left ⟨hW1, hWo⟩] at hnz
        by_cases hTx : Tx = ∅
        · have hW0 : W = ∅ := by
            ext (i | ⟨b, j⟩)
            · simpa [Tx] using Finset.ext_iff.1 hTx i
            · by_cases hb : b = b₀
              · subst hb; simpa [W₁] using Finset.ext_iff.1 hW1 j
              · simpa [Wo] using Finset.ext_iff.1 hWo ⟨(b, j), hb⟩
          exact hW0 ▸ mem_insert_self _ _
        · rw [ite_eq_right hTx] at hnz; exact absurd rfl hnz
      · rw [ite_eq_right (fun h ↦ hWo h.2), ite_eq_left hW1] at hnz
        refine mem_insert_of_mem (mem_union_left _ (mem_union_right _ ?_))
        obtain ⟨b, hb_er, hb_nz⟩ := exists_ne_zero_of_sum_ne_zero hnz
        have hcond : (univ.filter fun j ↦ Sum.inr (b, j) ∈ W) ≠ ∅ ∧
            ∀ b' ∈ univ.erase b₀, b' ≠ b → (univ.filter fun j ↦ Sum.inr (b', j) ∈ W) = ∅ := by
          by_contra hc; rw [ite_eq_right hc] at hb_nz; exact hb_nz rfl
        let Sb : Finset (Fin m') := univ.filter fun j ↦ Sum.inr (b, j) ∈ W
        refine mem_map.2 ⟨(Tx, ⟨b, ne_of_mem_erase hb_er⟩, ⟨Sb, hcond.1⟩), mem_univ _, ?_⟩
        ext (i | ⟨b', j⟩)
        · change Sum.inl i ∈ Tx.map inlM ∪ Sb.map (inrM b) ↔ _; rw [h2_inl]; simp [Tx]
        · change Sum.inr (b', j) ∈ Tx.map inlM ∪ Sb.map (inrM b) ↔ _; rw [h2_inr]
          by_cases hb'0 : b' = b₀
          · subst hb'0
            exact iff_of_false (fun h ↦ ne_of_mem_erase hb_er h.1.symm)
              (by simpa [W₁] using Finset.ext_iff.1 hW1 j)
          · by_cases hbb' : b' = b
            · subst hbb'; simp [Sb]
            · exact iff_of_false (fun h ↦ hbb' h.1) (by
                simpa using Finset.ext_iff.1 (hcond.2 b' (mem_erase.2 ⟨hb'0, mem_univ _⟩) hbb') j)
    · rw [ite_eq_right (fun h ↦ hW1 h.1), ite_eq_right hW1] at hnz
      by_cases hi : i₀ ∈ W₁
      · rw [ite_eq_right (not_not.2 hi)] at hnz
        by_cases hWo : Wo = ∅
        · refine mem_insert_of_mem (mem_union_left _ (mem_union_left _
            (mem_map.2 ⟨(Tx, ⟨W₁, mem_filter.2 ⟨mem_univ _, hi⟩⟩, ∅), mem_univ _, ?_⟩)))
          ext (i | ⟨b', j⟩)
          · change Sum.inl i ∈ (Tx.map inlM ∪ W₁.map (inrM b₀)) ∪ (∅ : Finset _).map inrU ↔ _
            rw [h3_inl]; simp [Tx]
          · by_cases hb'0 : b' = b₀
            · subst hb'0
              change Sum.inr (b₀, j) ∈
                (Tx.map inlM ∪ W₁.map (inrM b₀)) ∪ (∅ : Finset _).map inrU ↔ _
              rw [h3_b₀]; simp [W₁]
            · let q : NonFirstTargetVar m m' := ⟨(b', j), hb'0⟩
              change Sum.inr q.1 ∈ (Tx.map inlM ∪ W₁.map (inrM b₀)) ∪ (∅ : Finset _).map inrU ↔ _
              rw [h3_other, map_empty]
              exact iff_of_false (notMem_empty _) (by simpa [Wo] using Finset.ext_iff.1 hWo q)
        · rw [ite_eq_right hWo] at hnz
          by_cases heq : Wo = Wu.map u
          · refine mem_insert_of_mem (mem_union_left _ (mem_union_left _
              (mem_map.2 ⟨(Tx, ⟨W₁, mem_filter.2 ⟨mem_univ _, hi⟩⟩, Wu), mem_univ _, ?_⟩)))
            ext (i | ⟨b', j⟩)
            · change Sum.inl i ∈ (Tx.map inlM ∪ W₁.map (inrM b₀)) ∪ Wu.map inrU ↔ _
              rw [h3_inl]; simp [Tx]
            · by_cases hb'0 : b' = b₀
              · subst hb'0
                change Sum.inr (b₀, j) ∈ (Tx.map inlM ∪ W₁.map (inrM b₀)) ∪ Wu.map inrU ↔ _
                rw [h3_b₀]; simp [W₁]
              · let q : NonFirstTargetVar m m' := ⟨(b', j), hb'0⟩
                change Sum.inr q.1 ∈ (Tx.map inlM ∪ W₁.map (inrM b₀)) ∪ Wu.map inrU ↔ _
                rw [h3_other, ← heq]; simp [Wo, q]
          · rw [ite_eq_right heq] at hnz; exact absurd rfl hnz
      · rw [ite_eq_left hi] at hnz
        by_cases hWo : Wo = ∅
        · refine mem_insert_of_mem (mem_union_right _
            (mem_map.2 ⟨(Tx, ⟨W₁, mem_filter.2 ⟨mem_univ _, hW1, hi⟩⟩), mem_univ _, ?_⟩))
          ext (i | ⟨b', j⟩)
          · change Sum.inl i ∈ Tx.map inlM ∪ W₁.map (inrM b₀) ↔ _; rw [h2_inl]; simp [Tx]
          · change Sum.inr (b', j) ∈ Tx.map inlM ∪ W₁.map (inrM b₀) ↔ _; rw [h2_inr]
            by_cases hb'0 : b' = b₀
            · subst hb'0; simp [W₁]
            · exact iff_of_false (fun h ↦ hb'0 h.1)
                (by simpa [Wo] using Finset.ext_iff.1 hWo ⟨(b', j), hb'0⟩)
        · rw [ite_eq_right hWo] at hnz; exact absurd rfl hnz
  have hcF1 : (#F1 : ℝ) = (1 / 2 : ℝ) * (2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ) := by
    simp only [F1, card_map, card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
      Fintype.card_coe, hcard_Ai₀, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ℝ) ^ (m' - 1) = (t' : ℝ) / 2 by linarith [ht'_half], htc]; ring
  have hcF2 : (#F2 : ℝ) = (t : ℝ) * ((t : ℝ) - 1) * ((t' : ℝ) - 1) := by
    have hcb : Fintype.card {b : Fin m → Bool // b ≠ b₀} = t - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        Fintype.card_unique]
    have hcS : Fintype.card {S : Finset (Fin m') // S ≠ ∅} = t' - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_finset, Fintype.card_fin, Fintype.card_unique]
    have ht1 : 1 ≤ t := Nat.one_le_two_pow
    have ht'1 : 1 ≤ t' := Nat.one_le_two_pow
    simp only [F2, card_map, card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
      hcb, hcS, Nat.cast_mul, Nat.cast_sub ht1, Nat.cast_sub ht'1, Nat.cast_one,
      Nat.cast_pow, Nat.cast_ofNat, htc]
    ring
  have hcF3 : (#F3 : ℝ) = (t : ℝ) * ((t' : ℝ) / 2 - 1) := by
    have h1 : 1 ≤ 2 ^ (m' - 1) := Nat.one_le_two_pow
    simp only [F3, card_map, card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
      Fintype.card_coe, hcard_Ac_ne, Nat.cast_mul, Nat.cast_sub h1,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show (2 : ℝ) ^ (m' - 1) = (t' : ℝ) / 2 by linarith [ht'_half], htc]
  have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
      _ = (t : ℝ) := htc
  have ht'_ge2 : (2 : ℝ) ≤ (t' : ℝ) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ m' := pow_le_pow_right₀ (by norm_num) hm'
      _ = (t' : ℝ) := ht'c
  have hp_nonneg : 0 ≤ (2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · have hlb : (#F1 : ℝ) + (#F2 : ℝ) ≤ (sparsity f : ℝ) := by
      exact_mod_cast (card_union_of_disjoint hdisj12 ▸
        card_le_card (union_subset hF1_sub hF2_sub) : #F1 + #F2 ≤ sparsity f)
    rw [hcF1, hcF2] at hlb
    have h1 : ((t : ℝ) / 2) * ((t' : ℝ) / 2) ≤ ((t : ℝ) - 1) * ((t' : ℝ) - 1) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 ht_pos.le
    linarith
  · have hub_nat : sparsity f ≤ 1 + (#F1 + #F2 + #F3) :=
      calc #(supp f) ≤ #(insert ∅ ((F1 ∪ F2) ∪ F3)) := card_le_card hsupp_sub
        _ ≤ #((F1 ∪ F2) ∪ F3) + 1 := card_insert_le _ _
        _ ≤ #(F1 ∪ F2) + #F3 + 1 := by gcongr; exact card_union_le _ _
        _ ≤ #F1 + #F2 + #F3 + 1 := by gcongr; exact card_union_le _ _
        _ = 1 + (#F1 + #F2 + #F3) := by omega
    have hub : (sparsity f : ℝ) ≤ 1 + ((#F1 : ℝ) + (#F2 : ℝ) + (#F3 : ℝ)) := by
      exact_mod_cast hub_nat
    rw [hcF1, hcF2, hcF3] at hub
    nlinarith

/-- Claim `claim:properties of mAD` (`main.tex:1753`) together with the exact `k'` identity from
Table `claim:fnproperties` (`main.tex:1637`): for `m ≥ 1` (`t = 2^m ≥ 2`), `m' ≥ 1`
(`t' = 2^{m'} ≥ 2`), `p ≥ 2`, and any selection `u : Fin p ↪ NonFirstTargetVar m m'` of `p`
non-first-block target variables (existing whenever `p ≤ (t - 1) * m'`), the function
`mAD_{t, t', p} = modifiedAd m m' p u` satisfies:
* `r(mAD_{t, t', p}) = t * m' + m`,
* `(1 / 4) * (2^p * t * t' + t^2 * t') ≤ k(mAD_{t, t', p}) ≤ 2^p * t * t' + t^2 * t'`,
* `k'(mAD_{t, t', p}) = 2^p * t * t' / 4`,
* `(1 / 2) * (t * t') ≤ k''(mAD_{t, t', p}) ≤ t * t'`,
* `δ(mAD_{t, t', p}) = 1 / t'`. -/
public theorem properties_of_modifiedAd {m m' p : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m') (hp : 2 ≤ p)
    (u : Fin p ↪ NonFirstTargetVar m m') :
    let t : ℕ := 2 ^ m
    let t' : ℕ := 2 ^ m'
    let f := modifiedAd m m' p u
    rank f = t * m' + m ∧
    ((1 / 4 : ℝ) * ((2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ) + (t : ℝ) ^ 2 * (t' : ℝ)) ≤
        (sparsity f : ℝ) ∧
      (sparsity f : ℝ) ≤ (2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ) + (t : ℝ) ^ 2 * (t' : ℝ)) ∧
    maxSuppEntropy f = (2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ) / 4 ∧
    ((1 / 2 : ℝ) * ((t : ℝ) * (t' : ℝ)) ≤ maxRankEntropy f ∧
      maxRankEntropy f ≤ (t : ℝ) * (t' : ℝ)) ∧
    weight f = 1 / (t' : ℝ) := by
  intro t t' f
  have hp1 : 1 ≤ p := by omega
  let b₀ : Fin m → Bool := allPlus m
  let b₁ : Fin m → Bool := fun _ ↦ true
  have hb₁_ne : b₁ ≠ b₀ := fun h ↦ by
    have := congrFun h ⟨0, hm⟩; simp [b₁, b₀] at this
  have hb₁_er : b₁ ∈ univ.erase b₀ := mem_erase.2 ⟨hb₁_ne, mem_univ _⟩
  let i₀ : Fin m' := ⟨0, hm'⟩
  have htc : (2 : ℝ) ^ m = (t : ℝ) := by dsimp [t]; push_cast; rfl
  have ht'c : (2 : ℝ) ^ m' = (t' : ℝ) := by dsimp [t']; push_cast; rfl
  let inlM : Fin m ↪ Fin m ⊕ ((Fin m → Bool) × Fin m') := ⟨Sum.inl, Sum.inl_injective⟩
  let inrM : (Fin m → Bool) → (Fin m' ↪ Fin m ⊕ ((Fin m → Bool) × Fin m')) :=
    fun b ↦ ⟨fun j ↦ Sum.inr (b, j), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
  let inrU : Fin p ↪ Fin m ⊕ ((Fin m → Bool) × Fin m') :=
    ⟨fun ℓ ↦ Sum.inr (u ℓ).1, fun _ _ h ↦ u.injective (Subtype.ext (Sum.inr.inj h))⟩
  have h2_inl : ∀ b (Tx : Finset (Fin m)) (S : Finset (Fin m')) i,
      Sum.inl i ∈ Tx.map inlM ∪ S.map (inrM b) ↔ i ∈ Tx := fun b Tx S i ↦ by
    rw [mem_union, mem_map, mem_map]
    refine ⟨?_, fun hi ↦ Or.inl ⟨i, hi, rfl⟩⟩
    rintro (⟨i', hi', h⟩ | ⟨_, _, h⟩)
    · exact Sum.inl.inj h ▸ hi'
    · cases h
  have h2_inr : ∀ b (Tx : Finset (Fin m)) (S : Finset (Fin m')) b' j,
      Sum.inr (b', j) ∈ Tx.map inlM ∪ S.map (inrM b) ↔ b' = b ∧ j ∈ S := fun b Tx S b' j ↦ by
    rw [mem_union, mem_map, mem_map]
    refine ⟨?_, fun ⟨hb, hj⟩ ↦ Or.inr ⟨j, hj, by subst hb; rfl⟩⟩
    rintro (⟨_, _, h⟩ | ⟨j', hj', h⟩)
    · cases h
    · rcases Prod.mk.inj (Sum.inr.inj h) with ⟨rfl, rfl⟩; exact ⟨rfl, hj'⟩
  have h3_inl : ∀ (Tx : Finset (Fin m)) (S : Finset (Fin m')) (Tu : Finset (Fin p)) i,
      Sum.inl i ∈ (Tx.map inlM ∪ S.map (inrM b₀)) ∪ Tu.map inrU ↔ i ∈ Tx := fun Tx S Tu i ↦ by
    rw [mem_union, h2_inl, mem_map]
    refine ⟨?_, Or.inl⟩
    rintro (hi | ⟨_, _, h⟩)
    · exact hi
    · cases h
  have h3_b₀ : ∀ (Tx : Finset (Fin m)) (S : Finset (Fin m')) (Tu : Finset (Fin p)) j,
      Sum.inr (b₀, j) ∈ (Tx.map inlM ∪ S.map (inrM b₀)) ∪ Tu.map inrU ↔ j ∈ S := fun Tx S Tu j ↦ by
    rw [mem_union, h2_inr, mem_map]
    refine ⟨?_, fun hj ↦ Or.inl ⟨rfl, hj⟩⟩
    rintro (⟨_, hj⟩ | ⟨ℓ, _, h⟩)
    · exact hj
    · exact ((u ℓ).2 (Prod.mk.inj (Sum.inr.inj h)).1).elim
  have h3_other : ∀ (Tx : Finset (Fin m)) (S : Finset (Fin m')) (Tu : Finset (Fin p))
      (q : NonFirstTargetVar m m'),
      Sum.inr q.1 ∈ (Tx.map inlM ∪ S.map (inrM b₀)) ∪ Tu.map inrU ↔ q ∈ Tu.map u :=
    fun Tx S Tu ⟨⟨b', j⟩, hb'⟩ ↦ by
      rw [mem_union, h2_inr, mem_map, mem_map]
      refine ⟨?_, fun ⟨ℓ, hℓ, h⟩ ↦ Or.inr ⟨ℓ, hℓ, congrArg (Sum.inr ∘ Subtype.val) h⟩⟩
      rintro (⟨hb, _⟩ | ⟨ℓ, hℓ, h⟩)
      · exact (hb' hb).elim
      · exact ⟨ℓ, hℓ, Subtype.ext (Sum.inr.inj h)⟩
  have ht_pos : (0 : ℝ) < t := by positivity
  have ht'_pos : (0 : ℝ) < t' := by positivity
  have h2p_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ p := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) hp
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have h1sub_half : (1 / 2 : ℝ) ≤ 1 - 2 / (2 : ℝ) ^ p := by
    have : 2 / (2 : ℝ) ^ p ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h2p_pos (by norm_num)]; linarith
    linarith
  have h1sub_lt1 : 1 - 2 / (2 : ℝ) ^ p < 1 := by
    have : (0 : ℝ) < 2 / (2 : ℝ) ^ p := by positivity
    linarith
  have hmin_le_mid :
      4 / ((2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ)) ≤
        2 * (1 - 2 / (2 : ℝ) ^ p) / ((t : ℝ) * (t' : ℝ)) := by
    have hnum : 4 / (2 : ℝ) ^ p ≤ 2 * (1 - 2 / (2 : ℝ) ^ p) := by
      have : 2 / (2 : ℝ) ^ p ≤ 1 / 2 := by
        rw [div_le_div_iff₀ h2p_pos (by norm_num)]; linarith
      have : 4 / (2 : ℝ) ^ p = 2 * (2 / (2 : ℝ) ^ p) := by ring
      linarith
    calc 4 / ((2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ))
        = (4 / (2 : ℝ) ^ p) / ((t : ℝ) * (t' : ℝ)) := by rw [div_div, mul_assoc]
      _ ≤ (2 * (1 - 2 / (2 : ℝ) ^ p)) / ((t : ℝ) * (t' : ℝ)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
  have hmid_lt_big :
      2 * (1 - 2 / (2 : ℝ) ^ p) / ((t : ℝ) * (t' : ℝ)) < 2 / ((t : ℝ) * (t' : ℝ)) :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  -- Coefficients of the explicit basis elements B_b and B_x
  have habs_yb₀ : ∀ j : Fin m',
      |boolFourierCoeff f {Sum.inr (b₀, j)}| =
        if j = i₀ then 2 * (1 - 2 / (2 : ℝ) ^ p) / ((t : ℝ) * (t' : ℝ))
        else 2 / ((t : ℝ) * (t' : ℝ)) := by
    intro j
    have hfc := fourierCoeff_modifiedAd hm' hp1 u {Sum.inr (b₀, j)}
    dsimp only at hfc; rw [htc, ht'c] at hfc
    change boolFourierCoeff f {Sum.inr (b₀, j)} = _ at hfc
    have hW1 : (univ.filter fun k ↦ Sum.inr (b₀, k) ∈
        ({Sum.inr (b₀, j)} : Finset (Fin m ⊕ ((Fin m → Bool) × Fin m')))) = {j} := by
      ext k; simp
    have hWo : (univ.filter fun q : NonFirstTargetVar m m' ↦ Sum.inr q.1 ∈
        ({Sum.inr (b₀, j)} : Finset (Fin m ⊕ ((Fin m → Bool) × Fin m')))) = ∅ := by
      ext ⟨⟨b, k⟩, hb⟩
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Sum.inr.injEq, Prod.mk.injEq,
        notMem_empty, iff_false, not_and]
      exact fun h _ ↦ hb h
    rw [hfc, hW1, hWo]
    have hj_ne : ({j} : Finset (Fin m')) ≠ ∅ := singleton_ne_empty _
    rw [ite_eq_right (fun h ↦ hj_ne h.1), ite_eq_right hj_ne]
    by_cases hji : j = i₀
    · rw [hji, ite_eq_left rfl, ite_eq_right (not_not.2 (mem_singleton_self i₀)), ite_eq_left rfl,
        abs_div, abs_mul, abs_mul, abs_neg_one_pow,
        abs_of_pos (by linarith : 0 < 1 - 2 / (2 : ℝ) ^ p), abs_of_pos (mul_pos ht_pos ht'_pos)]
      norm_num
    · have hni : i₀ ∉ ({j} : Finset (Fin m')) := by simp [Ne.symm hji]
      rw [ite_eq_right hji, ite_eq_left hni, ite_eq_left rfl, abs_div, abs_mul, abs_neg_one_pow,
        abs_of_pos (mul_pos ht_pos ht'_pos)]
      norm_num
  have habs_other_block : ∀ (b : Fin m → Bool), b ≠ b₀ → ∀ (S : Finset (Fin m')), S ≠ ∅ →
      ∀ (Tx : Finset (Fin m)),
      |boolFourierCoeff f (Tx.map inlM ∪ S.map (inrM b))| = 2 / ((t : ℝ) * (t' : ℝ)) := by
    intro b hb S hS Tx
    set W := Tx.map inlM ∪ S.map (inrM b)
    have hfc := fourierCoeff_modifiedAd hm' hp1 u W
    dsimp only at hfc; rw [htc, ht'c] at hfc
    change boolFourierCoeff f W = _ at hfc
    have hW1 : (univ.filter fun k ↦ Sum.inr (b₀, k) ∈ W) = ∅ := by
      ext k; simp [W, h2_inr, hb.symm]
    obtain ⟨j₁, hj₁⟩ := nonempty_iff_ne_empty.2 hS
    have hWo_ne : (univ.filter fun q : NonFirstTargetVar m m' ↦ Sum.inr q.1 ∈ W) ≠ ∅ :=
      nonempty_iff_ne_empty.1 ⟨⟨(b, j₁), hb⟩,
        mem_filter.2 ⟨mem_univ _, (h2_inr b Tx S b j₁).2 ⟨rfl, hj₁⟩⟩⟩
    have hWb : ∀ b', (univ.filter fun k ↦ Sum.inr (b', k) ∈ W) = if b' = b then S else ∅ := by
      intro b'; ext k
      simp only [mem_filter, mem_univ, true_and, W, h2_inr]
      by_cases h : b' = b <;> simp [h]
    rw [hfc, hW1, ite_eq_right (fun h ↦ hWo_ne h.2), ite_eq_left rfl, sum_eq_single b]
    · have hcond : (univ.filter fun k ↦ Sum.inr (b, k) ∈ W) ≠ ∅ ∧
          ∀ b' ∈ univ.erase b₀, b' ≠ b → (univ.filter fun k ↦ Sum.inr (b', k) ∈ W) = ∅ :=
        ⟨by rw [hWb b, ite_eq_left rfl]; exact hS,
          fun b' _ hb' ↦ by rw [hWb b', ite_eq_right hb']⟩
      rw [ite_eq_left hcond, abs_div, abs_mul, abs_mul, abs_neg_one_pow, abs_chi,
        abs_of_pos (mul_pos ht_pos ht'_pos)]
      norm_num
    · intro b' _ hb'
      refine ite_eq_right fun h ↦ h.1 ?_
      rw [hWb b', ite_eq_right hb']
    · intro hnot; exact (hnot (mem_erase.2 ⟨hb, mem_univ _⟩)).elim
  have habs_u_term : ∀ (S : Finset (Fin m')), i₀ ∈ S → ∀ (Tu : Finset (Fin p)), Tu ≠ ∅ →
      ∀ (Tx : Finset (Fin m)),
      |boolFourierCoeff f ((Tx.map inlM ∪ S.map (inrM b₀)) ∪ Tu.map inrU)| =
        4 / ((2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ)) := by
    intro S hi₀ Tu hTu Tx
    set W := (Tx.map inlM ∪ S.map (inrM b₀)) ∪ Tu.map inrU
    have hfc := fourierCoeff_modifiedAd hm' hp1 u W
    dsimp only at hfc; rw [htc, ht'c] at hfc
    change boolFourierCoeff f W = _ at hfc
    have hW1 : (univ.filter fun k ↦ Sum.inr (b₀, k) ∈ W) = S := by
      ext k; simp only [mem_filter, mem_univ, true_and]; exact h3_b₀ Tx S Tu k
    have hWo : (univ.filter fun q : NonFirstTargetVar m m' ↦ Sum.inr q.1 ∈ W) = Tu.map u := by
      ext q; simp only [mem_filter, mem_univ, true_and]; exact h3_other Tx S Tu q
    have hWu : (univ.filter fun ℓ ↦ u ℓ ∈ Tu.map u) = Tu := by ext ℓ; simp
    have hS_ne : S ≠ ∅ := nonempty_iff_ne_empty.1 ⟨i₀, hi₀⟩
    have hWo_ne : Tu.map u ≠ ∅ := by simp [hTu]
    rw [hfc, hW1, hWo, hWu, ite_eq_right (fun h ↦ hS_ne h.1), ite_eq_right hS_ne,
      ite_eq_right (not_not.2 hi₀), ite_eq_right hWo_ne, ite_eq_left rfl, abs_div, abs_mul,
      abs_neg_one_pow, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ))]
    norm_num
  -- 1. Rank AND threshold achievement at v = t * t' / (2 * (1 - 2 / 2^p))
  let v_rk : ℝ := (t : ℝ) * (t' : ℝ) / (2 * (1 - 2 / (2 : ℝ) ^ p))
  have hv_rk_pos : 0 < v_rk := div_pos (mul_pos ht_pos ht'_pos) (by linarith)
  have h1_div_vrk : 1 / v_rk = 2 * (1 - 2 / (2 : ℝ) ^ p) / ((t : ℝ) * (t' : ℝ)) :=
    one_div_div _ _
  have hls_vrk_top :
      paritySpan (largeSpectrum f v_rk : Set (Finset (Fin m ⊕ ((Fin m → Bool) × Fin m')))) = ⊤ := by
    rw [eq_top_iff]
    intro vec _
    have hmem_yb : ∀ (b : Fin m → Bool) (j : Fin m'),
        ({Sum.inr (b, j)} : Finset (Fin m ⊕ ((Fin m → Bool) × Fin m'))) ∈
          largeSpectrum f v_rk := by
      intro b j
      rw [mem_largeSpectrum, h1_div_vrk]
      by_cases hb : b = b₀
      · subst hb
        rw [habs_yb₀ j]
        split_ifs
        · exact le_rfl
        · exact hmid_lt_big.le
      · have h := habs_other_block b hb {j} (singleton_ne_empty _) ∅
        have hset : (∅ : Finset (Fin m)).map inlM ∪ ({j} : Finset (Fin m')).map (inrM b) =
            {Sum.inr (b, j)} := by
          ext (i | ⟨b', j'⟩)
          · rw [h2_inl]; simp
          · rw [h2_inr]; simp
        rw [hset] at h; rw [h]; exact hmid_lt_big.le
    have hunit : ∀ z : Fin m ⊕ ((Fin m → Bool) × Fin m'),
        parityVec {z} ∈
          paritySpan (largeSpectrum f v_rk :
            Set (Finset (Fin m ⊕ ((Fin m → Bool) × Fin m')))) := by
      rintro (i | ⟨b, j⟩)
      · let Wxi := ({i} : Finset (Fin m)).map inlM ∪ ({i₀} : Finset (Fin m')).map (inrM b₁)
        have hWxi : Wxi ∈ largeSpectrum f v_rk := by
          rw [mem_largeSpectrum, h1_div_vrk,
            habs_other_block b₁ hb₁_ne {i₀} (singleton_ne_empty _) {i}]
          exact hmid_lt_big.le
        have h1 : parityVec Wxi ∈
            paritySpan (largeSpectrum f v_rk :
              Set (Finset (Fin m ⊕ ((Fin m → Bool) × Fin m')))) :=
          Submodule.subset_span ⟨Wxi, hWxi, rfl⟩
        have h2 :
            parityVec ({Sum.inr (b₁, i₀)} : Finset (Fin m ⊕ ((Fin m → Bool) × Fin m'))) ∈
              paritySpan (largeSpectrum f v_rk :
                Set (Finset (Fin m ⊕ ((Fin m → Bool) × Fin m')))) :=
          Submodule.subset_span ⟨_, hmem_yb b₁ i₀, rfl⟩
        have hadd : parityVec Wxi + parityVec ({Sum.inr (b₁, i₀)} : Finset _) =
            parityVec {Sum.inl i} := by
          ext (i' | ⟨b', j'⟩)
          · simp only [Pi.add_apply, parityVec_apply, Wxi, h2_inl, mem_singleton, reduceCtorEq,
              ↓reduceIte, Sum.inl.injEq, add_zero]
          · simp only [Pi.add_apply, parityVec_apply, Wxi, h2_inr, mem_singleton, Sum.inr.injEq,
              Prod.mk.injEq, reduceCtorEq, ↓reduceIte]
            by_cases h : b' = b₁ ∧ j' = i₀
            · simp [h, CharTwo.add_self_eq_zero]
            · simp [h]
        rw [← hadd]; exact Submodule.add_mem _ h1 h2
      · exact Submodule.subset_span ⟨_, hmem_yb b j, rfl⟩
    rw [← sum_smul_parityVec_singleton vec]
    exact Submodule.sum_mem _ fun z _ ↦ Submodule.smul_mem _ (vec z) (hunit z)
  have hcard_idx : Fintype.card (Fin m ⊕ ((Fin m → Bool) × Fin m')) = t * m' + m := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_fin]
    change m + t * m' = t * m' + m; omega
  have hdim_vrk : parityDim (largeSpectrum f v_rk) = t * m' + m := by
    change Module.finrank (ZMod 2)
      (paritySpan (largeSpectrum f v_rk : Set (Finset (Fin m ⊕ ((Fin m → Bool) × Fin m'))))) = _
    rw [hls_vrk_top, finrank_top, Module.finrank_pi, hcard_idx]
  have hrank : rank f = t * m' + m := by
    have hsupp_top :
        paritySpan (supp f : Set (Finset (Fin m ⊕ ((Fin m → Bool) × Fin m')))) = ⊤ :=
      eq_top_iff.2 (hls_vrk_top.ge.trans
        (Submodule.span_mono
          (Set.image_mono (Finset.coe_subset.2 (largeSpectrum_subset_boolSupport hv_rk_pos)))))
    change Module.finrank (ZMod 2)
      (paritySpan (supp f : Set (Finset (Fin m ⊕ ((Fin m → Bool) × Fin m'))))) = _
    rw [hsupp_top, finrank_top, Module.finrank_pi, hcard_idx]
  -- 2. Max-supp-entropy: k'(f) = 2^p * t * t' / 4
  have hk' : maxSuppEntropy f = (2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ) / 4 := by
    rw [maxSuppEntropy_eq_iff (by positivity), one_div_div]
    let ℓ₀ : Fin p := ⟨0, hp1⟩
    let Wmin := ((∅ : Finset (Fin m)).map inlM ∪ ({i₀} : Finset (Fin m')).map (inrM b₀)) ∪
      ({ℓ₀} : Finset (Fin p)).map inrU
    have hWmin_abs : |boolFourierCoeff f Wmin| = 4 / ((2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ)) :=
      habs_u_term {i₀} (mem_singleton_self _) {ℓ₀} (singleton_ne_empty _) ∅
    have hWmin_supp : Wmin ∈ supp f := by
      rw [mem_boolSupport, ← abs_pos, hWmin_abs]; positivity
    refine ⟨fun W hW ↦ ?_, Wmin, hWmin_supp, hWmin_abs⟩
    have hnz : boolFourierCoeff f W ≠ 0 := mem_boolSupport.1 hW
    have hfc := fourierCoeff_modifiedAd hm' hp1 u W
    dsimp only at hfc; rw [htc, ht'c] at hfc
    change boolFourierCoeff f W = _ at hfc
    rw [hfc] at hnz ⊢
    let W₁ := univ.filter fun j ↦ Sum.inr (b₀, j) ∈ W
    let Wo : Finset (NonFirstTargetVar m m') := univ.filter fun q ↦ Sum.inr q.1 ∈ W
    let Wu : Finset (Fin p) := univ.filter fun ℓ ↦ u ℓ ∈ Wo
    by_cases hW1 : W₁ = ∅
    · by_cases hWo : Wo = ∅
      · rw [ite_eq_left ⟨hW1, hWo⟩] at hnz ⊢
        by_cases hWx : (univ.filter fun i ↦ Sum.inl i ∈ W) = ∅
        · rw [ite_eq_left hWx] at hnz ⊢
          have ht'_ge4 : (4 : ℝ) ≤ (t' : ℝ) := by
            rcases eq_or_lt_of_le hm' with h1' | h2'
            · exfalso; apply hnz; rw [← ht'c, ← h1']; norm_num
            · calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
                _ ≤ (2 : ℝ) ^ m' := pow_le_pow_right₀ (by norm_num) h2'
                _ = (t' : ℝ) := ht'c
          have h2le : 2 / (t' : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ ht'_pos (by norm_num)]; linarith
          rw [abs_of_pos (by linarith)]
          have hbig_le : 2 / ((t : ℝ) * (t' : ℝ)) ≤ 1 / 2 := by
            have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by
              calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
                _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
                _ = (t : ℝ) := htc
            rw [div_le_div_iff₀ (mul_pos ht_pos ht'_pos) (by norm_num)]; nlinarith
          linarith [hmin_le_mid, hmid_lt_big]
        · rw [ite_eq_right hWx] at hnz; exact absurd rfl hnz
      · rw [ite_eq_right (fun h ↦ hWo h.2), ite_eq_left hW1] at hnz ⊢
        obtain ⟨b, hb_mem, hb_nz⟩ := exists_ne_zero_of_sum_ne_zero hnz
        have hcond : (univ.filter fun j ↦ Sum.inr (b, j) ∈ W) ≠ ∅ ∧
            ∀ b' ∈ univ.erase b₀, b' ≠ b → (univ.filter fun j ↦ Sum.inr (b', j) ∈ W) = ∅ := by
          by_contra hc; rw [ite_eq_right hc] at hb_nz; exact hb_nz rfl
        rw [sum_eq_single b]
        · rw [ite_eq_left hcond, abs_div, abs_mul, abs_mul, abs_neg_one_pow, abs_chi,
            abs_of_pos (mul_pos ht_pos ht'_pos)]
          norm_num
          exact hmin_le_mid.trans hmid_lt_big.le
        · intro b' hb' hne; exact ite_eq_right fun h ↦ h.1 (hcond.2 b' hb' hne)
        · intro hnot; exact (hnot hb_mem).elim
    · rw [ite_eq_right (fun h ↦ hW1 h.1), ite_eq_right hW1] at hnz ⊢
      by_cases hi₀ : i₀ ∈ W₁
      · rw [ite_eq_right (not_not.2 hi₀)] at hnz ⊢
        by_cases hWo : Wo = ∅
        · rw [ite_eq_left hWo, abs_div, abs_mul, abs_mul, abs_neg_one_pow,
            abs_of_pos (by linarith : 0 < 1 - 2 / (2 : ℝ) ^ p),
            abs_of_pos (mul_pos ht_pos ht'_pos)]
          norm_num; exact hmin_le_mid
        · rw [ite_eq_right hWo] at hnz ⊢
          by_cases heq : Wo = Wu.map u
          · rw [ite_eq_left heq, abs_div, abs_mul, abs_neg_one_pow,
              abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ))]
            norm_num
          · rw [ite_eq_right heq] at hnz; exact absurd rfl hnz
      · rw [ite_eq_left hi₀] at hnz ⊢
        by_cases hWo : Wo = ∅
        · rw [ite_eq_left hWo, abs_div, abs_mul, abs_neg_one_pow,
            abs_of_pos (mul_pos ht_pos ht'_pos)]
          norm_num; exact hmin_le_mid.trans hmid_lt_big.le
        · rw [ite_eq_right hWo] at hnz; exact absurd rfl hnz
  -- 3. Max-rank-entropy: k''(f) = v_rk ∈ [t * t' / 2, t * t']
  have hk''_eq : maxRankEntropy f = v_rk := by
    refine maxRankEntropy_eq_of_bounds hv_rk_pos (hdim_vrk.trans hrank.symm) fun θ hθ hlt ↦ ?_
    have hno : ∀ W ∈ largeSpectrum f θ, Sum.inr (b₀, i₀) ∉ W := by
      intro W hW hmem
      have hls := mem_largeSpectrum.1 hW
      have hfc := fourierCoeff_modifiedAd hm' hp1 u W
      dsimp only at hfc; rw [htc, ht'c] at hfc
      change boolFourierCoeff f W = _ at hfc
      have hi₀_in : i₀ ∈ (univ.filter fun j ↦ Sum.inr (b₀, j) ∈ W) := by simp [hmem]
      have hW1_ne : (univ.filter fun j ↦ Sum.inr (b₀, j) ∈ W) ≠ ∅ :=
        nonempty_iff_ne_empty.1 ⟨i₀, hi₀_in⟩
      have habs_le : |boolFourierCoeff f W| ≤ 1 / v_rk := by
        rw [hfc, h1_div_vrk, ite_eq_right (fun h ↦ hW1_ne h.1), ite_eq_right hW1_ne,
          ite_eq_right (not_not.2 hi₀_in)]
        split_ifs
        · rw [abs_div, abs_mul, abs_mul, abs_neg_one_pow,
            abs_of_pos (by linarith : 0 < 1 - 2 / (2 : ℝ) ^ p), abs_of_pos (mul_pos ht_pos ht'_pos)]
          norm_num
        · rw [abs_div, abs_mul, abs_neg_one_pow,
            abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ))]
          norm_num
          exact hmin_le_mid
        · rw [abs_zero]; positivity
      have hstrict : 1 / v_rk < 1 / θ := one_div_lt_one_div_of_lt hθ hlt
      linarith
    let hyp : Submodule (ZMod 2) ((Fin m ⊕ ((Fin m → Bool) × Fin m')) → ZMod 2) :=
      LinearMap.ker (LinearMap.proj (R := ZMod 2) (Sum.inr (b₀, i₀)))
    have hle : paritySpan (largeSpectrum f θ : Set _) ≤ hyp := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨W, hW, rfl⟩
      change parityVec W (Sum.inr (b₀, i₀)) = 0
      exact parityVec_of_notMem (hno W hW)
    have hlt_top : hyp < ⊤ := by
      rw [lt_top_iff_ne_top]; intro htop
      have : parityVec ({Sum.inr (b₀, i₀)} : Finset _) ∈ hyp := htop ▸ Submodule.mem_top
      change parityVec ({Sum.inr (b₀, i₀)} : Finset _) (Sum.inr (b₀, i₀)) = 0 at this
      rw [parityVec_of_mem (mem_singleton_self _)] at this
      exact one_ne_zero this
    calc parityDim (largeSpectrum f θ)
        ≤ Module.finrank (ZMod 2) hyp := Submodule.finrank_mono hle
      _ < Module.finrank (ZMod 2)
            (⊤ : Submodule (ZMod 2) ((Fin m ⊕ ((Fin m → Bool) × Fin m')) → ZMod 2)) :=
          Submodule.finrank_lt_finrank_of_lt hlt_top
      _ = t * m' + m := by rw [finrank_top, Module.finrank_pi, hcard_idx]
      _ = rank f := hrank.symm
  have hk''_bounds :
      (1 / 2 : ℝ) * ((t : ℝ) * (t' : ℝ)) ≤ maxRankEntropy f ∧
      maxRankEntropy f ≤ (t : ℝ) * (t' : ℝ) := by
    rw [hk''_eq]
    refine ⟨?_, ?_⟩
    · calc (1 / 2 : ℝ) * ((t : ℝ) * (t' : ℝ))
          = (t : ℝ) * (t' : ℝ) / 2 := by ring
        _ ≤ (t : ℝ) * (t' : ℝ) / (2 * (1 - 2 / (2 : ℝ) ^ p)) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    · calc (t : ℝ) * (t' : ℝ) / (2 * (1 - 2 / (2 : ℝ) ^ p))
          ≤ (t : ℝ) * (t' : ℝ) / (2 * (1 / 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        _ = (t : ℝ) * (t' : ℝ) := by ring
  -- 4. Sparsity bounds: (1/4)(2^p t t' + t^2 t') ≤ k(f) ≤ 2^p t t' + t^2 t'
  have hsp_bounds :
      (1 / 4 : ℝ) * ((2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ) + (t : ℝ) ^ 2 * (t' : ℝ)) ≤
        (sparsity f : ℝ) ∧
      (sparsity f : ℝ) ≤ (2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ) + (t : ℝ) ^ 2 * (t' : ℝ) :=
    sparsity_modifiedAd_bounds hm hm' hp u h2_inl h2_inr h3_inl h3_b₀ h3_other
      habs_other_block habs_u_term
  -- 5. Weight: δ(f) = 1 / t'
  have hwt : weight f = 1 / (t' : ℝ) := by
    have h0 := fourierCoeff_empty_eq_one_sub_two_weight f
    change boolFourierCoeff f ∅ = 1 - 2 * weight f at h0
    have hf0 := fourierCoeff_modifiedAd hm' hp1 u ∅
    dsimp only at hf0; rw [ht'c] at hf0
    rw [ite_eq_left ⟨by ext j; simp, by ext q; simp⟩, ite_eq_left (by ext i; simp)] at hf0
    change boolFourierCoeff f ∅ = 1 - 2 / (t' : ℝ) at hf0
    have h2w : 2 * weight f = 2 / (t' : ℝ) := by linarith
    calc weight f = (2 * weight f) / 2 := by ring
      _ = (2 / (t' : ℝ)) / 2 := by rw [h2w]
      _ = 1 / (t' : ℝ) := by ring
  exact ⟨hrank, hsp_bounds, hk', hk''_bounds, hwt⟩

/-- Claim `claim:fnproperties` (`main.tex:1622`, Table 2): summary of all five Fourier parameters
(`r`, `k`, `k'`, `k''`, `δ`) across all four constructed Boolean function families `AD_{t, t'}`,
`AD_{t, t', a}`, `AAB_{t, t', ℓ}`, and `mAD_{t, t', p}`, with explicit universal constant factors
(including the exact `k'(mAD_{t, t', p}) = 2^p t t' / 4` bound in row 4). -/
public theorem constructed_functions_summary :
    -- Row 1: AD_{t, t'} (t = 2^m ≥ 2, t' = 2^{m'} > 4)
    (∀ {m m' : ℕ}, 1 ≤ m → 3 ≤ m' →
      let t : ℕ := 2 ^ m; let t' : ℕ := 2 ^ m'; let f := adAnd m m'
      (t * m' ≤ rank f ∧ rank f ≤ 2 * (t * m')) ∧
      ((1 / 2 : ℝ) * ((t : ℝ) ^ 2 * (t' : ℝ)) ≤ sparsity f ∧
        (sparsity f : ℝ) ≤ (t : ℝ) ^ 2 * (t' : ℝ)) ∧
      maxSuppEntropy f = (1 / 2 : ℝ) * ((t : ℝ) * (t' : ℝ)) ∧
      maxRankEntropy f = (1 / 2 : ℝ) * ((t : ℝ) * (t' : ℝ)) ∧
      weight f = 1 / (t' : ℝ)) ∧
    -- Row 2: AD_{t, t', a} (t = 2^m ≥ 2, t' = 2^{m'} ≥ 2, a = 2^{ma} ≥ 2 t')
    (∀ {m m' ma : ℕ}, 1 ≤ m → 1 ≤ m' → m' + 1 ≤ ma →
      let t : ℕ := 2 ^ m; let t' : ℕ := 2 ^ m'; let a : ℕ := 2 ^ ma; let f := adHugeAnd m m' ma
      ((1 / 2 : ℝ) * ((t : ℝ) * (m' : ℝ) + (ma : ℝ)) ≤ rank f ∧
        (rank f : ℝ) ≤ 2 * ((t : ℝ) * (m' : ℝ) + (ma : ℝ))) ∧
      ((1 / 4 : ℝ) * ((t : ℝ) ^ 2 * (t' : ℝ) + (t : ℝ) * (a : ℝ)) ≤ sparsity f ∧
        (sparsity f : ℝ) ≤ (t : ℝ) ^ 2 * (t' : ℝ) + (t : ℝ) * (a : ℝ)) ∧
      maxSuppEntropy f = (1 / 2 : ℝ) * ((a : ℝ) * (t : ℝ)) ∧
      maxRankEntropy f = (1 / 2 : ℝ) * ((a : ℝ) * (t : ℝ)) ∧
      weight f = 1 / (t' : ℝ) + 1 / ((a : ℝ) * (t : ℝ)) - 1 / ((t : ℝ) * (t' : ℝ))) ∧
    -- Row 3: AAB_{t, t', ℓ} (t = 2^m ≥ 2, t' = 2^{m'} > 3, ℓ = 2^{mℓ} ≥ 2, B bent)
    (∀ {m m' mℓ : ℕ}, 1 ≤ m → 2 ≤ m' → 1 ≤ mℓ →
      ∀ {B : (Fin mℓ → Bool) → Bool}, IsBentFunction B →
      let t : ℕ := 2 ^ m; let t' : ℕ := 2 ^ m'; let ℓ : ℕ := 2 ^ mℓ
      let f := adAndOfBent m m' mℓ B
      (t * (m' + mℓ) ≤ rank f ∧ rank f ≤ 2 * (t * (m' + mℓ))) ∧
      ((1 / 2 : ℝ) * ((t : ℝ) ^ 2 * (t' : ℝ) * (ℓ : ℝ)) ≤ sparsity f ∧
        (sparsity f : ℝ) ≤ (t : ℝ) ^ 2 * (t' : ℝ) * (ℓ : ℝ)) ∧
      maxSuppEntropy f = (1 / 2 : ℝ) * ((t : ℝ) * (t' : ℝ) * Real.sqrt (ℓ : ℝ)) ∧
      maxRankEntropy f = (1 / 2 : ℝ) * ((t : ℝ) * (t' : ℝ) * Real.sqrt (ℓ : ℝ)) ∧
      weight f = 1 / (t' : ℝ)) ∧
    -- Row 4: mAD_{t, t', p} (t = 2^m ≥ 2, t' = 2^{m'} ≥ 2, 2 ≤ p ≤ (t - 1) m')
    (∀ {m m' p : ℕ}, 1 ≤ m → 1 ≤ m' → 2 ≤ p →
      ∀ (u : Fin p ↪ NonFirstTargetVar m m'),
      let t : ℕ := 2 ^ m; let t' : ℕ := 2 ^ m'; let f := modifiedAd m m' p u
      (t * m' ≤ rank f ∧ rank f ≤ 2 * (t * m')) ∧
      ((1 / 4 : ℝ) * ((2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ) + (t : ℝ) ^ 2 * (t' : ℝ)) ≤
          sparsity f ∧
        (sparsity f : ℝ) ≤ (2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ) + (t : ℝ) ^ 2 * (t' : ℝ)) ∧
      maxSuppEntropy f = (1 / 4 : ℝ) * ((2 : ℝ) ^ p * (t : ℝ) * (t' : ℝ)) ∧
      ((1 / 2 : ℝ) * ((t : ℝ) * (t' : ℝ)) ≤ maxRankEntropy f ∧
        maxRankEntropy f ≤ (t : ℝ) * (t' : ℝ)) ∧
      weight f = 1 / (t' : ℝ)) := by
  have hm_lt : ∀ m : ℕ, m ≤ 2 ^ m := fun m ↦ (Nat.lt_two_pow_self (n := m)).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m m' hm hm' t t' f
    obtain ⟨hr, hk, hk', hk'', hδ⟩ := properties_of_adAnd hm hm'
    have hm_le : m ≤ t * m' := (hm_lt m).trans (Nat.le_mul_of_pos_right t (by omega : 0 < m'))
    have ht_ge2 : 2 ≤ t := Nat.pow_le_pow_right (n := 2) (by omega) (i := 1) hm
    have ht'_ge8 : 8 ≤ t' := Nat.pow_le_pow_right (n := 2) (by omega) (i := 3) hm'
    have ht_r : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge2
    have ht'_r : (8 : ℝ) ≤ (t' : ℝ) := by exact_mod_cast ht'_ge8
    have hk_r : (sparsity f : ℝ) = 1 + (t : ℝ) ^ 2 * ((t' : ℝ) - 1) := by
      change sparsity f = 1 + t ^ 2 * (t' - 1) at hk
      rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
    change rank f = t * m' + m at hr
    exact ⟨⟨by omega, by omega⟩, ⟨by nlinarith, by nlinarith⟩,
      by linarith, by linarith, hδ⟩
  · intro m m' ma hm hm' hma t t' a f
    obtain ⟨hr, hk, hk', hk'', hδ⟩ := properties_of_adHugeAnd hm hm' hma
    have hm_le : m ≤ t * m' := (hm_lt m).trans (Nat.le_mul_of_pos_right t (by omega : 0 < m'))
    have ht_ge2 : 2 ≤ t := Nat.pow_le_pow_right (n := 2) (by omega) (i := 1) hm
    have ht'_ge2 : 2 ≤ t' := Nat.pow_le_pow_right (n := 2) (by omega) (i := 1) hm'
    have ht_r : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge2
    have ht'_r : (2 : ℝ) ≤ (t' : ℝ) := by exact_mod_cast ht'_ge2
    have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
    have hr_r : (rank f : ℝ) = ((t : ℝ) - 1) * (m' : ℝ) + (ma : ℝ) + (m : ℝ) := by
      change rank f = (t - 1) * m' + ma + m at hr
      rw [hr, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hm_r : (m : ℝ) ≤ (t : ℝ) * (m' : ℝ) := by exact_mod_cast hm_le
    have hm'_r : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'
    have hma_r : (2 : ℝ) ≤ (ma : ℝ) := by exact_mod_cast (show 2 ≤ ma by omega)
    have hk_r : (sparsity f : ℝ) =
        ((t : ℝ) - 1) * ((t' : ℝ) - 1) * (t : ℝ) + (t : ℝ) * (a : ℝ) := by
      change sparsity f = (t - 1) * (t' - 1) * t + t * a at hk
      rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨?_, by nlinarith⟩, by linarith, by linarith, hδ⟩
    have h1 : ((t : ℝ) / 2) * ((t' : ℝ) / 2) ≤ ((t : ℝ) - 1) * ((t' : ℝ) - 1) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ (t : ℝ))
    have hta : (0 : ℝ) ≤ (t : ℝ) * (a : ℝ) := by positivity
    linarith
  · intro m m' mℓ hm hm' hmℓ B hB t t' ℓ f
    obtain ⟨hr, hk, hk', hk'', hδ⟩ := properties_of_adAndOfBent hm hm' hmℓ hB
    have hm_le : m ≤ t * (m' + mℓ) :=
      (hm_lt m).trans (Nat.le_mul_of_pos_right t (by omega : 0 < m' + mℓ))
    have ht_ge2 : 2 ≤ t := Nat.pow_le_pow_right (n := 2) (by omega) (i := 1) hm
    have ht'_ge4 : 4 ≤ t' := Nat.pow_le_pow_right (n := 2) (by omega) (i := 2) hm'
    have hℓ_ge2 : 2 ≤ ℓ := Nat.pow_le_pow_right (n := 2) (by omega) (i := 1) hmℓ
    have heven : 2 ∣ t' := dvd_pow_self 2 (by omega)
    have hdiv_r : (((ℓ + 1) * t' / 2 : ℕ) : ℝ) = ((ℓ : ℝ) + 1) * (t' : ℝ) / 2 := by
      rcases heven with ⟨q, hq⟩
      have hq_eq : (ℓ + 1) * (2 * q) / 2 = (ℓ + 1) * q := by
        rw [show (ℓ + 1) * (2 * q) = 2 * ((ℓ + 1) * q) by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
      rw [hq, hq_eq]
      push_cast; ring
    have hdiv_ge1 : 1 ≤ (ℓ + 1) * t' / 2 := by
      have : 2 ≤ (ℓ + 1) * t' := by nlinarith
      omega
    have hk_r : (sparsity f : ℝ) = 1 + (t : ℝ) ^ 2 * (((ℓ : ℝ) + 1) * (t' : ℝ) / 2 - 1) := by
      rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hdiv_ge1, hdiv_r,
        Nat.cast_one]
    have ht_r : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge2
    have ht'_r : (4 : ℝ) ≤ (t' : ℝ) := by exact_mod_cast ht'_ge4
    have hℓ_r : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge2
    have hsp_lb : (1 / 2 : ℝ) * ((t : ℝ) ^ 2 * (t' : ℝ) * (ℓ : ℝ)) ≤ sparsity f := by
      have hmid : (ℓ : ℝ) * (t' : ℝ) / 2 ≤ ((ℓ : ℝ) + 1) * (t' : ℝ) / 2 - 1 := by linarith
      have := mul_le_mul_of_nonneg_left hmid (sq_nonneg (t : ℝ))
      linarith
    have hsp_ub : (sparsity f : ℝ) ≤ (t : ℝ) ^ 2 * (t' : ℝ) * (ℓ : ℝ) := by
      have h1 : (t' : ℝ) / 2 ≤ ((ℓ : ℝ) / 2) * (t' : ℝ) - 1 := by nlinarith
      have hmid : ((ℓ : ℝ) + 1) * (t' : ℝ) / 2 - 1 ≤ (t' : ℝ) * (ℓ : ℝ) - 1 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left hmid (sq_nonneg (t : ℝ))
      have ht2 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
      linarith
    change rank f = t * (m' + mℓ) + m at hr
    exact ⟨⟨by omega, by omega⟩, ⟨hsp_lb, hsp_ub⟩, by linarith, by linarith, hδ⟩
  · intro m m' p hm hm' hp u t t' f
    obtain ⟨hr, hk, hk', hk'', hδ⟩ := properties_of_modifiedAd hm hm' hp u
    have hm_le : m ≤ t * m' := (hm_lt m).trans (Nat.le_mul_of_pos_right t (by omega : 0 < m'))
    change rank f = t * m' + m at hr
    exact ⟨⟨by omega, by omega⟩, hk, by linarith, hk'', hδ⟩

end PropertiesOfModifiedAd

end Papers.arxiv_2012_02335
