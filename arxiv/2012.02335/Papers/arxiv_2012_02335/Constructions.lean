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

public import Papers.arxiv_2012_02335.Preliminaries

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructed Boolean Functions and Their Fourier Parameters (`arXiv:2012.02335`, §6.1–6.2)

This module formalizes Section 6.1 (`subsec:defining some functions`) and Section 6.2
(`subsec:proofofclaimfnproperties`) of Sourav Chakraborty, Nikhil S. Mande, Rajat Mittal,
Tulasimohan Molli, Manaswi Paraashar, and Swagato Sanyal, *"Tight Chang's-lemma-type bounds for
Boolean functions"* (`arXiv:2012.02335`), under standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2012.02335`)

* `defi:ADtt'` (`main.tex:1539`) — `adAnd`
* `defi:ADtt'a` (`main.tex:1549`) — `adHugeAnd`
* `defi:AB` (`main.tex:1567`) — `andOfBent`
* `defi:AAB` (`main.tex:1575`) — `adAndOfBent`
* `defi:mAND` (`main.tex:1587`) — `modifiedAnd`
* `defi:mAD` (`main.tex:1599`) — `modifiedAd`
* `claim:fnproperties` (`main.tex:1622`) — `constructed_functions_summary`
* `lem:properties of composition of addressing and g` (`main.tex:1657`) — `composition_lemma`
* `claim:properties of ADtt'` (`main.tex:1682`) — `properties_of_adAnd`
* `claim:properties of AND of Bent` (`main.tex:1702`) — `properties_of_andOfBent`
  (plus counterexample witness `andOfBent_sparsity_ne_literal` for the minor `+ 1` display typo at
  `main.tex:1707` vs. `main.tex:1932`)
* `claim:properties of AAB` (`main.tex:1716`) — `properties_of_adAndOfBent`
  (plus counterexample witness `adAndOfBent_sparsity_ne_literal` for `main.tex:1721`)
* `claim:properties of ADtt'a` (`main.tex:1736`) — `properties_of_adHugeAnd`
* `claim:mAND Fourier expansion` (`main.tex:2189`) — `fourierCoeff_modifiedAnd`
  (plus counterexample witness `modifiedAnd_fourierCoeff_sign_counterexample` for the sign shift at
  `main.tex:2196–2198`)
* `claim:properties of mAD` (`main.tex:1753`) — `properties_of_modifiedAd`
-/

public section

namespace Papers.arxiv_2012_02335

open Cslib Cslib.BitString Finset PaperLib PaperLib.BooleanFunction
open scoped BigOperators

section Definitions

/-- The all-`+1` addressing assignment `1^m ∈ {-1, 1}^m` (encoded by `false`, since
`signVal false = 1`). -/
@[expose]
public def allPlus (m : ℕ) : Fin m → Bool :=
  fun _ ↦ false

@[simp]
public theorem allPlus_apply (m : ℕ) (i : Fin m) : allPlus m i = false :=
  rfl

/-- `AND`-Target-Addressing function `AD_{t, t'} = AD_t ∘_target AND_{log t'}` with `t = 2^m` and
`t' = 2^{m'}` (`defi:ADtt'`, `main.tex:1539`). -/
@[expose]
public def adAnd (m m' : ℕ) : ((Fin m ⊕ ((Fin m → Bool) × Fin m')) → Bool) → Bool :=
  uniformComposedAddressing m (boolAnd m')

/-- Block arity for `AD_{t, t', a}` (`t = 2^m`, `t' = 2^{m'}`, `a = 2^{ma}`): `ma` on the `1^m`
addressing block and `m'` on every other addressing block (`defi:ADtt'a`, `main.tex:1549`). -/
@[expose]
public def adHugeAndArity (m m' ma : ℕ) (b : Fin m → Bool) : ℕ :=
  if b = allPlus m then ma else m'

@[simp]
public theorem adHugeAndArity_allPlus (m m' ma : ℕ) :
    adHugeAndArity m m' ma (allPlus m) = ma :=
  ite_eq_left rfl

public theorem adHugeAndArity_of_ne (m m' ma : ℕ) {b : Fin m → Bool} (hb : b ≠ allPlus m) :
    adHugeAndArity m m' ma b = m' :=
  ite_eq_right hb

/-- `AND`-Target-Addressing function with a Huge `AND`, `AD_{t, t', a}` with `t = 2^m`,
`t' = 2^{m'}`, and `a = 2^{ma}` (`defi:ADtt'a`, `main.tex:1549`). -/
@[expose]
public def adHugeAnd (m m' ma : ℕ) :
    ((Fin m ⊕ Σ b : Fin m → Bool, Fin (adHugeAndArity m m' ma b)) → Bool) → Bool :=
  composedAddressing m fun b ↦ boolAnd (adHugeAndArity m m' ma b)

/-- Helper replacing the first variable `y_0` of `AND_{m'}` by `y_0 · g(z)` (represented by
`Bool.xor`, since `signVal (xor u v) = signVal u * signVal v`), unifying `AB_{t', ℓ}` and
`mAND_{t', p}`. -/
@[expose]
public def firstBitTwistAnd (m' : ℕ) {κ : Type*} (g : (κ → Bool) → Bool)
    (w : (Fin m' ⊕ κ) → Bool) : Bool :=
  boolAnd m' fun i ↦
    if i.1 = 0 then xor (w (Sum.inl i)) (g fun j ↦ w (Sum.inr j)) else w (Sum.inl i)

/-- `AND`-of-Bent function `AB_{t', ℓ}(y, z) = AND(y_1 B(z), y_2, …, y_{log t'})` with `t' = 2^{m'}`
and `ℓ = 2^{mℓ}` (`defi:AB`, `main.tex:1567`). -/
@[expose]
public def andOfBent (m' mℓ : ℕ) (B : (Fin mℓ → Bool) → Bool)
    (w : (Fin m' ⊕ Fin mℓ) → Bool) : Bool :=
  boolAnd m' fun i ↦
    if i.1 = 0 then xor (w (Sum.inl i)) (B fun j ↦ w (Sum.inr j)) else w (Sum.inl i)

/-- (`AND`-of-Bent)-Target-Addressing function `AAB_{t, t', ℓ} = AD_t ∘_target AB_{t', ℓ}` with
`t = 2^m`, `t' = 2^{m'}`, and `ℓ = 2^{mℓ}` (`defi:AAB`, `main.tex:1575`). -/
@[expose]
public def adAndOfBent (m m' mℓ : ℕ) (B : (Fin mℓ → Bool) → Bool) :
    ((Fin m ⊕ ((Fin m → Bool) × (Fin m' ⊕ Fin mℓ))) → Bool) → Bool :=
  uniformComposedAddressing m (andOfBent m' mℓ B)

/-- Modified `AND` function `mAND_{t', p}(y, u) = AND_{log t'}(y_1 AND_p(u), y_2, …, y_{log t'})`
with `t' = 2^{m'}` (`defi:mAND`, `main.tex:1587`). -/
@[expose]
public def modifiedAnd (m' p : ℕ) (w : (Fin m' ⊕ Fin p) → Bool) : Bool :=
  boolAnd m' fun i ↦
    if i.1 = 0 then xor (w (Sum.inl i)) (boolAnd p fun j ↦ w (Sum.inr j)) else w (Sum.inl i)

/-- Target variable coordinates outside the `1^m` (`allPlus m`) block (`defi:mAD`,
`main.tex:1603`). -/
public abbrev NonFirstTargetVar (m m' : ℕ) : Type :=
  {q : (Fin m → Bool) × Fin m' // q.1 ≠ allPlus m}

/-- Modified `AD_{t, t'}` with Modified `AND`, `mAD_{t, t', p}` with `t = 2^m` and `t' = 2^{m'}`
(`defi:mAD`, `main.tex:1599`), parameterized by any selection `u : Fin p ↪ NonFirstTargetVar m m'`
of `p` distinct target variables outside the `1^m` block (the first `p` variables under any chosen
ordering). -/
@[expose]
public def modifiedAd (m m' p : ℕ) (u : Fin p ↪ NonFirstTargetVar m m')
    (w : (Fin m ⊕ ((Fin m → Bool) × Fin m')) → Bool) : Bool :=
  let x : Fin m → Bool := fun i ↦ w (Sum.inl i)
  if x = allPlus m then
    modifiedAnd m' p (Sum.elim (fun j ↦ w (Sum.inr (allPlus m, j)))
      fun ℓ ↦ w (Sum.inr (u ℓ).1))
  else
    boolAnd m' fun j ↦ w (Sum.inr (x, j))

/-- Evaluation of `modifiedAd` on the all-`+1` address `allPlus m`. -/
public theorem modifiedAd_of_eq_allPlus (m m' p : ℕ) (u : Fin p ↪ NonFirstTargetVar m m')
    {w : (Fin m ⊕ ((Fin m → Bool) × Fin m')) → Bool}
    (hx : (fun i ↦ w (Sum.inl i)) = allPlus m) :
    modifiedAd m m' p u w =
      modifiedAnd m' p (Sum.elim (fun j ↦ w (Sum.inr (allPlus m, j)))
        fun ℓ ↦ w (Sum.inr (u ℓ).1)) :=
  ite_eq_left hx

/-- Evaluation of `modifiedAd` on any non-`allPlus` address. -/
public theorem modifiedAd_of_ne_allPlus (m m' p : ℕ) (u : Fin p ↪ NonFirstTargetVar m m')
    {w : (Fin m ⊕ ((Fin m → Bool) × Fin m')) → Bool}
    (hx : (fun i ↦ w (Sum.inl i)) ≠ allPlus m) :
    modifiedAd m m' p u w =
      boolAnd m' (fun j ↦ w (Sum.inr (fun i ↦ w (Sum.inl i), j))) :=
  ite_eq_right hx

/-- Cardinality of `NonFirstTargetVar m m'` is `(2^m - 1) * m'`. -/
public theorem card_nonFirstTargetVar (m m' : ℕ) :
    Fintype.card (NonFirstTargetVar m m') = (2 ^ m - 1) * m' := by
  have heq : NonFirstTargetVar m m' ≃ {b : Fin m → Bool // b ≠ allPlus m} × Fin m' :=
    { toFun := fun ⟨⟨b, j⟩, hb⟩ ↦ (⟨b, hb⟩, j)
      invFun := fun ⟨⟨b, hb⟩, j⟩ ↦ ⟨(b, j), hb⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype_compl,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_unique]

/-- Whenever `p ≤ (2^m - 1) * m'`, there exists an embedding `Fin p ↪ NonFirstTargetVar m m'`. -/
public theorem nonempty_embedding_nonFirstTargetVar {m m' p : ℕ}
    (hp : p ≤ (2 ^ m - 1) * m') :
    Nonempty (Fin p ↪ NonFirstTargetVar m m') := by
  have hcard : Fintype.card (Fin p) ≤ Fintype.card (NonFirstTargetVar m m') := by
    rwa [Fintype.card_fin, card_nonFirstTargetVar]
  exact Function.Embedding.nonempty_of_card_le hcard

end Definitions

section ReindexInvariance

/-- Reindexing input coordinates of a Boolean function along an equivalence `e : ι₁ ≃ ι₂`. -/
@[expose]
public def reindexBool {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (f : (ι₁ → Bool) → Bool) :
    (ι₂ → Bool) → Bool :=
  fun x ↦ f (x ∘ e)

/-- Reindexing coordinates preserves Fourier coefficients via `Finset.map e.toEmbedding`. -/
public theorem boolFourierCoeff_reindexBool {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (e : ι₁ ≃ ι₂) (f : (ι₁ → Bool) → Bool) (S : Finset ι₁) :
    boolFourierCoeff (reindexBool e f) (S.map e.toEmbedding) = boolFourierCoeff f S := by
  let ecube : (ι₂ → Bool) ≃ (ι₁ → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  have hcard : Fintype.card ι₂ = Fintype.card ι₁ := Fintype.card_congr e.symm
  change fourierCoeff _ _ = fourierCoeff _ _
  rw [fourierCoeff_eq_sum, fourierCoeff_eq_sum, hcard, ← Equiv.sum_comp ecube.symm]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  have hx : (ecube.symm x) ∘ e = x := by
    ext i; simp [ecube, Equiv.arrowCongr]
  have hchi : chi ℝ (S.map e.toEmbedding) (ecube.symm x) = chi ℝ S x := by
    rw [chi_eq_prod_signVal, chi_eq_prod_signVal, prod_map]
    refine prod_congr rfl fun i _ ↦ ?_
    exact congrArg signVal (congrFun hx i)
  simp [reindexBool, hx, hchi]

/-- Reindexing input coordinates preserves `rank`, `sparsity`, `maxSuppEntropy`, `maxRankEntropy`,
and `weight`. -/
public theorem fourier_invariants_reindexBool {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (e : ι₁ ≃ ι₂) (f : (ι₁ → Bool) → Bool) :
    rank (reindexBool e f) = rank f ∧
    sparsity (reindexBool e f) = sparsity f ∧
    maxSuppEntropy (reindexBool e f) = maxSuppEntropy f ∧
    maxRankEntropy (reindexBool e f) = maxRankEntropy f ∧
    weight (reindexBool e f) = weight f := by
  let mapSet : Finset ι₁ ≃ Finset ι₂ :=
    { toFun := fun S ↦ S.map e.toEmbedding
      invFun := fun T ↦ T.map e.symm.toEmbedding
      left_inv := fun S ↦ by ext i; simp
      right_inv := fun T ↦ by ext j; simp }
  have hfc : ∀ S : Finset ι₁,
      boolFourierCoeff (reindexBool e f) (mapSet S) = boolFourierCoeff f S :=
    boolFourierCoeff_reindexBool e f
  have hdim : ∀ 𝒜 : Finset (Finset ι₁),
      parityDim (𝒜.map mapSet.toEmbedding) = parityDim 𝒜 := fun 𝒜 ↦
    (parityDim_congr_equiv e fun S ↦
      ⟨fun h ↦ mem_map.2 ⟨S, h, rfl⟩, fun h ↦ by
        rcases mem_map.1 h with ⟨S', hS', heq⟩
        exact mapSet.injective heq ▸ hS'⟩).symm
  have hsupp : supp (reindexBool e f) = (supp f).map mapSet.toEmbedding := by
    ext T
    obtain ⟨S, rfl⟩ := mapSet.surjective T
    simp [mem_boolSupport, hfc S]
  have hls : ∀ θ : ℝ,
      largeSpectrum (reindexBool e f) θ = (largeSpectrum f θ).map mapSet.toEmbedding := by
    intro θ
    ext T
    obtain ⟨S, rfl⟩ := mapSet.surjective T
    simp [mem_largeSpectrum, hfc S]
  have hrank : rank (reindexBool e f) = rank f := by
    change parityDim (supp (reindexBool e f)) = parityDim (supp f)
    rw [hsupp, hdim]
  have hsp : sparsity (reindexBool e f) = sparsity f := by
    change #(supp (reindexBool e f)) = #(supp f)
    rw [hsupp, card_map]
  have hk' : maxSuppEntropy (reindexBool e f) = maxSuppEntropy f := by
    rw [maxSuppEntropy_eq_iff (maxSuppEntropy_pos f)]
    obtain ⟨S, hS, hSe⟩ := exists_mem_supp_maxSuppEntropy f
    refine ⟨fun T hT ↦ ?_, mapSet S, ?_, ?_⟩
    · rw [hsupp, mem_map] at hT
      rcases hT with ⟨S', hS', rfl⟩
      change 1 / maxSuppEntropy f ≤ |boolFourierCoeff (reindexBool e f) (mapSet S')|
      rw [hfc S']
      exact one_div_maxSuppEntropy_le_abs hS'
    · rw [hsupp]; exact mem_map_of_mem _ hS
    · rw [hfc S, ← hSe, one_div_one_div]
  have hk'' : maxRankEntropy (reindexBool e f) = maxRankEntropy f :=
    maxRankEntropy_congr fun θ _ ↦ by rw [hls θ, hdim, hrank]
  have hwt : weight (reindexBool e f) = weight f := by
    have h1 := fourierCoeff_empty_eq_one_sub_two_weight (reindexBool e f)
    have h2 := fourierCoeff_empty_eq_one_sub_two_weight f
    have h0 : boolFourierCoeff (reindexBool e f) ∅ = boolFourierCoeff f ∅ := by
      simpa [mapSet] using hfc ∅
    linarith
  exact ⟨hrank, hsp, hk', hk'', hwt⟩

end ReindexInvariance

section ComposedAddressingFourier

/-- Exact Fourier coefficients of the general composed addressing function
`composedAddressing m g`: for any subset `W` of variables, write `Wx` for its addressing slice and
`Wb b` for its target slice in block `b`.
1. If every `Wb b = ∅`, then `f̂(W) = (1 / 2^m) * ∑ b, ĝ_b(∅) * χ_{Wx}(b)`.
2. If a unique block `b` has `Wb b ≠ ∅`, then `f̂(W) = (1 / 2^m) * ĝ_b(Wb b) * χ_{Wx}(b)`.
3. If two distinct blocks `b₁ ≠ b₂` have nonempty slices `Wb b₁ ≠ ∅` and `Wb b₂ ≠ ∅`, then
   `f̂(W) = 0`. -/
public theorem fourierCoeff_composedAddressing (m : ℕ) {κ : (Fin m → Bool) → Type*}
    [∀ b, Fintype (κ b)] [∀ b, DecidableEq (κ b)]
    (g : ∀ b : Fin m → Bool, (κ b → Bool) → Bool)
    (W : Finset (Fin m ⊕ Σ b : Fin m → Bool, κ b)) :
    let Wx : Finset (Fin m) := univ.filter fun i ↦ Sum.inl i ∈ W
    let Wb : ∀ b : Fin m → Bool, Finset (κ b) :=
      fun b ↦ univ.filter fun j ↦ Sum.inr ⟨b, j⟩ ∈ W
    boolFourierCoeff (composedAddressing m g) W =
      (1 / (2 : ℝ) ^ m) *
        ∑ b : Fin m → Bool,
          if ∀ b' : Fin m → Bool, b' ≠ b → Wb b' = ∅ then
            boolFourierCoeff (g b) (Wb b) * chi ℝ Wx b
          else 0 := by
  intro Wx Wb
  let splitEquiv : ((Fin m → Bool) × (∀ b : Fin m → Bool, κ b → Bool)) ≃
      ((Fin m ⊕ Σ b : Fin m → Bool, κ b) → Bool) :=
    { toFun := fun p ↦ Sum.elim p.1 fun s ↦ p.2 s.1 s.2
      invFun := fun w ↦ (fun i ↦ w (Sum.inl i), fun b j ↦ w (Sum.inr ⟨b, j⟩))
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun w ↦ by ext (i | ⟨b, j⟩) <;> rfl }
  have hchi : ∀ (x : Fin m → Bool) (z : ∀ b, κ b → Bool),
      chi ℝ W (splitEquiv (x, z)) =
        chi ℝ Wx x * ∏ b : Fin m → Bool, chi ℝ (Wb b) (z b) := by
    intro x z
    simp_rw [chi_eq_prod_signVal]
    let inlEmb : Fin m ↪ (Fin m ⊕ Σ b : Fin m → Bool, κ b) := ⟨Sum.inl, Sum.inl_injective⟩
    let inrEmb : ∀ b : Fin m → Bool, κ b ↪ (Fin m ⊕ Σ b : Fin m → Bool, κ b) :=
      fun b ↦ ⟨fun j ↦ Sum.inr ⟨b, j⟩, fun _ _ h ↦
        eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2⟩
    have hW : W = Wx.map inlEmb ∪ univ.biUnion fun b ↦ (Wb b).map (inrEmb b) := by
      ext (i | ⟨b, j⟩)
      · simp [Wx, inlEmb, inrEmb]
      · simp only [mem_union, mem_map, mem_biUnion, mem_univ, true_and, Wb, mem_filter, inlEmb,
          inrEmb, reduceCtorEq, and_false, exists_false, false_or]
        refine ⟨fun h ↦ ⟨b, j, h, rfl⟩, ?_⟩
        rintro ⟨b', j', h, heq⟩
        have hs := Sigma.mk.inj (Sum.inr.inj heq)
        cases hs.1
        cases eq_of_heq hs.2
        exact h
    conv_lhs => rw [hW]
    rw [prod_union, prod_biUnion, prod_map]
    · congr 1
      exact prod_congr rfl fun b _ ↦ by rw [prod_map]; rfl
    · intro b₁ _ b₂ _ hne
      simp only [disjoint_left, mem_map, inrEmb]
      rintro _ ⟨j₁, _, rfl⟩ ⟨j₂, _, h⟩
      exact hne (Sigma.mk.inj (Sum.inr.inj h)).1.symm
    · simp only [disjoint_left, mem_map, mem_biUnion, mem_univ, true_and, inlEmb, inrEmb]
      rintro _ ⟨i, _, rfl⟩ ⟨b, j, _, h⟩
      cases h
  have hcard : (2 : ℝ) ^ Fintype.card (Fin m ⊕ Σ b : Fin m → Bool, κ b) =
      (2 : ℝ) ^ m * ∏ b : Fin m → Bool, (2 : ℝ) ^ Fintype.card (κ b) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, pow_add,
      Finset.prod_pow_eq_pow_sum]
  change fourierCoeff _ _ = _
  rw [fourierCoeff_eq_sum, hcard, ← Equiv.sum_comp splitEquiv, Fintype.sum_prod_type]
  have hinner : ∀ x : Fin m → Bool,
      (∑ z : ∀ b, κ b → Bool,
        signVal (composedAddressing m g (splitEquiv (x, z))) * chi ℝ W (splitEquiv (x, z))) =
      (∏ b : Fin m → Bool, (2 : ℝ) ^ Fintype.card (κ b)) *
        if ∀ b' : Fin m → Bool, b' ≠ x → Wb b' = ∅ then
          boolFourierCoeff (g x) (Wb x) * chi ℝ Wx x
        else 0 := by
    intro x
    have hterm : ∀ z : ∀ b, κ b → Bool,
        signVal (composedAddressing m g (splitEquiv (x, z))) * chi ℝ W (splitEquiv (x, z)) =
          chi ℝ Wx x * ∏ b : Fin m → Bool,
            (if b = x then signVal (g b (z b)) * chi ℝ (Wb b) (z b)
              else chi ℝ (Wb b) (z b)) := by
      intro z
      rw [hchi]
      have hprod : (∏ b : Fin m → Bool,
          if b = x then signVal (g b (z b)) * chi ℝ (Wb b) (z b) else chi ℝ (Wb b) (z b)) =
          signVal (g x (z x)) * ∏ b : Fin m → Bool, chi ℝ (Wb b) (z b) := by
        rw [← prod_erase_mul univ _ (mem_univ x), ite_eq_left rfl,
          ← prod_erase_mul univ (fun b ↦ chi ℝ (Wb b) (z b)) (mem_univ x)]
        have he : ∏ b ∈ univ.erase x,
            (if b = x then signVal (g b (z b)) * chi ℝ (Wb b) (z b) else chi ℝ (Wb b) (z b)) =
            ∏ b ∈ univ.erase x, chi ℝ (Wb b) (z b) :=
          prod_congr rfl fun b hb ↦ ite_eq_right (ne_of_mem_erase hb)
        rw [he]; ring
      rw [hprod]
      change signVal (g x (z x)) * (chi ℝ Wx x * ∏ b, chi ℝ (Wb b) (z b)) = _
      ring
    simp_rw [hterm]
    rw [← mul_sum, ← Fintype.prod_sum (f := fun b zb ↦
      if b = x then signVal (g b zb) * chi ℝ (Wb b) zb else chi ℝ (Wb b) zb)]
    have hfactor : ∀ b : Fin m → Bool,
        (∑ zb : κ b → Bool,
          if b = x then signVal (g b zb) * chi ℝ (Wb b) zb else chi ℝ (Wb b) zb) =
        (2 : ℝ) ^ Fintype.card (κ b) *
          if b = x then boolFourierCoeff (g x) (Wb x)
          else if Wb b = ∅ then 1 else 0 := by
      intro b
      by_cases hbx : b = x
      · subst hbx
        simp only [↓reduceIte]
        change _ = (2 : ℝ) ^ Fintype.card (κ b) * fourierCoeff _ _
        rw [fourierCoeff_eq_sum]
        have hne : (2 : ℝ) ^ Fintype.card (κ b) ≠ 0 := by positivity
        field_simp
      · simp only [hbx, ↓reduceIte, sum_chi]
        split_ifs <;> ring
    simp_rw [hfactor, prod_mul_distrib]
    split_ifs with hall
    · have hp : (∏ b : Fin m → Bool,
          if b = x then boolFourierCoeff (g x) (Wb x) else if Wb b = ∅ then 1 else 0) =
          boolFourierCoeff (g x) (Wb x) := by
        rw [← prod_erase_mul univ _ (mem_univ x), ite_eq_left rfl]
        have h1 : (∏ b ∈ univ.erase x,
            if b = x then boolFourierCoeff (g x) (Wb x) else if Wb b = ∅ then 1 else 0) = 1 :=
          prod_eq_one fun b hb ↦ by
            have hne := ne_of_mem_erase hb
            rw [ite_eq_right hne, ite_eq_left (hall b hne)]
        rw [h1, one_mul]
      rw [hp]; ring
    · obtain ⟨b₀, hb₀'⟩ := not_forall.1 hall
      obtain ⟨hb₀, hne₀⟩ := not_imp.1 hb₀'
      have hp : (∏ b : Fin m → Bool,
          if b = x then boolFourierCoeff (g x) (Wb x) else if Wb b = ∅ then 1 else 0) = 0 :=
        prod_eq_zero (mem_univ b₀) (by rw [ite_eq_right hb₀, ite_eq_right hne₀])
      rw [hp]; ring
  simp_rw [hinner, ← mul_sum]
  have hP : (∏ b : Fin m → Bool, (2 : ℝ) ^ Fintype.card (κ b)) ≠ 0 :=
    prod_ne_zero_iff.2 fun _ _ ↦ by positivity
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp

/-- Exact Fourier coefficients of `uniformComposedAddressing m g` (`eq:composition Fourier`,
`main.tex:1830`). -/
public theorem fourierCoeff_uniformComposedAddressing (m : ℕ) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (g : (κ → Bool) → Bool) (W : Finset (Fin m ⊕ ((Fin m → Bool) × κ))) :
    let Wx : Finset (Fin m) := univ.filter fun i ↦ Sum.inl i ∈ W
    let Wb : (Fin m → Bool) → Finset κ := fun b ↦ univ.filter fun j ↦ Sum.inr (b, j) ∈ W
    boolFourierCoeff (uniformComposedAddressing m g) W =
      if W = ∅ then boolFourierCoeff g ∅
      else ∑ b : Fin m → Bool,
        if Wb b ≠ ∅ ∧ ∀ b' : Fin m → Bool, b' ≠ b → Wb b' = ∅ then
          boolFourierCoeff g (Wb b) * chi ℝ Wx b / (2 : ℝ) ^ m
        else 0 := by
  intro Wx Wb
  let e : (Fin m ⊕ Σ _ : Fin m → Bool, κ) ≃ (Fin m ⊕ ((Fin m → Bool) × κ)) :=
    Equiv.sumCongr (Equiv.refl (Fin m)) (Equiv.sigmaEquivProd (Fin m → Bool) κ)
  have hfun : uniformComposedAddressing m g =
      reindexBool e (composedAddressing m fun _ ↦ g) := by
    ext w; rfl
  let W' : Finset (Fin m ⊕ Σ _ : Fin m → Bool, κ) := W.map e.symm.toEmbedding
  have hWW' : W = W'.map e.toEmbedding := by ext z; simp [W']
  rw [hfun]
  conv_lhs => rw [hWW']
  rw [boolFourierCoeff_reindexBool, fourierCoeff_composedAddressing]
  have hWx : (univ.filter fun i ↦ Sum.inl i ∈ W') = Wx := by ext i; simp [W', Wx, e]
  have hWb : ∀ b, (univ.filter fun j ↦ Sum.inr ⟨b, j⟩ ∈ W') = Wb b := by
    intro b; ext j; simp [W', Wb, e]
  simp_rw [hWx, hWb]
  by_cases hall0 : ∀ b : Fin m → Bool, Wb b = ∅
  · have hcond : ∀ b b', b' ≠ b → Wb b' = ∅ := fun _ b' _ ↦ hall0 b'
    simp_rw [ite_eq_left (hcond _), hall0, ← mul_sum, sum_chi]
    by_cases hWx0 : Wx = ∅
    · have hW0 : W = ∅ := by
        ext (i | ⟨b, j⟩)
        · have := Finset.ext_iff.1 hWx0 i; simpa [Wx] using this
        · have := Finset.ext_iff.1 (hall0 b) j; simpa [Wb] using this
      rw [ite_eq_left hW0, ite_eq_left hWx0]
      simp only [Fintype.card_fin]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp
    · have hW0 : W ≠ ∅ := by
        intro h0; apply hWx0; ext i; simp [Wx, h0]
      rw [ite_eq_right hW0, ite_eq_right hWx0]
      simp
  · obtain ⟨b₀, hb₀⟩ := not_forall.1 hall0
    have hW0 : W ≠ ∅ := by
      intro h0; apply hb₀; ext j; simp [Wb, h0]
    rw [ite_eq_right hW0, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    by_cases hbb₀ : b = b₀
    · subst hbb₀
      by_cases hrest : ∀ b', b' ≠ b → Wb b' = ∅
      · rw [ite_eq_left hrest, ite_eq_left ⟨hb₀, hrest⟩]; ring
      · rw [ite_eq_right hrest, ite_eq_right (fun h ↦ hrest h.2)]; ring
    · have hnot : ¬ ∀ b', b' ≠ b → Wb b' = ∅ := fun h ↦ hb₀ (h b₀ (Ne.symm hbb₀))
      rw [ite_eq_right hnot, ite_eq_right (fun h ↦ hnot h.2)]; ring

/-- Dimension formula for an `𝔽₂`-subspace of `(α ⊕ (β × κ)) → ZMod 2` unconstrained on `α` and
constrained to a fixed subspace `N` on every `β`-slice. -/
private theorem finrank_of_slice_mem {α β κ : Type*} [Fintype α] [Fintype β] [Finite κ]
    (M : Submodule (ZMod 2) ((α ⊕ (β × κ)) → ZMod 2))
    (N : Submodule (ZMod 2) (κ → ZMod 2))
    (hchar : ∀ v, v ∈ M ↔ ∀ b : β, (fun j ↦ v (Sum.inr (b, j))) ∈ N) :
    Module.finrank (ZMod 2) M =
      Fintype.card α + Fintype.card β * Module.finrank (ZMod 2) N := by
  let e : M ≃ₗ[ZMod 2] (α → ZMod 2) × (β → N) :=
    { toFun := fun w ↦
        (fun i ↦ w.1 (Sum.inl i), fun b ↦ ⟨fun j ↦ w.1 (Sum.inr (b, j)), (hchar w.1).1 w.2 b⟩)
      map_add' := fun _ _ ↦ Prod.ext rfl (funext fun _ ↦ Subtype.ext rfl)
      map_smul' := fun _ _ ↦ Prod.ext rfl (funext fun _ ↦ Subtype.ext rfl)
      invFun := fun p ↦ ⟨Sum.elim p.1 fun q ↦ (p.2 q.1).1 q.2, (hchar _).2 fun b ↦ (p.2 b).2⟩
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (funext fun z ↦ by cases z <;> rfl)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ Subtype.ext rfl) }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype,
    sum_const, card_univ, smul_eq_mul]

/-- Family `{T ⊕ ({b} × S) : b ∈ {0,1}^m, S ∈ 𝒜 \ {∅}, T ⊆ Fin m}` arising as the support or large
spectrum of `uniformComposedAddressing m g`. -/
private def addressedFamily (m : ℕ) {κ : Type*} [DecidableEq κ]
    (𝒜 : Finset (Finset κ)) : Finset (Finset (Fin m ⊕ ((Fin m → Bool) × κ))) :=
  let inlE : Fin m ↪ Fin m ⊕ ((Fin m → Bool) × κ) := ⟨Sum.inl, Sum.inl_injective⟩
  let inrE : (Fin m → Bool) → (κ ↪ Fin m ⊕ ((Fin m → Bool) × κ)) :=
    fun b ↦ ⟨fun j ↦ Sum.inr (b, j), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
  ((univ : Finset (Fin m → Bool)) ×ˢ (𝒜.erase ∅ ×ˢ (univ : Finset (Finset (Fin m))))).image
    fun q ↦ q.2.2.map inlE ∪ q.2.1.map (inrE q.1)

/-- Whenever `𝒜` contains at least one nonempty set, `parityDim (addressedFamily m 𝒜) =
2^m * parityDim 𝒜 + m`. -/
private theorem parityDim_addressedFamily (m : ℕ) {κ : Type*} [Finite κ] [DecidableEq κ]
    (𝒜 : Finset (Finset κ)) (hne : ∃ U ∈ 𝒜, U ≠ ∅) :
    parityDim (addressedFamily m 𝒜) = 2 ^ m * parityDim 𝒜 + m := by
  cases nonempty_fintype κ
  rcases hne with ⟨U₀, hU₀, hU₀_ne⟩
  let inlE : Fin m ↪ Fin m ⊕ ((Fin m → Bool) × κ) := ⟨Sum.inl, Sum.inl_injective⟩
  let inrE : (Fin m → Bool) → (κ ↪ Fin m ⊕ ((Fin m → Bool) × κ)) :=
    fun b ↦ ⟨fun j ↦ Sum.inr (b, j), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
  have hmem_inl : ∀ (b : Fin m → Bool) (S : Finset κ) (T : Finset (Fin m)) (i : Fin m),
      Sum.inl i ∈ T.map inlE ∪ S.map (inrE b) ↔ i ∈ T := fun b S T i ↦ by
    rw [mem_union, mem_map, mem_map]
    refine ⟨?_, fun hi ↦ Or.inl ⟨i, hi, rfl⟩⟩
    rintro (⟨i', hi', h⟩ | ⟨_, _, h⟩)
    · exact Sum.inl.inj h ▸ hi'
    · cases h
  have hmem_inr : ∀ (b : Fin m → Bool) (S : Finset κ) (T : Finset (Fin m))
      (b' : Fin m → Bool) (j : κ),
      Sum.inr (b', j) ∈ T.map inlE ∪ S.map (inrE b) ↔ b' = b ∧ j ∈ S := fun b S T b' j ↦ by
    rw [mem_union, mem_map, mem_map]
    refine ⟨?_, fun ⟨hb, hj⟩ ↦ Or.inr ⟨j, hj, by subst hb; rfl⟩⟩
    rintro (⟨_, _, h⟩ | ⟨j', hj', h⟩)
    · cases h
    · rcases Prod.mk.inj (Sum.inr.inj h) with ⟨rfl, rfl⟩; exact ⟨rfl, hj'⟩
  have hU₀_er : U₀ ∈ 𝒜.erase ∅ := mem_erase.2 ⟨hU₀_ne, hU₀⟩
  let mkSet' : (Fin m → Bool) → Finset κ → Finset (Fin m) →
      Finset (Fin m ⊕ ((Fin m → Bool) × κ)) := fun b S T ↦ T.map inlE ∪ S.map (inrE b)
  have hmem_ℱ : ∀ b, ∀ S ∈ 𝒜.erase ∅, ∀ T, mkSet' b S T ∈ addressedFamily m 𝒜 := fun b S hS T ↦
    mem_image.2 ⟨(b, S, T), by simp [hS], rfl⟩
  have hspan_er : paritySpan ((𝒜.erase ∅ : Finset (Finset κ)) : Set _) =
      paritySpan (𝒜 : Set (Finset κ)) := by
    apply le_antisymm (Submodule.span_mono (Set.image_mono (coe_subset.2 (erase_subset _ _))))
    refine Submodule.span_le.2 ?_
    rintro _ ⟨S, hS, rfl⟩
    by_cases hS0 : S = ∅
    · subst hS0; rw [parityVec_empty]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨S, mem_erase.2 ⟨hS0, hS⟩, rfl⟩
  have hinl_mem : ∀ T : Finset (Fin m),
      parityVec (T.map inlE) ∈
        paritySpan (addressedFamily m 𝒜 : Set (Finset (Fin m ⊕ ((Fin m → Bool) × κ)))) := by
    intro T
    have h1 : parityVec (mkSet' (allPlus m) U₀ T) ∈
        paritySpan (addressedFamily m 𝒜 : Set _) :=
      Submodule.subset_span ⟨_, hmem_ℱ (allPlus m) U₀ hU₀_er T, rfl⟩
    have h2 : parityVec (mkSet' (allPlus m) U₀ ∅) ∈
        paritySpan (addressedFamily m 𝒜 : Set _) :=
      Submodule.subset_span ⟨_, hmem_ℱ (allPlus m) U₀ hU₀_er ∅, rfl⟩
    have hadd : parityVec (mkSet' (allPlus m) U₀ T) + parityVec (mkSet' (allPlus m) U₀ ∅) =
        parityVec (T.map inlE) := by
      have hinl_only : ∀ i, Sum.inl i ∈ T.map inlE ↔ i ∈ T := fun i ↦ by
        simpa using hmem_inl (allPlus m) ∅ T i
      have hinr_only : ∀ b j, Sum.inr (b, j) ∉ T.map inlE := fun b j ↦ by simp [inlE]
      ext (i | ⟨b, j⟩)
      · simp [mkSet', hmem_inl, hinl_only, parityVec_apply]
      · simp only [Pi.add_apply, parityVec_apply, mkSet', hmem_inr, hinr_only, ↓reduceIte]
        by_cases h : b = allPlus m ∧ j ∈ U₀ <;> simp [h, CharTwo.add_self_eq_zero]
    rw [← hadd]; exact Submodule.add_mem _ h1 h2
  have hspan_char : ∀ v : (Fin m ⊕ ((Fin m → Bool) × κ)) → ZMod 2,
      v ∈ paritySpan (addressedFamily m 𝒜 : Set (Finset (Fin m ⊕ ((Fin m → Bool) × κ)))) ↔
        ∀ b : Fin m → Bool, (fun j ↦ v (Sum.inr (b, j))) ∈ paritySpan (𝒜 : Set (Finset κ)) := by
    intro v; constructor
    · intro hv b
      let proj : ((Fin m ⊕ ((Fin m → Bool) × κ)) → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2) :=
        { toFun := fun w j ↦ w (Sum.inr (b, j)), map_add' := fun _ _ ↦ rfl,
          map_smul' := fun _ _ ↦ rfl }
      change proj v ∈ paritySpan (𝒜 : Set (Finset κ))
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
      rintro _ ⟨W, hW, rfl⟩
      rw [mem_coe, addressedFamily, mem_image] at hW
      rcases hW with ⟨⟨b', S, T⟩, hmem, rfl⟩
      simp only [mem_product, mem_univ, true_and] at hmem
      by_cases hbb' : b = b'
      · subst hbb'
        have hp : proj (parityVec (mkSet' b S T)) = parityVec S := by
          ext j; simp [proj, mkSet', hmem_inr, parityVec_apply]
        rw [hp]; exact Submodule.subset_span ⟨S, mem_of_mem_erase hmem.1, rfl⟩
      · have hp : proj (parityVec (mkSet' b' S T)) = 0 := by
          ext j; simp [proj, mkSet', hmem_inr, parityVec_apply, hbb']
        rw [hp]; exact Submodule.zero_mem _
    · intro hall
      let vx : (Fin m ⊕ ((Fin m → Bool) × κ)) → ZMod 2 := Sum.elim (fun i ↦ v (Sum.inl i)) 0
      let liftB : (Fin m → Bool) → (κ → ZMod 2) →ₗ[ZMod 2]
          ((Fin m ⊕ ((Fin m → Bool) × κ)) → ZMod 2) := fun b ↦
        { toFun := fun u ↦ Sum.elim 0 fun p ↦ if p.1 = b then u p.2 else 0
          map_add' := fun u₁ u₂ ↦ by
            ext (i | ⟨b', j⟩); · simp
            by_cases h : b' = b <;> simp [h]
          map_smul' := fun c u ↦ by
            ext (i | ⟨b', j⟩); · simp
            by_cases h : b' = b <;> simp [h] }
      have hv_decomp : v = vx + ∑ b : Fin m → Bool, liftB b (fun j ↦ v (Sum.inr (b, j))) := by
        ext (i | ⟨b', j⟩) <;> simp [vx, liftB]
      rw [hv_decomp]
      refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun b _ ↦ ?_)
      · let Tx : Finset (Fin m) := univ.filter fun i ↦ v (Sum.inl i) = 1
        have hvx : vx = parityVec (Tx.map inlE) := by
          ext (i | ⟨b, j⟩)
          · have hi : Sum.inl i ∈ Tx.map inlE ↔ v (Sum.inl i) = 1 := by
              simpa [Tx] using hmem_inl (allPlus m) ∅ Tx i
            simp only [vx, Sum.elim_inl, parityVec_apply, hi]
            rcases ZMod2_eq_zero_or_one (v (Sum.inl i)) with h0 | h1
            · simp [h0]
            · simp [h1]
          · have hj : Sum.inr (b, j) ∉ Tx.map inlE := by simp [inlE]
            simp [vx, parityVec_apply, hj]
        rw [hvx]; exact hinl_mem Tx
      · have hmem_b : (fun j ↦ v (Sum.inr (b, j))) ∈
            paritySpan ((𝒜.erase ∅ : Finset (Finset κ)) : Set _) := by
          rw [hspan_er]; exact hall b
        refine Submodule.span_induction ?_ (by simp)
          (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
          (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hmem_b
        rintro _ ⟨S, hS, rfl⟩
        have hl : liftB b (parityVec S) = parityVec (mkSet' b S ∅) := by
          ext (i | ⟨b', j⟩)
          · simp only [liftB, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.zero_apply,
              parityVec_apply, mkSet', hmem_inl, notMem_empty, ↓reduceIte]
          · simp only [liftB, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, parityVec_apply,
              mkSet', hmem_inr]
            by_cases h : b' = b <;> simp [h]
        rw [hl]; exact Submodule.subset_span ⟨_, hmem_ℱ b S hS ∅, rfl⟩
  have hfin := finrank_of_slice_mem
    (paritySpan (addressedFamily m 𝒜 : Set (Finset (Fin m ⊕ ((Fin m → Bool) × κ)))))
    (paritySpan (𝒜 : Set (Finset κ))) hspan_char
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at hfin
  change Module.finrank (ZMod 2)
      (paritySpan (addressedFamily m 𝒜 : Set (Finset (Fin m ⊕ ((Fin m → Bool) × κ))))) =
    2 ^ m * Module.finrank (ZMod 2) (paritySpan (𝒜 : Set (Finset κ))) + m
  rw [hfin]; ring

private theorem parityDim_insert_empty {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) : parityDim (insert ∅ ℱ) = parityDim ℱ := by
  have hsp : paritySpan ((insert ∅ ℱ : Finset (Finset α)) : Set (Finset α)) =
      paritySpan (ℱ : Set (Finset α)) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨W, hW, rfl⟩
      rw [mem_coe, mem_insert] at hW
      rcases hW with rfl | hW
      · rw [parityVec_empty]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨W, hW, rfl⟩
    · exact Submodule.span_mono fun _ ⟨W, hW, hv⟩ ↦ ⟨W, mem_insert_of_mem hW, hv⟩
  exact congrArg (fun M : Submodule _ _ ↦ Module.finrank (ZMod 2) M) hsp

/-- Composition Lemma (`lem:properties of composition of addressing and g`, `main.tex:1657`):
for `m ≥ 1` (`t = 2^m ≥ 2`) and any non-constant Boolean function `g : (κ → Bool) → Bool` (with
nonempty finite index type `κ`) such that some nonempty `S ⊆ κ` has `0 ≠ |ĝ(S)| ≤ |ĝ(∅)|`, the
function `f = AD_t ∘_target g = uniformComposedAddressing m g` satisfies:
* `r(f) = t * r(g) + m`,
* `k(f) = 1 + t^2 * (k(g) - 1)`,
* `k'(f) = t * k'(g)`,
* `k''(f) = t * k''(g)`,
* `δ(f) = δ(g)`. -/
public theorem composition_lemma {m : ℕ} (hm : 1 ≤ m) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {g : (κ → Bool) → Bool} (hnonconst : ∃ x y : κ → Bool, g x ≠ g y)
    (hS₀ : ∃ S : Finset κ, S ≠ ∅ ∧ boolFourierCoeff g S ≠ 0 ∧
      |boolFourierCoeff g S| ≤ |boolFourierCoeff g ∅|) :
    let t := 2 ^ m
    let f := uniformComposedAddressing m g
    rank f = t * rank g + m ∧
    sparsity f = 1 + t ^ 2 * (sparsity g - 1) ∧
    maxSuppEntropy f = (t : ℝ) * maxSuppEntropy g ∧
    maxRankEntropy f = (t : ℝ) * maxRankEntropy g ∧
    weight f = weight g := by
  intro t f
  rcases hS₀ with ⟨S₀, hS₀_ne, hS₀_nz, hS₀_le⟩
  have ht_ge2 : 2 ≤ t := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have ht_pos : (0 : ℝ) < t := by positivity
  have hg0_pos : 0 < |boolFourierCoeff g ∅| := lt_of_lt_of_le (abs_pos.2 hS₀_nz) hS₀_le
  have hg0_mem : (∅ : Finset κ) ∈ supp g := mem_boolSupport.2 (abs_pos.1 hg0_pos)
  have hS₀_mem : S₀ ∈ supp g := mem_boolSupport.2 hS₀_nz
  have hkg_ge2 : 2 ≤ sparsity g := by
    have hsub : ({∅, S₀} : Finset (Finset κ)) ⊆ supp g := by
      intro U hU
      simp only [mem_insert, mem_singleton] at hU
      rcases hU with rfl | rfl <;> assumption
    have hc := card_le_card hsub
    rw [card_pair hS₀_ne.symm] at hc
    exact hc
  have hrg_ge1 : 1 ≤ rank g := by
    have hr2 : 2 ≤ rank g :=
      two_le_fourierRank_of_one_lt_boolSparsity (f := g) (by change 1 < sparsity g; omega)
    omega
  let inlE : Fin m ↪ Fin m ⊕ ((Fin m → Bool) × κ) := ⟨Sum.inl, Sum.inl_injective⟩
  let inrE : (Fin m → Bool) → (κ ↪ Fin m ⊕ ((Fin m → Bool) × κ)) :=
    fun b ↦ ⟨fun j ↦ Sum.inr (b, j), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
  have hmem_inl : ∀ (b : Fin m → Bool) (S : Finset κ) (T : Finset (Fin m)) (i : Fin m),
      Sum.inl i ∈ T.map inlE ∪ S.map (inrE b) ↔ i ∈ T := by
    intro b S T i
    rw [mem_union, mem_map, mem_map]
    refine ⟨?_, fun hi ↦ Or.inl ⟨i, hi, rfl⟩⟩
    rintro (⟨i', hi', h⟩ | ⟨j', _, h⟩)
    · exact Sum.inl.inj h ▸ hi'
    · cases h
  have hmem_inr : ∀ (b : Fin m → Bool) (S : Finset κ) (T : Finset (Fin m))
      (b' : Fin m → Bool) (j : κ),
      Sum.inr (b', j) ∈ T.map inlE ∪ S.map (inrE b) ↔ b' = b ∧ j ∈ S := by
    intro b S T b' j
    rw [mem_union, mem_map, mem_map]
    refine ⟨?_, fun ⟨hb, hj⟩ ↦ Or.inr ⟨j, hj, by subst hb; rfl⟩⟩
    rintro (⟨i', _, h⟩ | ⟨j', hj', h⟩)
    · cases h
    · rcases Prod.mk.inj (Sum.inr.inj h) with ⟨rfl, rfl⟩
      exact ⟨rfl, hj'⟩
  -- Embedding (b, Sb, T) ↦ T ⊕ ({b} × Sb) for nonempty Sb
  let mkTerm : (Fin m → Bool) × {S : Finset κ // S ∈ (supp g).erase ∅} × Finset (Fin m) ↪
      Finset (Fin m ⊕ ((Fin m → Bool) × κ)) :=
    { toFun := fun ⟨b, Sb, T⟩ ↦ T.map inlE ∪ Sb.1.map (inrE b)
      inj' := by
        rintro ⟨b₁, ⟨S₁, hS₁⟩, T₁⟩ ⟨b₂, ⟨S₂, hS₂⟩, T₂⟩ heq
        have hT : T₁ = T₂ := by
          ext i
          have := Finset.ext_iff.1 heq (Sum.inl i)
          rwa [hmem_inl, hmem_inl] at this
        obtain ⟨j₁, hj₁⟩ := nonempty_iff_ne_empty.2 (ne_of_mem_erase hS₁)
        have hmem := (Finset.ext_iff.1 heq (Sum.inr (b₁, j₁))).1
          ((hmem_inr b₁ S₁ T₁ b₁ j₁).2 ⟨rfl, hj₁⟩)
        have hb : b₁ = b₂ := ((hmem_inr b₂ S₂ T₂ b₁ j₁).1 hmem).1
        subst hb hT
        have hS : S₁ = S₂ := by
          ext j
          have := Finset.ext_iff.1 heq (Sum.inr (b₁, j))
          simpa [hmem_inr] using this
        have hsub : (⟨S₁, hS₁⟩ : {S : Finset κ // S ∈ (supp g).erase ∅}) = ⟨S₂, hS₂⟩ :=
          Subtype.ext hS
        rw [hsub] }
  have habs_mkTerm : ∀ p, |boolFourierCoeff f (mkTerm p)| =
      |boolFourierCoeff g p.2.1.1| / (t : ℝ) := by
    rintro ⟨b, ⟨Sb, hSb⟩, T⟩
    have hSb_ne : Sb ≠ ∅ := ne_of_mem_erase hSb
    have hne0 : mkTerm (b, ⟨Sb, hSb⟩, T) ≠ ∅ := by
      obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 hSb_ne
      exact nonempty_iff_ne_empty.1 ⟨Sum.inr (b, j), (hmem_inr b Sb T b j).2 ⟨rfl, hj⟩⟩
    have hfc := fourierCoeff_uniformComposedAddressing m g (mkTerm (b, ⟨Sb, hSb⟩, T))
    dsimp only at hfc
    rw [ite_eq_right hne0] at hfc
    have hslice_x : (univ.filter fun i ↦ Sum.inl i ∈ mkTerm (b, ⟨Sb, hSb⟩, T)) = T := by
      ext i; simp only [mem_filter, mem_univ, true_and]; exact hmem_inl b Sb T i
    have hslice_b : ∀ b', (univ.filter fun j ↦ Sum.inr (b', j) ∈ mkTerm (b, ⟨Sb, hSb⟩, T)) =
        if b' = b then Sb else ∅ := by
      intro b'; ext j
      simp only [mem_filter, mem_univ, true_and]
      change Sum.inr (b', j) ∈ T.map inlE ∪ Sb.map (inrE b) ↔ _
      rw [hmem_inr]
      by_cases h : b' = b <;> simp [h]
    rw [hfc, sum_eq_single b]
    · simp only [hslice_x, hslice_b, ↓reduceIte]
      have hcond : Sb ≠ ∅ ∧ ∀ b', b' ≠ b → (if b' = b then Sb else ∅) = ∅ :=
        ⟨hSb_ne, fun b' hb' ↦ ite_eq_right hb'⟩
      rw [ite_eq_left hcond, abs_div, abs_mul, abs_chi, mul_one,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
      dsimp only [t]; push_cast; rfl
    · intro b' _ hb'
      refine ite_eq_right fun h ↦ h.1 ?_
      rw [hslice_b b', ite_eq_right hb']
    · simp
  have hfc_empty : boolFourierCoeff f ∅ = boolFourierCoeff g ∅ := by
    have hfc := fourierCoeff_uniformComposedAddressing m g ∅
    simpa using hfc
  have hsupp_eq : supp f = insert ∅ (univ.map mkTerm) := by
    ext W
    constructor
    · intro hW
      rw [mem_boolSupport] at hW
      by_cases hW0 : W = ∅
      · exact hW0 ▸ mem_insert_self _ _
      · refine mem_insert_of_mem ?_
        have hfc := fourierCoeff_uniformComposedAddressing m g W
        dsimp only at hfc
        rw [ite_eq_right hW0] at hfc
        rw [hfc] at hW
        obtain ⟨b, _, hb_nz⟩ := exists_ne_zero_of_sum_ne_zero hW
        split_ifs at hb_nz with hcond
        · let T := univ.filter fun i ↦ Sum.inl i ∈ W
          let Sb := univ.filter fun j ↦ Sum.inr (b, j) ∈ W
          have hSb_nz : boolFourierCoeff g Sb ≠ 0 := by
            intro h0; apply hb_nz; simp [Sb, h0]
          have hSb_mem : Sb ∈ (supp g).erase ∅ :=
            mem_erase.2 ⟨hcond.1, mem_boolSupport.2 hSb_nz⟩
          refine mem_map.2 ⟨(b, ⟨Sb, hSb_mem⟩, T), mem_univ _, ?_⟩
          ext (i | ⟨b', j⟩)
          · change Sum.inl i ∈ T.map inlE ∪ Sb.map (inrE b) ↔ _
            rw [hmem_inl]; simp [T]
          · change Sum.inr (b', j) ∈ T.map inlE ∪ Sb.map (inrE b) ↔ _
            rw [hmem_inr]
            by_cases hbb' : b' = b
            · subst hbb'; simp [Sb]
            · have hem := Finset.ext_iff.1 (hcond.2 b' hbb') j
              simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false] at hem
              simp [hbb', hem]
        · exact absurd rfl hb_nz
    · intro hW
      rw [mem_insert] at hW
      rcases hW with rfl | hW
      · rw [mem_boolSupport, hfc_empty]; exact abs_pos.1 hg0_pos
      · rw [mem_map] at hW
        rcases hW with ⟨p, _, rfl⟩
        rw [mem_boolSupport, ← abs_pos, habs_mkTerm]
        exact div_pos (abs_pos.2 (mem_boolSupport.1 (mem_of_mem_erase p.2.1.2))) ht_pos
  have h0_not_mem : (∅ : Finset (Fin m ⊕ ((Fin m → Bool) × κ))) ∉ univ.map mkTerm := by
    rw [mem_map]
    rintro ⟨⟨b, ⟨Sb, hSb⟩, T⟩, _, heq⟩
    obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 (ne_of_mem_erase hSb)
    have hmem : Sum.inr (b, j) ∈ mkTerm (b, ⟨Sb, hSb⟩, T) :=
      mem_union_right _ (mem_map.2 ⟨j, hj, rfl⟩)
    rw [heq] at hmem
    exact notMem_empty _ hmem
  -- 1. Sparsity: k(f) = 1 + t^2 * (k(g) - 1)
  have hsp : sparsity f = 1 + t ^ 2 * (sparsity g - 1) := by
    change #(supp f) = _
    rw [hsupp_eq, card_insert_of_notMem h0_not_mem, card_map, card_univ, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe,
      card_erase_of_mem hg0_mem, Fintype.card_finset, Fintype.card_fin]
    change t * ((sparsity g - 1) * t) + 1 = 1 + t ^ 2 * (sparsity g - 1)
    ring
  -- 2. Rank: r(f) = t * r(g) + m
  have hrank : rank f = t * rank g + m := by
    have himg : univ.map mkTerm = addressedFamily m (supp g) := by
      ext W
      simp only [addressedFamily, mem_map, mem_univ, true_and, mem_image, mem_product]
      constructor
      · rintro ⟨⟨b, ⟨S, hS⟩, T⟩, rfl⟩; exact ⟨(b, S, T), ⟨hS, trivial⟩, rfl⟩
      · rintro ⟨⟨b, S, T⟩, ⟨hS, _⟩, rfl⟩; exact ⟨(b, ⟨S, hS⟩, T), rfl⟩
    change parityDim (supp f) = t * rank g + m
    rw [hsupp_eq, himg, parityDim_insert_empty]
    exact parityDim_addressedFamily m (supp g) ⟨S₀, hS₀_mem, hS₀_ne⟩
  -- 3. Max-supp-entropy: k'(f) = t * k'(g)
  have hk' : maxSuppEntropy f = (t : ℝ) * maxSuppEntropy g := by
    have hk'g_pos := maxSuppEntropy_pos g
    rw [maxSuppEntropy_eq_iff (mul_pos ht_pos hk'g_pos)]
    obtain ⟨Sm, hSm, hSme⟩ := exists_mem_supp_maxSuppEntropy g
    have hSm_abs : |boolFourierCoeff g Sm| = 1 / maxSuppEntropy g := by
      rw [← hSme, one_div_one_div]
    -- Show there exists a NONEMPTY Sm' ∈ supp g achieving 1 / k'(g)
    have hex_ne : ∃ Sm' ∈ (supp g).erase ∅, |boolFourierCoeff g Sm'| = 1 / maxSuppEntropy g := by
      by_cases hSm0 : Sm = ∅
      · subst hSm0
        refine ⟨S₀, mem_erase.2 ⟨hS₀_ne, hS₀_mem⟩, le_antisymm ?_
          (one_div_maxSuppEntropy_le_abs hS₀_mem)⟩
        exact hS₀_le.trans hSm_abs.le
      · exact ⟨Sm, mem_erase.2 ⟨hSm0, hSm⟩, hSm_abs⟩
    rcases hex_ne with ⟨Sm', hSm', hSm'_abs⟩
    refine ⟨fun W hW ↦ ?_, mkTerm (allPlus m, ⟨Sm', hSm'⟩, ∅), ?_, ?_⟩
    · rw [hsupp_eq, mem_insert] at hW
      rcases hW with rfl | hW
      · rw [hfc_empty]
        have h1 : 1 / ((t : ℝ) * maxSuppEntropy g) ≤ 1 / maxSuppEntropy g :=
          one_div_le_one_div_of_le hk'g_pos
            (le_mul_of_one_le_left hk'g_pos.le (by exact_mod_cast (by omega : 1 ≤ t)))
        exact h1.trans (one_div_maxSuppEntropy_le_abs hg0_mem)
      · rw [mem_map] at hW
        rcases hW with ⟨p, _, rfl⟩
        rw [habs_mkTerm]
        have hlb := one_div_maxSuppEntropy_le_abs (mem_of_mem_erase p.2.1.2)
        calc 1 / ((t : ℝ) * maxSuppEntropy g)
            = (1 / maxSuppEntropy g) / (t : ℝ) := by
              rw [one_div, mul_inv, mul_comm, div_eq_mul_inv, one_div]
          _ ≤ |boolFourierCoeff g p.2.1.1| / (t : ℝ) := div_le_div_of_nonneg_right hlb ht_pos.le
    · rw [hsupp_eq]; exact mem_insert_of_mem (mem_map.2 ⟨_, mem_univ _, rfl⟩)
    · rw [habs_mkTerm, hSm'_abs, div_div, mul_comm]
  -- 4. Max-rank-entropy: k''(f) = t * k''(g)
  have hk'' : maxRankEntropy f = (t : ℝ) * maxRankEntropy g := by
    obtain ⟨hk''g_ge1, hk''g_dim, hk''g_lt, _⟩ := maxRankEntropy_spec hrg_ge1
    have hk''g_pos : 0 < maxRankEntropy g := lt_of_lt_of_le zero_lt_one hk''g_ge1
    have hls_sub : ∀ θ : ℝ, 0 < θ →
        addressedFamily m (largeSpectrum g θ) ⊆ largeSpectrum f ((t : ℝ) * θ) ∧
        largeSpectrum f ((t : ℝ) * θ) ⊆ insert ∅ (addressedFamily m (largeSpectrum g θ)) := by
      intro θ hθ
      have hmem_iff : ∀ p, mkTerm p ∈ largeSpectrum f ((t : ℝ) * θ) ↔
          p.2.1.1 ∈ largeSpectrum g θ := by
        intro p
        rw [mem_largeSpectrum, mem_largeSpectrum, habs_mkTerm]
        have heq : 1 / ((t : ℝ) * θ) = (1 / θ) / (t : ℝ) := by
          rw [div_div, mul_comm]
        rw [heq, div_le_div_iff_of_pos_right ht_pos]
      refine ⟨?_, ?_⟩
      · intro W hW
        rw [addressedFamily, mem_image] at hW
        rcases hW with ⟨⟨b, S, T⟩, hmem, rfl⟩
        simp only [mem_product, mem_univ, true_and] at hmem
        have hSs : S ∈ (supp g).erase ∅ :=
          mem_erase.2 ⟨ne_of_mem_erase hmem.1,
            largeSpectrum_subset_boolSupport hθ (mem_of_mem_erase hmem.1)⟩
        exact (hmem_iff (b, ⟨S, hSs⟩, T)).2 (mem_of_mem_erase hmem.1)
      · intro W hW
        have hWs : W ∈ supp f := largeSpectrum_subset_boolSupport (mul_pos ht_pos hθ) hW
        rw [hsupp_eq, mem_insert] at hWs
        rcases hWs with rfl | hWs
        · exact mem_insert_self _ _
        · refine mem_insert_of_mem ?_
          rw [mem_map] at hWs
          rcases hWs with ⟨⟨b, ⟨S, hSs⟩, T⟩, _, rfl⟩
          have hSg : S ∈ largeSpectrum g θ := (hmem_iff (b, ⟨S, hSs⟩, T)).1 hW
          exact mem_image.2 ⟨(b, S, T), by simp [ne_of_mem_erase hSs, hSg], rfl⟩
    refine maxRankEntropy_eq_of_bounds (mul_pos ht_pos hk''g_pos) ?_ fun φ hφ hlt ↦ ?_
    · have hex_ne : ∃ U ∈ largeSpectrum g (maxRankEntropy g), U ≠ ∅ := by
        by_contra hall
        push Not at hall
        have hd0 : parityDim (largeSpectrum g (maxRankEntropy g)) = 0 :=
          parityDim_eq_zero_iff.2 fun U hU ↦ mem_singleton.2 (hall U hU)
        omega
      have ⟨hsub1, _⟩ := hls_sub (maxRankEntropy g) hk''g_pos
      have hd := parityDim_addressedFamily m (largeSpectrum g (maxRankEntropy g)) hex_ne
      rw [hk''g_dim] at hd
      apply le_antisymm
      · exact parityDim_mono (largeSpectrum_subset_boolSupport (mul_pos ht_pos hk''g_pos))
      · rw [hrank]; change t * rank g + m ≤ _; rw [← hd]; exact parityDim_mono hsub1
    · let θ : ℝ := φ / (t : ℝ)
      have hθ_pos : 0 < θ := div_pos hφ ht_pos
      have hθ_lt : θ < maxRankEntropy g := (div_lt_iff₀ ht_pos).2 (by linarith)
      have hφ_eq : φ = (t : ℝ) * θ := by simp [θ, mul_div_cancel₀ _ ht_pos.ne']
      rw [hφ_eq]
      have ⟨_, hsub2⟩ := hls_sub θ hθ_pos
      have hdg_lt : parityDim (largeSpectrum g θ) < rank g := hk''g_lt θ hθ_pos hθ_lt
      by_cases hex_ne : ∃ U ∈ largeSpectrum g θ, U ≠ ∅
      · have hle : parityDim (largeSpectrum f ((t : ℝ) * θ)) ≤
            t * parityDim (largeSpectrum g θ) + m :=
          calc parityDim (largeSpectrum f ((t : ℝ) * θ))
              ≤ parityDim (insert ∅ (addressedFamily m (largeSpectrum g θ))) := parityDim_mono hsub2
            _ = parityDim (addressedFamily m (largeSpectrum g θ)) := parityDim_insert_empty _
            _ = t * parityDim (largeSpectrum g θ) + m :=
                parityDim_addressedFamily m (largeSpectrum g θ) hex_ne
        rw [hrank]
        have : t * parityDim (largeSpectrum g θ) < t * rank g :=
          Nat.mul_lt_mul_of_pos_left hdg_lt (by omega)
        omega
      · push Not at hex_ne
        have hem : (largeSpectrum g θ).erase ∅ = ∅ := by
          ext U; simp only [mem_erase, notMem_empty, iff_false, not_and']
          intro hU; exact not_not.2 (hex_ne U hU)
        have hsub0 : largeSpectrum f ((t : ℝ) * θ) ⊆ {∅} :=
          fun W hW ↦ by simpa [addressedFamily, hem] using hsub2 hW
        rw [parityDim_eq_zero_iff.2 hsub0, hrank]
        omega
  -- 5. Weight: δ(f) = δ(g)
  have hwt : weight f = weight g := by
    have h1 := fourierCoeff_empty_eq_one_sub_two_weight f
    have h2 := fourierCoeff_empty_eq_one_sub_two_weight g
    linarith
  have _ := hnonconst
  exact ⟨hrank, hsp, hk', hk'', hwt⟩

end ComposedAddressingFourier

end Papers.arxiv_2012_02335
