module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jincheng Dai, Jinnan Piao, Kai Niu,
   "Progressive Rate-Filling: A Framework for Agile Construction of Multilevel Polar-Coded
   Modulation", arXiv:2011.10308 (v1), https://arxiv.org/abs/2011.10308. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2011_10308.ModulationPartitionDefs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multilevel Polar-Coded Modulation: Capacity Preservation and Stage-2 Channel Polarization

This module completes the formalization of Section II of Dai, Piao, and Niu,
*Progressive Rate-Filling: A Framework for Agile Construction of Multilevel Polar-Coded
Modulation* (`arXiv:2011.10308v1`), building on `ModulationPartitionDefs`:

1. **Capacity preservation of the Modulation Partition (Eq. (2))**: telescoping conditional entropy
   proof (`prefixCondEntropy`, `bitSubchannel_symCapacity_eq_sub`,
   `sum_bitSubchannel_symCapacity_eq`) and conditional mutual information chain
   (`modulationJointMeasure`, `bitSubchannel_symCapacity_eq_condMutualInfo`,
   `modulationPartition_mutualInformation_chain`).
2. **Stage 2 — Binary Channel Polarization Transform**: two-stage MLC-PCM bit polarized subchannels
   $W_k^{(i)}$ (`mlcPolarizedSubchannel`, Eq. (3)), capacity
   conservation (`sum_mlcPolarizedSubchannel_symCapacity_eq`), and MLC-PCM information/frozen sets
   and coding rates (`frozenSet`, `totalInfoBits`, `componentRate`, `sumRate`, `totalCodingRate`,
   `finrank_componentPolarCode`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2011_10308

section ModulationPartitionCapacity

variable {X Y : Type*} [Fintype Y] {m : ℕ}

private lemma sum_snocBit {k : ℕ} (g : (Fin (k + 1) → ZMod 2) → ℝ) :
    (∑ bPre : Fin k → ZMod 2, ∑ bk : ZMod 2, g (snocBit bPre bk)) =
      ∑ b : Fin (k + 1) → ZMod 2, g b := by
  rw [← (snocBitEquiv k).sum_comp, Fintype.sum_prod_type]; rfl

/-- Average conditional output Shannon entropy (in nats) at prefix depth `r ≤ m`:
$\frac{1}{2^r} \sum_{b_1^r \in \{0, 1\}^r} H_{\mathbb{R}}(\Pr(\cdot \mid b_1^r))$. -/
def prefixCondEntropy (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X)
    {r : ℕ} (hr : r ≤ m) : ℝ :=
  (1 / (2 : ℝ) ^ r) * ∑ b : Fin r → ZMod 2, pmfShannonEntropyReal (prefixChannel W φ hr b)

/-- Definitional unfolding of `prefixCondEntropy`. -/
lemma prefixCondEntropy_def (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X)
    {r : ℕ} (hr : r ≤ m) :
    prefixCondEntropy W φ hr =
      (1 / (2 : ℝ) ^ r) * ∑ b : Fin r → ZMod 2, pmfShannonEntropyReal (prefixChannel W φ hr b) := by
  rfl

private lemma sum_negMulLog_const_mul (q : PMF Y) (c : ℝ) :
    (∑ y : Y, Real.negMulLog (c * (q y).toReal)) =
      c * pmfShannonEntropyReal q + Real.negMulLog c := by
  have hpt : ∀ y : Y, Real.negMulLog (c * (q y).toReal) =
      (q y).toReal * Real.negMulLog c + c * Real.negMulLog (q y).toReal :=
    fun y ↦ Real.negMulLog_mul c (q y).toReal
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, q.sum_toReal_eq_one, one_mul,
    ← Finset.mul_sum, ← pmfShannonEntropyReal_def, add_comm]

/-- Telescoping difference representation of the $k$-th bit subchannel capacity:
$I(W_k) = (\mathrm{prefixCondEntropy}_k - \mathrm{prefixCondEntropy}_{k+1}) / \log 2$. -/
theorem bitSubchannel_symCapacity_eq_sub (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X)
    (k : Fin m) :
    symCapacity (bitSubchannel W φ k) =
      (prefixCondEntropy W φ (by omega : k.val ≤ m) -
        prefixCondEntropy W φ k.is_lt) / Real.log 2 := by
  rw [symCapacity_def, channelMutualInfo_def]; congr 1
  set c : ℝ := 1 / (2 : ℝ) ^ k.val
  have hout : pmfShannonEntropyReal (channelOutputPMF (PMF.uniformFintype (ZMod 2))
      (bitSubchannel W φ k)) =
      prefixCondEntropy W φ (by omega : k.val ≤ m) + (2 : ℝ) ^ k.val * Real.negMulLog c := by
    rw [← symOutputPMF_def, pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
    have hpt : ∀ (bPre : Fin k.val → ZMod 2) (y : Y),
        (symOutputPMF (bitSubchannel W φ k) (y, bPre)).toReal =
          c * (prefixChannel W φ (by omega) bPre y).toReal :=
      fun bPre y ↦ toReal_symOutputPMF_bitSubchannel_apply W φ k y bPre
    simp_rw [hpt]
    have hrow : ∀ bPre : Fin k.val → ZMod 2,
        (∑ y : Y, Real.negMulLog (c * (prefixChannel W φ (by omega) bPre y).toReal)) =
          c * pmfShannonEntropyReal (prefixChannel W φ (by omega) bPre) + Real.negMulLog c :=
      fun bPre ↦ sum_negMulLog_const_mul (prefixChannel W φ (by omega) bPre) c
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card 2,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rfl
  have hcond :
      (∑ bk : ZMod 2, (PMF.uniformFintype (ZMod 2) bk).toReal *
        pmfShannonEntropyReal (bitSubchannel W φ k bk)) =
      prefixCondEntropy W φ k.is_lt + (2 : ℝ) ^ k.val * Real.negMulLog c := by
    have hbk : ∀ bk : ZMod 2,
        pmfShannonEntropyReal (bitSubchannel W φ k bk) =
          (c * ∑ bPre : Fin k.val → ZMod 2,
            pmfShannonEntropyReal (prefixChannel W φ k.is_lt (snocBit bPre bk))) +
          (2 : ℝ) ^ k.val * Real.negMulLog c := fun bk ↦ by
      rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
      have hpt : ∀ (bPre : Fin k.val → ZMod 2) (y : Y),
          (bitSubchannel W φ k bk (y, bPre)).toReal =
            c * (prefixChannel W φ k.is_lt (snocBit bPre bk) y).toReal :=
        fun bPre y ↦ toReal_bitSubchannel_apply_eq_prefix W φ k bk y bPre
      simp_rw [hpt]
      have hrow : ∀ bPre : Fin k.val → ZMod 2,
          (∑ y : Y, Real.negMulLog (c * (prefixChannel W φ k.is_lt (snocBit bPre bk) y).toReal)) =
            c * pmfShannonEntropyReal (prefixChannel W φ k.is_lt (snocBit bPre bk)) +
              Real.negMulLog c :=
        fun bPre ↦ sum_negMulLog_const_mul (prefixChannel W φ k.is_lt (snocBit bPre bk)) c
      simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card 2,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [PMF.uniformFintype_apply, ZMod.card 2, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, hbk, mul_add, Finset.sum_add_distrib]
    have hconst : (∑ _bk : ZMod 2, (2 : ℝ)⁻¹ * ((2 : ℝ) ^ k.val * Real.negMulLog c)) =
        (2 : ℝ) ^ k.val * Real.negMulLog c := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card 2, nsmul_eq_mul, Nat.cast_ofNat]; ring
    rw [hconst]; congr 1
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
    have hsnoc_sum :
        (∑ bk : ZMod 2, ∑ bPre : Fin k.val → ZMod 2,
          pmfShannonEntropyReal (prefixChannel W φ k.is_lt (snocBit bPre bk))) =
        ∑ b : Fin (k.val + 1) → ZMod 2, pmfShannonEntropyReal (prefixChannel W φ k.is_lt b) := by
      rw [Finset.sum_comm]
      exact sum_snocBit fun b ↦ pmfShannonEntropyReal (prefixChannel W φ k.is_lt b)
    rw [hsnoc_sum, prefixCondEntropy_def]; congr 1
    dsimp [c]; rw [pow_succ', one_div, one_div, mul_inv]
  rw [hout, hcond]; ring

private lemma prefixCondEntropy_zero [Fintype X] [Nonempty X]
    (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) ≃ X) :
    prefixCondEntropy W φ (Nat.zero_le m) = pmfShannonEntropyReal (symOutputPMF W) := by
  rw [prefixCondEntropy_def, pow_zero, div_one, one_mul,
    Fintype.sum_subsingleton _ (0 : Fin 0 → ZMod 2)]
  congr 1
  ext y
  rw [← ENNReal.toReal_eq_toReal_iff' ((prefixChannel W φ (Nat.zero_le m) 0).apply_ne_top y)
    ((symOutputPMF W).apply_ne_top y), ← prefixTransProb_def,
    prefixTransProb_eq_sum, toReal_symOutputPMF_apply]
  have hcard : (Fintype.card X : ℝ) = (2 : ℝ) ^ m := by
    rw [← Fintype.card_congr φ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ZMod.card 2, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard]
  change (1 / (2 : ℝ) ^ m) *
      (∑ bSuf : Fin (m - 0) → ZMod 2,
        (W (φ (bitPrefixSuffixEquiv (Nat.zero_le m) (0, bSuf))) y).toReal) =
    ∑ x : X, (1 / (2 : ℝ) ^ m) * (W x y).toReal
  rw [Finset.mul_sum]
  let e0 : (Fin (m - 0) → ZMod 2) ≃ X :=
    (Equiv.arrowCongr (finCongr (Nat.sub_zero m)) (Equiv.refl (ZMod 2))).trans φ
  rw [← e0.sum_comp]
  refine Finset.sum_congr rfl fun bSuf _ ↦ ?_
  congr 3

private lemma prefixCondEntropy_self [Fintype X] [Nonempty X]
    (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) ≃ X) :
    prefixCondEntropy W φ le_rfl =
      ∑ x : X, (PMF.uniformFintype X x).toReal * pmfShannonEntropyReal (W x) := by
  rw [prefixCondEntropy_def, Finset.mul_sum, ← φ.sum_comp]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hcard : (Fintype.card X : ℝ) = (2 : ℝ) ^ m := by
    rw [← Fintype.card_congr φ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ZMod.card 2, Nat.cast_pow, Nat.cast_ofNat]
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard, one_div]
  congr 1
  have _ : IsEmpty (Fin (m - m)) := ⟨fun i ↦ by have := i.isLt; omega⟩
  let _ : Unique (Fin (m - m) → ZMod 2) := Pi.uniqueOfIsEmpty _
  have hch : prefixChannel W φ le_rfl b = W (φ b) := by
    ext y
    rw [prefixChannel_def, PMF.bind_apply, tsum_fintype,
      Fintype.sum_subsingleton _ (0 : Fin (m - m) → ZMod 2),
      PMF.uniformFintype_apply, Fintype.card_unique, Nat.cast_one, inv_one, one_mul]
    have harg : bitPrefixSuffixEquiv le_rfl (b, (0 : Fin (m - m) → ZMod 2)) = b := by
      ext i; exact bitPrefixSuffixEquiv_apply_lt le_rfl b _ i i.isLt
    rw [harg]
  rw [hch]

/-- **Capacity preservation of the order-$m$ Modulation Partition** (Eq. (2)):
$\sum_{k=1}^m I(W_k) = I(W)$ for any symbol mapping bijection
$\varphi : (\mathrm{Fin}\,m \to \mathrm{ZMod}\,2) \simeq X$. -/
theorem sum_bitSubchannel_symCapacity_eq [Fintype X] [Nonempty X]
    (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) ≃ X) :
    (∑ k : Fin m, symCapacity (bitSubchannel W φ k)) = symCapacity W := by
  simp_rw [bitSubchannel_symCapacity_eq_sub, ← Finset.sum_div]
  let f : ℕ → ℝ := fun r ↦ if hr : r ≤ m then prefixCondEntropy W φ hr else 0
  have hf : ∀ r (hr : r ≤ m), f r = prefixCondEntropy W φ hr := fun r hr ↦ dite_eq_left hr
  have hterm : ∀ k : Fin m,
      prefixCondEntropy W φ (by omega : k.val ≤ m) - prefixCondEntropy W φ k.is_lt =
        f k.val - f (k.val + 1) := fun k ↦ by
    rw [hf k.val (by omega), hf (k.val + 1) k.is_lt]
  simp_rw [hterm]
  have htel : (∑ k : Fin m, (f k.val - f (k.val + 1))) = f 0 - f m :=
    (Fin.sum_univ_eq_sum_range (fun r ↦ f r - f (r + 1)) m).trans (Finset.sum_range_sub' f m)
  rw [htel, hf 0 (Nat.zero_le m), hf m le_rfl, prefixCondEntropy_zero, prefixCondEntropy_self,
    symCapacity_def, channelMutualInfo_def, symOutputPMF_def]

end ModulationPartitionCapacity

/-! ### Conditional mutual information link for Eq. (2) -/

section ConditionalMutualInfoLink

variable {X Y : Type*} [MeasurableSpace Y] {m : ℕ}

/-- Joint probability measure of `(B₁^m, Y)` on `(Fin m → ZMod 2) × Y` induced by uniform input
bits `B₁^m` and channel `W (φ B₁^m)`. -/
def modulationJointMeasure (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) :
    Measure ((Fin m → ZMod 2) × Y) :=
  (channelJointPMF (PMF.uniformFintype (Fin m → ZMod 2)) (fun b ↦ W (φ b))).toMeasure

/-- Definitional unfolding of `modulationJointMeasure`. -/
lemma modulationJointMeasure_def (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) :
    modulationJointMeasure W φ =
      (channelJointPMF (PMF.uniformFintype (Fin m → ZMod 2)) (fun b ↦ W (φ b))).toMeasure := by
  rfl

/-- `modulationJointMeasure W φ` is a probability measure. -/
theorem isProbabilityMeasure_modulationJointMeasure (W : DiscreteChannel X Y)
    (φ : (Fin m → ZMod 2) → X) :
    IsProbabilityMeasure (modulationJointMeasure W φ) := by
  rw [modulationJointMeasure_def]; infer_instance

private lemma modulationJointMeasure_map_prefix_apply [Finite Y] [MeasurableSingletonClass Y]
    (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) {r : ℕ} (hr : r ≤ m) (y : Y)
    (bPre : Fin r → ZMod 2) :
    ((modulationJointMeasure W φ).map
        (fun ω : (Fin m → ZMod 2) × Y ↦
          (ω.2, fun j : Fin r ↦ ω.1 ⟨j.val, lt_of_lt_of_le j.isLt hr⟩))).real {(y, bPre)} =
      (1 / (2 : ℝ) ^ r) * prefixTransProb W φ hr bPre y := by
  classical
  have := Fintype.ofFinite Y
  let g : (Fin m → ZMod 2) × Y → Y × (Fin r → ZMod 2) :=
    fun ω ↦ (ω.2, fun j : Fin r ↦ ω.1 ⟨j.val, lt_of_lt_of_le j.isLt hr⟩)
  have hg : Measurable g := Measurable.of_discrete
  rw [Measure.real_def, Measure.map_apply hg (measurableSet_singleton _),
    modulationJointMeasure_def, PMF.toMeasure_apply_fintype]
  have hpre :
      (∑ ω : (Fin m → ZMod 2) × Y,
          (g ⁻¹' {(y, bPre)}).indicator
            (fun ω ↦ channelJointPMF (PMF.uniformFintype (Fin m → ZMod 2))
              (fun b ↦ W (φ b)) ω) ω) =
        ∑ bSuf : Fin (m - r) → ZMod 2,
          ((2 : ℝ≥0∞) ^ m)⁻¹ * W (φ (bitPrefixSuffixEquiv hr (bPre, bSuf))) y := by
    rw [Fintype.sum_prod_type, ← (bitPrefixSuffixEquiv hr).sum_comp, Fintype.sum_prod_type]
    have houter : ∀ bPre' : Fin r → ZMod 2,
        (∑ bSuf : Fin (m - r) → ZMod 2, ∑ y' : Y,
          (g ⁻¹' {(y, bPre)}).indicator
            (fun ω ↦ channelJointPMF (PMF.uniformFintype (Fin m → ZMod 2))
              (fun b ↦ W (φ b)) ω) (bitPrefixSuffixEquiv hr (bPre', bSuf), y')) =
        if bPre' = bPre then
          ∑ bSuf : Fin (m - r) → ZMod 2,
            ((2 : ℝ≥0∞) ^ m)⁻¹ * W (φ (bitPrefixSuffixEquiv hr (bPre, bSuf))) y
        else 0 := fun bPre' ↦ by
      split_ifs with hEq
      · subst hEq
        refine Finset.sum_congr rfl fun bSuf _ ↦ ?_
        rw [Finset.sum_eq_single y]
        · have hmem : (bitPrefixSuffixEquiv hr (bPre', bSuf), y) ∈ g ⁻¹' {(y, bPre')} := by
            simp only [Set.mem_preimage, Set.mem_singleton_iff, g, Prod.mk.injEq, true_and]
            ext j
            exact bitPrefixSuffixEquiv_apply_lt hr bPre' bSuf ⟨j.val, lt_of_lt_of_le j.isLt hr⟩
              j.isLt
          rw [Set.indicator_of_mem hmem, channelJointPMF_apply, PMF.uniformFintype_apply,
            Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card 2,
            Nat.cast_pow, Nat.cast_ofNat]
        · intro y' _ hy'
          have hnot : (bitPrefixSuffixEquiv hr (bPre', bSuf), y') ∉ g ⁻¹' {(y, bPre')} := by
            simp only [Set.mem_preimage, Set.mem_singleton_iff, g, Prod.mk.injEq, not_and]
            intro hy_eq; exact absurd hy_eq hy'
          exact Set.indicator_of_notMem hnot _
        · intro hy; exact False.elim (hy (Finset.mem_univ _))
      · refine Finset.sum_eq_zero fun bSuf _ ↦ Finset.sum_eq_zero fun y' _ ↦ ?_
        have hnot : (bitPrefixSuffixEquiv hr (bPre', bSuf), y') ∉ g ⁻¹' {(y, bPre)} := by
          simp only [Set.mem_preimage, Set.mem_singleton_iff, g, Prod.mk.injEq, not_and]
          intro _ hfun; apply hEq; ext j
          have hj := congrFun hfun j
          rw [bitPrefixSuffixEquiv_apply_lt hr bPre' bSuf ⟨j.val, lt_of_lt_of_le j.isLt hr⟩
            j.isLt] at hj
          exact hj
        exact Set.indicator_of_notMem hnot _
    simp_rw [houter]
    simp
  rw [hpre, ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _),
    prefixTransProb_eq_sum]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  rw [← Finset.mul_sum, ← mul_assoc]
  congr 1
  have hpow : r + (m - r) = m := Nat.add_sub_of_le hr
  rw [one_div, one_div, ← mul_inv, ← pow_add, hpow]

private lemma condEntropyRVReal_prefix_eq [Fintype Y] [MeasurableSingletonClass Y]
    (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) {r : ℕ} (hr : r ≤ m) :
    condEntropyRVReal Prod.snd
        (fun ω : (Fin m → ZMod 2) × Y ↦ fun j : Fin r ↦ ω.1 ⟨j.val, lt_of_lt_of_le j.isLt hr⟩)
        (modulationJointMeasure W φ) =
      prefixCondEntropy W φ hr := by
  classical
  have : IsProbabilityMeasure (modulationJointMeasure W φ) :=
    isProbabilityMeasure_modulationJointMeasure W φ
  let fPre : (Fin m → ZMod 2) × Y → (Fin r → ZMod 2) :=
    fun ω j ↦ ω.1 ⟨j.val, lt_of_lt_of_le j.isLt hr⟩
  let ρ : Measure (Y × (Fin r → ZMod 2)) :=
    (modulationJointMeasure W φ).map fun ω ↦ (ω.2, fPre ω)
  have hρ_apply : ∀ (y : Y) (bPre : Fin r → ZMod 2),
      ρ.real {(y, bPre)} = (1 / (2 : ℝ) ^ r) * prefixTransProb W φ hr bPre y :=
    fun y bPre ↦ modulationJointMeasure_map_prefix_apply W φ hr y bPre
  have hρ_snd : ∀ bPre : Fin r → ZMod 2, ρ.snd.real {bPre} = 1 / (2 : ℝ) ^ r := fun bPre ↦ by
    have hsum : ρ.snd.real {bPre} = ∑ y : Y, ρ.real {(y, bPre)} := by
      have hdisj : (Prod.snd ⁻¹' {bPre} : Set (Y × (Fin r → ZMod 2))) =
          ⋃ y : Y, {(y, bPre)} := by
        ext ⟨y, b⟩; simp [eq_comm]
      rw [Measure.real_def, Measure.snd_apply (measurableSet_singleton _), hdisj,
        measure_iUnion (fun y₁ y₂ h ↦ by simp [h]) (fun _ ↦ measurableSet_singleton _),
        tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
      rfl
    rw [hsum]
    simp_rw [hρ_apply, ← Finset.mul_sum, prefixTransProb_def]
    rw [(prefixChannel W φ hr bPre).sum_toReal_eq_one, mul_one]
  rw [condEntropyRVReal_def, condEntropyReal_def, prefixCondEntropy_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun bPre _ ↦ ?_
  rw [pmfShannonEntropyReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hc_ne : (1 / (2 : ℝ) ^ r) ≠ 0 := by positivity
  rw [show ((modulationJointMeasure W φ).map fun ω ↦ (ω.2, fPre ω)) = ρ from rfl,
    hρ_apply y bPre, hρ_snd bPre, ← div_div, div_self hc_ne]
  simp only [one_div, Real.log_inv, Real.negMulLog, prefixTransProb_def]
  ring

/-- **Pointwise Eq. (2) identity**: for each level $k \in \{1, \dots, m\}$, the symmetric capacity
$I(W_k)$ (in bits) of the $k$-th bit subchannel equals the conditional mutual information
$I_2(B_k; Y \mid B_1, \dots, B_{k-1})$ computed via canonical
`InformationTheory.condMutualInfoRVReal` under `modulationJointMeasure W φ`. -/
theorem bitSubchannel_symCapacity_eq_condMutualInfo [Fintype Y] [MeasurableSingletonClass Y]
    (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (k : Fin m) :
    symCapacity (bitSubchannel W φ k) =
      condMutualInfoRVReal
        (fun ω : (Fin m → ZMod 2) × Y ↦ ω.1 k)
        Prod.snd
        (fun ω : (Fin m → ZMod 2) × Y ↦ fun j : Fin k.val ↦ ω.1 ⟨j.val, lt_trans j.isLt k.isLt⟩)
        (modulationJointMeasure W φ) / Real.log 2 := by
  have : IsProbabilityMeasure (modulationJointMeasure W φ) :=
    isProbabilityMeasure_modulationJointMeasure W φ
  let P := modulationJointMeasure W φ
  let Bk : (Fin m → ZMod 2) × Y → ZMod 2 := fun ω ↦ ω.1 k
  let Bpre : (Fin m → ZMod 2) × Y → (Fin k.val → ZMod 2) :=
    fun ω j ↦ ω.1 ⟨j.val, lt_trans j.isLt k.isLt⟩
  let BpreSucc : (Fin m → ZMod 2) × Y → (Fin (k.val + 1) → ZMod 2) :=
    fun ω j ↦ ω.1 ⟨j.val, lt_of_lt_of_le j.isLt k.is_lt⟩
  have hcomm := condMutualInfoRVReal_comm (U := Bk) (V := Prod.snd) (W := Bpre) (P := P)
    Measurable.of_discrete.aemeasurable measurable_snd.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hsub := condMutualInfoRVReal_eq_cond_sub (U := Prod.snd) (V := Bk) (W := Bpre) (P := P)
    measurable_snd.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  let e : (ZMod 2 × (Fin k.val → ZMod 2)) ≃ᵐ (Fin (k.val + 1) → ZMod 2) :=
    { toEquiv := (Equiv.prodComm (ZMod 2) (Fin k.val → ZMod 2)).trans (snocBitEquiv k.val)
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hcomp : (e ∘ fun ω ↦ (Bk ω, Bpre ω)) = BpreSucc := by
    ext ω j
    change snocBit (Bpre ω) (Bk ω) j = BpreSucc ω j
    by_cases hj : j.val < k.val
    · rw [snocBit_apply_lt _ _ _ hj]
    · rw [snocBit_apply_eq _ _ _ hj]
      have hjk : j.val = k.val := by omega
      exact congrArg ω.1 (Fin.ext hjk.symm)
  have hcond_succ :
      condEntropyRVReal Prod.snd (fun ω ↦ (Bk ω, Bpre ω)) P =
        condEntropyRVReal Prod.snd BpreSucc P := by
    rw [← hcomp]
    exact (condEntropyRVReal_comp_equiv_right e measurable_snd.aemeasurable
      (Measurable.of_discrete.prodMk Measurable.of_discrete).aemeasurable).symm
  rw [bitSubchannel_symCapacity_eq_sub, hcomm, hsub, hcond_succ,
    condEntropyRVReal_prefix_eq W φ (by omega : k.val ≤ m),
    condEntropyRVReal_prefix_eq W φ k.is_lt]

/-- **Full Eq. (2) mutual information chain**:
for any symbol mapping bijection $\varphi : (\mathrm{Fin}\,m \to \mathrm{ZMod}\,2) \simeq X$,
$$\sum_{k=1}^m I(W_k) = \sum_{k=1}^m I_2(B_k; Y \mid B_1, \dots, B_{k-1}) = I_2(X; Y) = I(W).$$ -/
theorem modulationPartition_mutualInformation_chain [Fintype X] [Nonempty X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) ≃ X) :
    (∑ k : Fin m, symCapacity (bitSubchannel W φ k)) =
        (∑ k : Fin m, condMutualInfoRVReal
          (fun ω : (Fin m → ZMod 2) × Y ↦ ω.1 k)
          Prod.snd
          (fun ω : (Fin m → ZMod 2) × Y ↦ fun j : Fin k.val ↦ ω.1 ⟨j.val, lt_trans j.isLt k.isLt⟩)
          (modulationJointMeasure W φ) / Real.log 2) ∧
      (∑ k : Fin m, condMutualInfoRVReal
          (fun ω : (Fin m → ZMod 2) × Y ↦ ω.1 k)
          Prod.snd
          (fun ω : (Fin m → ZMod 2) × Y ↦ fun j : Fin k.val ↦ ω.1 ⟨j.val, lt_trans j.isLt k.isLt⟩)
          (modulationJointMeasure W φ) / Real.log 2) =
        (mutualInfoRV (fun ω : (Fin m → ZMod 2) × Y ↦ φ ω.1) Prod.snd
          (modulationJointMeasure W φ)).toReal / Real.log 2 ∧
      (mutualInfoRV (fun ω : (Fin m → ZMod 2) × Y ↦ φ ω.1) Prod.snd
          (modulationJointMeasure W φ)).toReal / Real.log 2 =
        symCapacity W := by
  have : IsProbabilityMeasure (modulationJointMeasure W φ) :=
    isProbabilityMeasure_modulationJointMeasure W φ
  have h1 :
      (∑ k : Fin m, symCapacity (bitSubchannel W φ k)) =
        ∑ k : Fin m, condMutualInfoRVReal
          (fun ω : (Fin m → ZMod 2) × Y ↦ ω.1 k)
          Prod.snd
          (fun ω : (Fin m → ZMod 2) × Y ↦ fun j : Fin k.val ↦ ω.1 ⟨j.val, lt_trans j.isLt k.isLt⟩)
          (modulationJointMeasure W φ) / Real.log 2 :=
    Finset.sum_congr rfl fun k _ ↦ bitSubchannel_symCapacity_eq_condMutualInfo W φ k
  have h3 :
      (mutualInfoRV (fun ω : (Fin m → ZMod 2) × Y ↦ φ ω.1) Prod.snd
          (modulationJointMeasure W φ)).toReal / Real.log 2 = symCapacity W := by
    let P := modulationJointMeasure W φ
    have hmut_comm :
        mutualInfoRV (fun ω : (Fin m → ZMod 2) × Y ↦ φ ω.1) Prod.snd P =
          mutualInfoRV Prod.snd (fun ω : (Fin m → ZMod 2) × Y ↦ φ ω.1) P :=
      mutualInfoRV_comm (P := P) Measurable.of_discrete.aemeasurable measurable_snd.aemeasurable
    rw [hmut_comm, toReal_mutualInfoRV_eq_sub_condEntropyRVReal measurable_snd.aemeasurable
      Measurable.of_discrete.aemeasurable]
    have hY_ent : shannonEntropyRVReal Prod.snd P = pmfShannonEntropyReal (symOutputPMF W) := by
      have h0 := condEntropyRVReal_prefix_eq W φ (Nat.zero_le m)
      rw [prefixCondEntropy_zero W φ] at h0
      have hconst : (fun _ : (Fin m → ZMod 2) × Y ↦ (0 : Fin 0 → ZMod 2)) =
          (fun ω : (Fin m →
            ZMod 2) × Y ↦ fun j : Fin 0 ↦ ω.1 ⟨j.val, lt_of_lt_of_le j.isLt (Nat.zero_le m)⟩) := by
        ext ω j; exact Fin.elim0 j
      rw [← condEntropyRVReal_const_right (0 : Fin 0 → ZMod 2) measurable_snd.aemeasurable,
        hconst, h0]
    let eX : (Fin m → ZMod 2) ≃ᵐ X :=
      { toEquiv := φ
        measurable_toFun := Measurable.of_discrete
        measurable_invFun := Measurable.of_discrete }
    have hcond_X :
        condEntropyRVReal Prod.snd (fun ω : (Fin m → ZMod 2) × Y ↦ φ ω.1) P =
          ∑ x : X, (PMF.uniformFintype X x).toReal * pmfShannonEntropyReal (W x) := by
      have hm := condEntropyRVReal_prefix_eq W φ (le_rfl : m ≤ m)
      rw [prefixCondEntropy_self W φ] at hm
      have hcomp := condEntropyRVReal_comp_equiv_right eX (U := Prod.snd)
        (V := fun ω : (Fin m → ZMod 2) × Y ↦ fun j : Fin m ↦ ω.1 ⟨j.val, j.isLt⟩) (P := P)
        measurable_snd.aemeasurable Measurable.of_discrete.aemeasurable
      have hfun : (eX ∘ fun ω : (Fin m → ZMod 2) × Y ↦ fun j : Fin m ↦ ω.1 ⟨j.val, j.isLt⟩) =
          fun ω : (Fin m → ZMod 2) × Y ↦ φ ω.1 := by
        ext ω; rfl
      rw [hfun] at hcomp
      exact hcomp.trans hm
    rw [hY_ent, hcond_X, symCapacity_def, channelMutualInfo_def, symOutputPMF_def]
  exact ⟨h1, by rw [← h1, sum_bitSubchannel_symCapacity_eq W φ, ← h3], h3⟩

end ConditionalMutualInfoLink

/-! ### Stage 2: Two-stage MLC-PCM bit polarized subchannels (Eq. (3)) -/

section Stage2Polarization

/-- Two-stage MLC-PCM bit polarized subchannel $W_k^{(i)}$, built from canonical
`InformationTheory.polarizedSubchannel` and `InformationTheory.polarEncodeEquiv`
($\mathbf{G}_{2^n} = \mathbf{F}_2^{\otimes n}$): earlier blocks `uPrevBlocks` of source bits are
encoded via $\mathbf{G}_N$ into the transmitted symbol prefixes $b_1^{k-1}(i')$. -/
def mlcPolarizedSubchannel {X Y : Type*} {m : ℕ}
    (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (n : ℕ) (k : Fin m)
    (i : Fin (2 ^ n)) :
    DiscreteChannel (ZMod 2)
      ((Fin (2 ^ n) → Y) × (Fin k.val → (Fin (2 ^ n) → ZMod 2)) × (Fin i.val → ZMod 2)) :=
  fun ua ↦ (polarizedSubchannel (bitSubchannel W φ k) n i ua).map fun ⟨z, uPre⟩ ↦
    (fun i' ↦ (z i').1, fun k' ↦ polarEncodeEquiv n (fun i' ↦ (z i').2 k'), uPre)

/-- Equivalence between the output alphabet of `polarizedSubchannel (bitSubchannel W φ k) n i`
and the two-stage MLC-PCM output alphabet. -/
def mlcPolarOutputEquiv (Y : Type*) (n : ℕ) {m : ℕ} (k : Fin m) (i : Fin (2 ^ n)) :
    ((Fin (2 ^ n) → Y × (Fin k.val → ZMod 2)) × (Fin i.val → ZMod 2)) ≃
      ((Fin (2 ^ n) → Y) × (Fin k.val → (Fin (2 ^ n) → ZMod 2)) × (Fin i.val → ZMod 2)) where
  toFun p := (fun i' ↦ (p.1 i').1, fun k' ↦ polarEncodeEquiv n (fun i' ↦ (p.1 i').2 k'), p.2)
  invFun q := (fun i' ↦ (q.1 i', fun k' ↦ polarEncodeEquiv n (q.2.1 k') i'), q.2.2)
  left_inv p := by
    refine Prod.ext (funext fun i' ↦ Prod.ext rfl (funext fun k' ↦ ?_)) rfl
    simp only [polarEncodeEquiv_apply]
    exact congrFun (vecMul_polarTransformMatrix_vecMul n fun i'' ↦ (p.1 i'').2 k') i'
  right_inv q := by
    refine Prod.ext rfl (Prod.ext (funext fun k' ↦ ?_) rfl)
    simp only [polarEncodeEquiv_apply]
    exact vecMul_polarTransformMatrix_vecMul n (q.2.1 k')

/-- Exact transition probability formula for the two-stage MLC-PCM bit polarized subchannel
$W_k^{(i)}$ (Eq. (3)):
$W_k^{(i)}(y_1^N, u_1^{a-1} \mid u_a) = \sum_{u_{a+1}^{kN} \in \{0, 1\}^{N-i}}
\bigl(\frac{1}{2^{N-1}} \prod_{i'=1}^N W_k(y_{i'}, b_1^{k-1}(i') \mid b_k(i'))\bigr)$,
where $b_{k'}(i') = (u_{(k'-1)N+1}^{k'N} \mathbf{G}_N)_{i'}$ and
$b_k(i') = (u_{(k-1)N+1}^{kN} \mathbf{G}_N)_{i'}$. -/
theorem toReal_mlcPolarizedSubchannel_apply {X Y : Type*}
    {m : ℕ} (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (n : ℕ) (k : Fin m)
    (i : Fin (2 ^ n)) (ua : ZMod 2) (y : Fin (2 ^ n) → Y)
    (uPrevBlocks : Fin k.val → (Fin (2 ^ n) → ZMod 2)) (uPre : Fin i.val → ZMod 2) :
    (mlcPolarizedSubchannel W φ n k i ua (y, uPrevBlocks, uPre)).toReal =
      ∑ uSuf : Fin (2 ^ n - (i.val + 1)) → ZMod 2,
        (1 / (2 : ℝ) ^ (2 ^ n - 1)) *
          ∏ i' : Fin (2 ^ n),
            (bitSubchannel W φ k
              (Matrix.vecMul (assemblePolarInput i uPre ua uSuf) (polarTransformMatrix n) i')
              (y i', fun k' ↦ Matrix.vecMul (uPrevBlocks k')
                (polarTransformMatrix n) i')).toReal := by
  classical
  let e := mlcPolarOutputEquiv Y n k i
  have hmap : mlcPolarizedSubchannel W φ n k i ua (y, uPrevBlocks, uPre) =
      polarizedSubchannel (bitSubchannel W φ k) n i ua (e.symm (y, uPrevBlocks, uPre)) := by
    change ((polarizedSubchannel (bitSubchannel W φ k) n i ua).map e) (y, uPrevBlocks, uPre) = _
    rw [PMF.map_apply, tsum_eq_single (e.symm (y, uPrevBlocks, uPre))]
    · simp
    · intro z hz
      have hne : (y, uPrevBlocks, uPre) ≠ e z := fun h ↦ hz (e.symm_apply_eq.mpr h).symm
      simp [hne]
  have hsymm : e.symm (y, uPrevBlocks, uPre) =
      (fun i' ↦ (y i', fun k' ↦ Matrix.vecMul (uPrevBlocks k') (polarTransformMatrix n) i'),
        uPre) := by
    refine Prod.ext (funext fun i' ↦ Prod.ext rfl (funext fun k' ↦ ?_)) rfl
    exact congrFun (polarEncodeEquiv_apply n (uPrevBlocks k')) i'
  rw [hmap, hsymm]
  exact toReal_polarizedSubchannel_apply (bitSubchannel W φ k) n i ua
    (fun i' ↦ (y i', fun k' ↦ Matrix.vecMul (uPrevBlocks k') (polarTransformMatrix n) i')) uPre

/-- The two-stage MLC-PCM bit polarized subchannel `mlcPolarizedSubchannel W φ n k i` has the exact
same symmetric capacity as `polarizedSubchannel (bitSubchannel W φ k) n i`. -/
theorem mlcPolarizedSubchannel_symCapacity_eq {X Y : Type*} [Fintype Y]
    {m : ℕ} (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (n : ℕ) (k : Fin m)
    (i : Fin (2 ^ n)) :
    symCapacity (mlcPolarizedSubchannel W φ n k i) =
      symCapacity (polarizedSubchannel (bitSubchannel W φ k) n i) :=
  symCapacity_congr (polarizedSubchannel (bitSubchannel W φ k) n i) (Equiv.refl (ZMod 2))
    (mlcPolarOutputEquiv Y n k i)

/-- **Two-Stage MLC-PCM Capacity Conservation**: for any modulation channel $W$, symbol mapping
bijection $\varphi : (\mathrm{Fin}\,m \to \mathrm{ZMod}\,2) \simeq X$, and block-length $N = 2^n$,
$\frac{1}{2^n} \sum_{k=1}^m \sum_{i=1}^{2^n} I(W_k^{(i)}) = I(W)$. -/
theorem sum_mlcPolarizedSubchannel_symCapacity_eq {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] {m : ℕ} (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) ≃ X) (n : ℕ) :
    (1 / (2 : ℝ) ^ n) *
      (∑ k : Fin m, ∑ i : Fin (2 ^ n), symCapacity (mlcPolarizedSubchannel W φ n k i)) =
      symCapacity W := by
  simp_rw [mlcPolarizedSubchannel_symCapacity_eq, Finset.mul_sum]
  calc
    (∑ k : Fin m, ∑ i : Fin (2 ^ n),
        (1 / (2 : ℝ) ^ n) * symCapacity (polarizedSubchannel (bitSubchannel W φ k) n i)) =
      ∑ k : Fin m, (1 / (2 : ℝ) ^ n) *
        ∑ i : Fin (2 ^ n), symCapacity (polarizedSubchannel (bitSubchannel W φ k) n i) :=
        Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ k : Fin m, symCapacity (bitSubchannel W φ k) :=
        Finset.sum_congr rfl fun k _ ↦ mean_polarizedSubchannel_symCapacity_eq _ n
    _ = symCapacity W := sum_bitSubchannel_symCapacity_eq W φ

end Stage2Polarization

/-! ### MLC-PCM information sets, frozen sets, component polar codes, and coding rates -/

section MLCPolarCodeParameters

variable {m N : ℕ}

/-- Frozen bit index set $\mathcal{A}_k^c = [[N]] \setminus \mathcal{A}_k$ of the $k$-th component
polar code (Section II, line 119). -/
def frozenSet (A : Fin m → Finset (Fin N)) (k : Fin m) : Finset (Fin N) :=
  Finset.univ \ A k

/-- Definitional unfolding of `frozenSet`. -/
lemma frozenSet_def (A : Fin m → Finset (Fin N)) (k : Fin m) :
    frozenSet A k = Finset.univ \ A k := by
  rfl

/-- Partition identity $|\mathcal{A}_k| + |\mathcal{A}_k^c| = N$ for each component polar code. -/
@[simp]
theorem card_add_card_frozenSet (A : Fin m → Finset (Fin N)) (k : Fin m) :
    (A k).card + (frozenSet A k).card = N := by
  have hle : (A k).card ≤ N :=
    (Finset.card_le_univ (A k)).trans_eq (Fintype.card_fin N)
  rw [frozenSet_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Nat.add_sub_of_le hle]

/-- Total number of information bits $K = \sum_{k=1}^m |\mathcal{A}_k|$ across all $m$ component
polar codes (Section II, line 119). -/
def totalInfoBits (A : Fin m → Finset (Fin N)) : ℕ :=
  ∑ k : Fin m, (A k).card

/-- Definitional unfolding of `totalInfoBits`. -/
lemma totalInfoBits_def (A : Fin m → Finset (Fin N)) :
    totalInfoBits A = ∑ k : Fin m, (A k).card := by
  rfl

/-- The total number of information bits satisfies $K \le m N$. -/
theorem totalInfoBits_le (A : Fin m → Finset (Fin N)) : totalInfoBits A ≤ m * N := by
  calc ∑ k : Fin m, (A k).card
      ≤ ∑ _k : Fin m, N := Finset.sum_le_sum fun k _ ↦
        (Finset.card_le_univ (A k)).trans_eq (Fintype.card_fin N)
    _ = m * N := by simp

/-- Allocated coding rate $R_k = |\mathcal{A}_k| / N$ of the $k$-th component polar code. -/
def componentRate (N : ℕ) (A : Fin m → Finset (Fin N)) (k : Fin m) : ℝ :=
  ((A k).card : ℝ) / (N : ℝ)

/-- Definitional unfolding of `componentRate`. -/
lemma componentRate_def (N : ℕ) (A : Fin m → Finset (Fin N)) (k : Fin m) :
    componentRate N A k = ((A k).card : ℝ) / (N : ℝ) := by
  rfl

/-- Target sum-rate $R_T = K / N$ (bits per modulation symbol) of the $m$ component polar codes. -/
def sumRate (N : ℕ) (A : Fin m → Finset (Fin N)) : ℝ :=
  (totalInfoBits A : ℝ) / (N : ℝ)

/-- Definitional unfolding of `sumRate`. -/
lemma sumRate_def (N : ℕ) (A : Fin m → Finset (Fin N)) :
    sumRate N A = (totalInfoBits A : ℝ) / (N : ℝ) := by
  rfl

/-- Total MLC-PCM coding rate $R = \frac{K}{m N}$ (Section II, line 119). -/
def totalCodingRate (N : ℕ) (A : Fin m → Finset (Fin N)) : ℝ :=
  (totalInfoBits A : ℝ) / ((m : ℝ) * (N : ℝ))

/-- Definitional unfolding of `totalCodingRate`. -/
lemma totalCodingRate_def (N : ℕ) (A : Fin m → Finset (Fin N)) :
    totalCodingRate N A = (totalInfoBits A : ℝ) / ((m : ℝ) * (N : ℝ)) := by
  rfl

/-- The sum of the component polar code rates equals the sum-rate:
$\sum_{k=1}^m R_k = R_T = K / N$. -/
theorem sum_componentRate_eq_sumRate (N : ℕ) (A : Fin m → Finset (Fin N)) :
    (∑ k : Fin m, componentRate N A k) = sumRate N A := by
  simp_rw [componentRate_def, ← Finset.sum_div, sumRate_def, totalInfoBits_def, Nat.cast_sum]

/-- When $m \ne 0$, the target sum-rate satisfies $R_T = m R$ (Section III-A, line 141). -/
theorem sumRate_eq_mul_totalCodingRate (N : ℕ) (A : Fin m → Finset (Fin N)) (hm : m ≠ 0) :
    sumRate N A = (m : ℝ) * totalCodingRate N A := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [sumRate_def, totalCodingRate_def, mul_comm (m : ℝ) (N : ℝ), ← div_div,
    mul_div_cancel₀ _ hm_ne]

/-- Each component polar code `polarCode n (A k)` has $\mathbb{F}_2$-dimension $|\mathcal{A}_k|$
and total number of codewords $2^{|\mathcal{A}_k|}$ (linking MLC-PCM information sets directly to
canonical `InformationTheory.polarCode`). -/
theorem finrank_componentPolarCode (n : ℕ) (A : Fin m → Finset (Fin (2 ^ n))) (k : Fin m) :
    Module.finrank (ZMod 2) (polarCode n (A k)) = (A k).card :=
  finrank_polarCode n (A k)

/-- The sum of $\mathbb{F}_2$-dimensions of the $m$ component polar codes `polarCode n (A k)`
equals `totalInfoBits A`. -/
theorem sum_finrank_componentPolarCode (n : ℕ) (A : Fin m → Finset (Fin (2 ^ n))) :
    (∑ k : Fin m, Module.finrank (ZMod 2) (polarCode n (A k))) = totalInfoBits A := by
  simp_rw [finrank_componentPolarCode, totalInfoBits_def]

end MLCPolarCodeParameters

end Papers.arxiv_2011_10308

end
