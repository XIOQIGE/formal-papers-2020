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


public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2011_10308.ProgressiveBitAllocation
public import PaperLib.InformationTheory.ChannelCapacity.GaussianMIMO.NormalApprox

/-!
# Finite Block-Length Rate-Filling (`RF-II`) for Multilevel Polar-Coded Modulation

This module formalizes Section III-B (`WCL2020.tex:212-250`) of Dai, Piao, and
Niu, *Progressive Rate-Filling: A Framework for Agile Construction of Multilevel Polar-Coded
Modulation* (`arXiv:2011.10308v1`), together with a joint non-vacuity benchmark:

- Finite block-length achievable rate $M(W_k, N, \epsilon_k)$ (`bitSubchannelFiniteRate`,
  Eqs. (8)–(9), built on `InformationTheory.normalApproxRate`, `qFunc`, and `qInv`) and its
  large-$N$ limit.
- Equal per-component error probability $\overline{\epsilon} = 1 - (1 - \epsilon)^{1/m}$
  (`componentErrorProb`, Eq. (10)) and finite block-length sum-rate (`finiteBlockLengthSumRate`,
  Eq. (11)).
- Proposition 2 (Eq. (12), `rfIIComponentRate`,
  `rfIIComponentRate_eq_bitSubchannelFiniteRate`), large-$N$ convergence to capacity ratios, and
  progressive RF-II bit allocation (`exists_rfIIProgressiveInfoSets`).
- Joint intended-domain non-vacuity benchmark (`benchmarkChannel`,
  `benchmark_progressiveRateFilling_and_rfII_joint_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2011_10308

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory MeasureTheory PaperLib.InformationTheory ProbabilityTheory Set

/-! ### Finite block-length rate-filling (RF-II) -/

section FiniteBlockLengthRateFilling

/-- Finite block-length achievable rate $M(W_k, N, \epsilon_k) = I(W_k) - \sqrt{V_k / N}\,
Q^{-1}(\epsilon_k)$ of the $k$-th bit subchannel under `(W, φ)` (Eq. (8)),
defined via canonical `InformationTheory.normalApproxRate`. -/
@[expose] def bitSubchannelFiniteRate {X Y : Type*} [Fintype Y] {m : ℕ}
    (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (k : Fin m) (N : ℕ) (εk : ℝ) : ℝ :=
  normalApproxRate N (symCapacity (bitSubchannel W φ k)) (symDispersion (bitSubchannel W φ k)) εk

/-- Definitional unfolding of `bitSubchannelFiniteRate`. -/
lemma bitSubchannelFiniteRate_def {X Y : Type*} [Fintype Y] {m : ℕ}
    (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (k : Fin m) (N : ℕ) (εk : ℝ) :
    bitSubchannelFiniteRate W φ k N εk = normalApproxRate N
      (symCapacity (bitSubchannel W φ k)) (symDispersion (bitSubchannel W φ k)) εk := rfl

/-- Explicit transition-probability expansion of `bitSubchannelFiniteRate` via Eq. (4) and
Eq. (9). -/
theorem bitSubchannelFiniteRate_eq {X Y : Type*} [Fintype Y] {m : ℕ}
    (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (k : Fin m) (N : ℕ) (εk : ℝ) :
    bitSubchannelFiniteRate W φ k N εk =
      (∑ b : Fin (k.val + 1) → ZMod 2, ∑ y : Y,
        (prefixTransProb W φ k.is_lt b y / (2 : ℝ) ^ (k.val + 1)) *
          _root_.Real.logb 2 (prefixTransProb W φ k.is_lt b y /
            prefixTransProb W φ (by omega : k.val ≤ m) (fun i ↦ b i.castSucc) y)) -
        _root_.Real.sqrt (((∑ b : Fin (k.val + 1) → ZMod 2, ∑ y : Y,
              (prefixTransProb W φ k.is_lt b y / (2 : ℝ) ^ (k.val + 1)) *
                (_root_.Real.logb 2 (prefixTransProb W φ k.is_lt b y /
                  prefixTransProb W φ (by omega : k.val ≤ m) (fun i ↦ b i.castSucc) y)) ^ 2) -
              (symCapacity (bitSubchannel W φ k)) ^ 2) / (N : ℝ)) * qInv εk := by
  rw [bitSubchannelFiniteRate_def, normalApproxRate_def, bitSubchannel_symDispersion_eq_sum]
  conv_lhs => lhs; rw [bitSubchannel_symCapacity_eq_sum]

/-- Bit-subchannel finite block-length rate never exceeds `symCapacity (bitSubchannel W φ k)`
when `0 < εk ≤ 1 / 2`. -/
theorem bitSubchannelFiniteRate_le_symCapacity {X Y : Type*} [Fintype Y] {m : ℕ}
    (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (k : Fin m) (N : ℕ) {εk : ℝ}
    (hε0 : 0 < εk) (hε1 : εk ≤ 1 / 2) :
    bitSubchannelFiniteRate W φ k N εk ≤ symCapacity (bitSubchannel W φ k) := by
  rcases eq_or_lt_of_le hε1 with rfl | hlt
  · rw [bitSubchannelFiniteRate_def, normalApproxRate_half]
  · rw [bitSubchannelFiniteRate_def, normalApproxRate_def]
    exact sub_le_self _ (mul_nonneg (_root_.Real.sqrt_nonneg _)
      (qInv_pos_of_mem_Ioo ⟨hε0, hlt⟩).le)

/-- As `N → ∞`, `bitSubchannelFiniteRate W φ k N εk` converges to
`symCapacity (bitSubchannel W φ k)`. -/
theorem tendsto_bitSubchannelFiniteRate_symCapacity {X Y : Type*} [Fintype Y] {m : ℕ}
    (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (k : Fin m) (εk : ℝ) :
    Tendsto (fun N : ℕ ↦ bitSubchannelFiniteRate W φ k N εk)
      atTop (nhds (symCapacity (bitSubchannel W φ k))) := by
  have hsqrt : Tendsto (fun N : ℕ ↦
      _root_.Real.sqrt (symDispersion (bitSubchannel W φ k) / (N : ℝ))) atTop (nhds 0) := by
    simpa only [Function.comp_def, _root_.Real.sqrt_zero] using
      _root_.Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hpen := hsqrt.mul_const (qInv εk)
  rw [zero_mul] at hpen
  have hsub := (tendsto_const_nhds (x := symCapacity (bitSubchannel W φ k))).sub hpen
  rw [sub_zero] at hsub
  exact hsub.congr fun N ↦
    ((bitSubchannelFiniteRate_def W φ k N εk).trans (normalApproxRate_def _ _ _ _)).symm

/-- Equal per-component error probability $\overline{\epsilon} = 1 - (1 - \epsilon)^{1/m}$
(Eq. (10)). -/
@[expose] def componentErrorProb (m : ℕ) (ε : ℝ) : ℝ :=
  1 - (1 - ε) ^ (1 / (m : ℝ))

/-- Definitional unfolding of `componentErrorProb`. -/
lemma componentErrorProb_def (m : ℕ) (ε : ℝ) :
    componentErrorProb m ε = 1 - (1 - ε) ^ (1 / (m : ℝ)) := rfl

/-- Nonnegativity of `componentErrorProb m ε` for `0 ≤ ε ≤ 1`. -/
theorem componentErrorProb_nonneg {m : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    0 ≤ componentErrorProb m ε := by
  rw [componentErrorProb_def, sub_nonneg]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact _root_.Real.rpow_le_one (sub_nonneg.mpr hε1) (by linarith) (by positivity)

/-- Strict positivity of `componentErrorProb m ε` when `0 < m` and `0 < ε ≤ 1`. -/
theorem componentErrorProb_pos {m : ℕ} {ε : ℝ} (hm : 0 < m) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 < componentErrorProb m ε := by
  rw [componentErrorProb_def, sub_pos]
  exact _root_.Real.rpow_lt_one (sub_nonneg.mpr hε1) (by linarith) (by positivity)

/-- Upper bound `componentErrorProb m ε < 1` when `ε < 1`. -/
theorem componentErrorProb_lt_one {m : ℕ} {ε : ℝ} (hε1 : ε < 1) :
    componentErrorProb m ε < 1 := by
  rw [componentErrorProb_def, sub_lt_self_iff]
  exact _root_.Real.rpow_pos_of_pos (sub_pos.mpr hε1) _

/-- Monotonicity bound `componentErrorProb m ε ≤ ε` for `0 < m` and `0 ≤ ε ≤ 1`. -/
theorem componentErrorProb_le {m : ℕ} {ε : ℝ} (hm : 0 < m) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    componentErrorProb m ε ≤ ε := by
  rw [componentErrorProb_def]
  rcases eq_or_lt_of_le hε1 with rfl | hlt
  · rw [sub_self, _root_.Real.zero_rpow (by positivity), sub_zero]
  · have hm1 : (1 : ℝ) / (m : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hm)).mpr (by exact_mod_cast hm)
    linarith [show 1 - ε ≤ (1 - ε) ^ (1 / (m : ℝ)) by
      simpa only [_root_.Real.rpow_one] using
        _root_.Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hlt) (by linarith) hm1]

/-- Power inversion identity `1 - (1 - componentErrorProb m ε) ^ m = ε` for `0 < m`, `ε ≤ 1`. -/
theorem one_sub_pow_one_sub_componentErrorProb {m : ℕ} {ε : ℝ} (hm : 0 < m) (hε1 : ε ≤ 1) :
    1 - (1 - componentErrorProb m ε) ^ m = ε := by
  rw [componentErrorProb_def, sub_sub_cancel, ← _root_.Real.rpow_natCast,
    ← _root_.Real.rpow_mul (sub_nonneg.mpr hε1), one_div_mul_cancel (Nat.cast_ne_zero.mpr hm.ne'),
    _root_.Real.rpow_one]; ring

/-- Product form `1 - ∏ _k : Fin m, (1 - componentErrorProb m ε) = ε`. -/
theorem one_sub_prod_one_sub_componentErrorProb {m : ℕ} {ε : ℝ} (hm : 0 < m) (hε1 : ε ≤ 1) :
    1 - (∏ _k : Fin m, (1 - componentErrorProb m ε)) = ε := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact one_sub_pow_one_sub_componentErrorProb hm hε1

/-- Exact equivalence `(1 - (1 - εbar) ^ m = ε) ↔ εbar = componentErrorProb m ε`. -/
theorem one_sub_pow_one_sub_eq_iff_componentErrorProb {m : ℕ} {ε εbar : ℝ} (hm : 0 < m)
    (hε1 : ε ≤ 1) (hεb1 : εbar ≤ 1) :
    1 - (1 - εbar) ^ m = ε ↔ εbar = componentErrorProb m ε := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ one_sub_pow_one_sub_componentErrorProb hm hε1⟩
  have hrpow : ((1 - εbar) ^ m) ^ (1 / (m : ℝ)) = (1 - ε) ^ (1 / (m : ℝ)) := by
    rw [show (1 - εbar) ^ m = 1 - ε by linarith]
  rw [← _root_.Real.rpow_natCast, ← _root_.Real.rpow_mul (sub_nonneg.mpr hεb1),
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hm.ne'), _root_.Real.rpow_one] at hrpow
  rw [componentErrorProb_def, ← hrpow]; ring

/-- Finite block-length sum-rate $\sum_{k=1}^m M(\widetilde W_k, N, \epsilon_k)$ (Eq. (11)). -/
@[expose] def finiteBlockLengthSumRate {X Y : Type*} [Fintype Y] {m : ℕ}
    (Wtilde : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (N : ℕ) (ε : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m, bitSubchannelFiniteRate Wtilde φ k N (ε k)

/-- Definitional unfolding of `finiteBlockLengthSumRate`. -/
lemma finiteBlockLengthSumRate_def {X Y : Type*} [Fintype Y] {m : ℕ}
    (Wtilde : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (N : ℕ) (ε : Fin m → ℝ) :
    finiteBlockLengthSumRate Wtilde φ N ε =
      ∑ k : Fin m, bitSubchannelFiniteRate Wtilde φ k N (ε k) := rfl

/-- Component rate allocation under finite block-length rate-filling:
$R_k = m R \cdot M(\widetilde W_k, N, \epsilon_k) /
\sum_{k'} M(\widetilde W_{k'}, N, \epsilon_{k'})$ (Proposition 2, Eq. (12)). -/
@[expose] def rfIIComponentRate {X Y : Type*} [Fintype Y] {m : ℕ}
    (Wtilde : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (R : ℝ)
    (N : ℕ) (ε : Fin m → ℝ) (k : Fin m) : ℝ :=
  (m : ℝ) * R *
    (bitSubchannelFiniteRate Wtilde φ k N (ε k) / finiteBlockLengthSumRate Wtilde φ N ε)

/-- Definitional unfolding of `rfIIComponentRate`. -/
lemma rfIIComponentRate_def {X Y : Type*} [Fintype Y] {m : ℕ}
    (Wtilde : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (R : ℝ)
    (N : ℕ) (ε : Fin m → ℝ) (k : Fin m) : rfIIComponentRate Wtilde φ R N ε k =
      (m : ℝ) * R * (bitSubchannelFiniteRate Wtilde φ k N (ε k) /
        finiteBlockLengthSumRate Wtilde φ N ε) := rfl

/-- Proposition 2 (Eq. (12)): under
`finiteBlockLengthSumRate Wtilde φ N ε = m * R`, `rfIIComponentRate` equals
`bitSubchannelFiniteRate Wtilde φ k N (ε k)`. -/
theorem rfIIComponentRate_eq_bitSubchannelFiniteRate {X Y : Type*} [Fintype Y] {m : ℕ}
    (Wtilde : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (R : ℝ) (N : ℕ) (ε : Fin m → ℝ)
    (hsum : finiteBlockLengthSumRate Wtilde φ N ε = (m : ℝ) * R)
    (hne : finiteBlockLengthSumRate Wtilde φ N ε ≠ 0) (k : Fin m) :
    rfIIComponentRate Wtilde φ R N ε k = bitSubchannelFiniteRate Wtilde φ k N (ε k) := by
  rw [rfIIComponentRate_def, ← hsum, mul_div_cancel₀ _ hne]

/-- Whenever the finite block-length sum-rate is nonzero, RF-II component rates sum to `m * R`. -/
theorem sum_rfIIComponentRate_eq_mul {X Y : Type*} [Fintype Y] {m : ℕ}
    (Wtilde : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (R : ℝ) (N : ℕ) (ε : Fin m → ℝ)
    (hne : finiteBlockLengthSumRate Wtilde φ N ε ≠ 0) :
    (∑ k : Fin m, rfIIComponentRate Wtilde φ R N ε k) = (m : ℝ) * R := by
  simp_rw [rfIIComponentRate_def, ← Finset.mul_sum, ← Finset.sum_div]
  rw [← finiteBlockLengthSumRate_def, div_self hne, mul_one]

/-- Whenever `0 < m` and the sum-rate is nonzero, the average RF-II component rate equals `R`. -/
theorem mean_rfIIComponentRate_eq {X Y : Type*} [Fintype Y] {m : ℕ} (hm : 0 < m)
    (Wtilde : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (R : ℝ) (N : ℕ) (ε : Fin m → ℝ)
    (hne : finiteBlockLengthSumRate Wtilde φ N ε ≠ 0) :
    (1 / (m : ℝ)) * (∑ k : Fin m, rfIIComponentRate Wtilde φ R N ε k) = R := by
  rw [sum_rfIIComponentRate_eq_mul Wtilde φ R N ε hne, one_div,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne')]

/-- As `N → ∞`, `rfIIComponentRate Wtilde φ R N ε k` converges to
`m * R * (I(Wtilde_k) / ∑ k', I(Wtilde_{k'}))`. -/
theorem tendsto_rfIIComponentRate_atTop {X Y : Type*} [Fintype Y] {m : ℕ}
    (Wtilde : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (R : ℝ) (ε : Fin m → ℝ)
    (hsum : ∑ k' : Fin m, symCapacity (bitSubchannel Wtilde φ k') ≠ 0) (k : Fin m) :
    Tendsto (fun N : ℕ ↦ rfIIComponentRate Wtilde φ R N ε k) atTop
      (nhds ((m : ℝ) * R * (symCapacity (bitSubchannel Wtilde φ k) /
        ∑ k' : Fin m, symCapacity (bitSubchannel Wtilde φ k')))) := by
  have hden : Tendsto (fun N : ℕ ↦ finiteBlockLengthSumRate Wtilde φ N ε) atTop
      (nhds (∑ k' : Fin m, symCapacity (bitSubchannel Wtilde φ k'))) := by
    rw [funext fun N ↦ finiteBlockLengthSumRate_def Wtilde φ N ε]
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (tendsto_bitSubchannelFiniteRate_symCapacity Wtilde φ a (ε a)).add ih
  exact ((tendsto_bitSubchannelFiniteRate_symCapacity Wtilde φ k (ε k)).div hden hsum).const_mul _

/-- When `φ : (Fin m → ZMod 2) ≃ X`, the large-`N` limit recovers `m * R * I(Wtilde_k) / I(Wtilde)`.
-/
theorem tendsto_rfIIComponentRate_atTop_equiv {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {m : ℕ} (Wtilde : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) ≃ X) (R : ℝ) (ε : Fin m → ℝ)
    (hW : symCapacity Wtilde ≠ 0) (k : Fin m) :
    Tendsto (fun N : ℕ ↦ rfIIComponentRate Wtilde φ R N ε k) atTop
      (nhds ((m : ℝ) * R * (symCapacity (bitSubchannel Wtilde φ k) / symCapacity Wtilde))) := by
  have hcap := sum_bitSubchannel_symCapacity_eq Wtilde φ
  simpa only [hcap] using tendsto_rfIIComponentRate_atTop Wtilde φ R ε (by rwa [hcap]) k

/-- Existence of an RF-II progressive rate-filling construction (line 249) replacing capacities
with finite block-length rates `{M(Wtilde_k, N, componentErrorProb m ε)}`. -/
theorem exists_rfIIProgressiveInfoSets {X Y : Type*} [Fintype Y] {m : ℕ} (hm : 0 < m)
    (Wtilde : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (N K : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hεhalf : componentErrorProb m ε ≤ 1 / 2)
    (hnonneg : ∀ k : Fin m, 0 ≤ bitSubchannelFiniteRate Wtilde φ k N (componentErrorProb m ε))
    (hKN : (K : ℝ) ≤ (N : ℝ) * finiteBlockLengthSumRate Wtilde φ N (fun _ ↦ componentErrorProb m ε))
    (polarSeq : Fin N ↪ Fin N) :
    ∃ order : Fin m ≃ Fin m,
      Antitone ((fun k : Fin m ↦
        bitSubchannelFiniteRate Wtilde φ k N (componentErrorProb m ε)) ∘ order) ∧
      totalInfoBits (progressiveInfoSets N K
        (fun k : Fin m ↦ bitSubchannelFiniteRate Wtilde φ k N (componentErrorProb m ε))
        order polarSeq) = K :=
  exists_progressiveInfoSets_of_antitone N K hnonneg
    (fun k ↦ (bitSubchannelFiniteRate_le_symCapacity Wtilde φ k N
      (componentErrorProb_pos hm hε0 hε1) hεhalf).trans
      (symCapacity_le_one (bitSubchannel Wtilde φ k)))
    hKN polarSeq

end FiniteBlockLengthRateFilling

/-! ### Joint intended-domain non-vacuity benchmark -/

section NonVacuityBenchmark

private lemma zmod2_eq (x : ZMod 2) : x = 0 ∨ x = 1 := by fin_cases x <;> [left; right] <;> rfl

private lemma sum_zmod2 {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    (∑ x : ZMod 2, f x) = f 0 + f 1 := Fin.sum_univ_two f

private lemma sum_fin1_zmod2 {α : Type*} [AddCommMonoid α] (f : (Fin 1 → ZMod 2) → α) :
    (∑ b : Fin 1 → ZMod 2, f b) = f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
  let e : ZMod 2 ≃ (Fin 1 → ZMod 2) := ⟨fun x _ ↦ x, fun b ↦ b 0, fun _ ↦ rfl,
    fun b ↦ by ext i; rw [Fin.eq_zero i]⟩
  rw [← e.sum_comp, sum_zmod2]; dsimp [e]

private lemma sum_fin2_zmod2 {α : Type*} [AddCommMonoid α] (f : (Fin 2 → ZMod 2) → α) :
    (∑ b : Fin 2 → ZMod 2, f b) =
      f (fun i ↦ if i = 0 then 0 else 0) + f (fun i ↦ if i = 0 then 0 else 1) +
        (f (fun i ↦ if i = 0 then 1 else 0) + f (fun i ↦ if i = 0 then 1 else 1)) := by
  let e : (ZMod 2 × ZMod 2) ≃ (Fin 2 → ZMod 2) := ⟨fun p i ↦ if i = 0 then p.1 else p.2,
    fun b ↦ (b 0, b 1), fun ⟨_, _⟩ ↦ rfl, fun b ↦ by ext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_zmod2, sum_zmod2, sum_zmod2]; dsimp [e]

/-- Explicit $2$-bit ($4$-symbol) modulation channel where bit `0` is noiseless and bit `1`
passes through a binary symmetric channel of crossover probability `1 / 4`. -/
def benchmarkChannel : DiscreteChannel (Fin 2 → ZMod 2) (ZMod 2 × ZMod 2) :=
  fun b ↦ PMF.ofFintype (fun y : ZMod 2 × ZMod 2 ↦ ENNReal.ofReal
      (if y.1 = b 0 then (if y.2 = b 1 then 3 / 4 else 1 / 4) else 0)) (by
    rw [Fintype.sum_prod_type, sum_zmod2, sum_zmod2, sum_zmod2]
    rcases zmod2_eq (b 0) with hb0 | hb0 <;> rcases zmod2_eq (b 1) with hb1 | hb1 <;>
      · simp only [hb0, hb1, ↓reduceIte, zero_ne_one, one_ne_zero, zero_add, add_zero,
          ENNReal.ofReal_zero]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

private lemma toReal_benchmarkChannel_apply (b : Fin 2 → ZMod 2) (y : ZMod 2 × ZMod 2) :
    (benchmarkChannel b y).toReal =
      if y.1 = b 0 then (if y.2 = b 1 then 3 / 4 else 1 / 4) else 0 := by
  rw [benchmarkChannel, PMF.ofFintype_apply, ENNReal.toReal_ofReal]; split_ifs <;> norm_num

private lemma prefixTransProb_benchmarkChannel_zero
    (bPre : Fin 0 → ZMod 2) (y : ZMod 2 × ZMod 2) :
    prefixTransProb benchmarkChannel (Equiv.refl _) (Nat.zero_le 2) bPre y = 1 / 4 := by
  have heq : ∀ (s : Fin (2 - 0) → ZMod 2) (i : Fin 2),
      bitPrefixSuffixEquiv (Nat.zero_le 2) (bPre, s) i = s i := fun s i ↦ by
    rw [bitPrefixSuffixEquiv_apply_ge (Nat.zero_le 2) bPre s i (by simp)]; rfl
  rw [prefixTransProb_eq_sum]
  simp only [Nat.sub_zero, Equiv.refl_apply, toReal_benchmarkChannel_apply, heq]
  rw [sum_fin2_zmod2]
  rcases zmod2_eq y.1 with hy0 | hy0 <;> rcases zmod2_eq y.2 with hy1 | hy1 <;>
    simp [hy0, hy1] <;> norm_num

private lemma prefixTransProb_benchmarkChannel_one
    (bPre : Fin 1 → ZMod 2) (y : ZMod 2 × ZMod 2) :
    prefixTransProb benchmarkChannel (Equiv.refl _) (by omega : 1 ≤ 2) bPre y =
      if y.1 = bPre 0 then 1 / 2 else 0 := by
  have h0 : ∀ s : Fin (2 - 1) → ZMod 2,
      bitPrefixSuffixEquiv (by omega : 1 ≤ 2) (bPre, s) 0 = bPre 0 := fun s ↦ by
    rw [bitPrefixSuffixEquiv_apply_lt (by omega : 1 ≤ 2) bPre s 0 (by decide)]; rfl
  have h1 : ∀ s : Fin (2 - 1) → ZMod 2,
      bitPrefixSuffixEquiv (by omega : 1 ≤ 2) (bPre, s) 1 = s 0 := fun s ↦ by
    rw [bitPrefixSuffixEquiv_apply_ge (by omega : 1 ≤ 2) bPre s 1 (by decide)]; rfl
  rw [prefixTransProb_eq_sum]; simp only [Equiv.refl_apply, toReal_benchmarkChannel_apply, h0, h1]
  rw [sum_fin1_zmod2]
  rcases zmod2_eq (bPre 0) with hb0 | hb0 <;> rcases zmod2_eq y.1 with hy0 | hy0 <;>
    rcases zmod2_eq y.2 with hy1 | hy1 <;> simp [hb0, hy0, hy1] <;> norm_num

private lemma prefixTransProb_benchmarkChannel_two
    (bPre : Fin 2 → ZMod 2) (y : ZMod 2 × ZMod 2) :
    prefixTransProb benchmarkChannel (Equiv.refl _) le_rfl bPre y =
      if y.1 = bPre 0 then (if y.2 = bPre 1 then 3 / 4 else 1 / 4) else 0 := by
  rw [prefixTransProb_eq_sum]; simp only [Nat.sub_self, pow_zero, div_one, one_mul,
    Equiv.refl_apply, toReal_benchmarkChannel_apply]
  have _ : IsEmpty (Fin (2 - 2)) := ⟨fun i ↦ by have := i.isLt; omega⟩
  let _ : Unique (Fin (2 - 2) → ZMod 2) := Pi.uniqueOfIsEmpty _
  rw [Fintype.sum_subsingleton _ (0 : Fin (2 - 2) → ZMod 2),
    show bitPrefixSuffixEquiv le_rfl (bPre, (0 : Fin (2 - 2) → ZMod 2)) = bPre by
      ext i; exact bitPrefixSuffixEquiv_apply_lt le_rfl bPre _ i i.isLt]

/-- Bit subchannel `0` of `benchmarkChannel` has capacity `1` bit. -/
theorem symCapacity_bitSubchannel_benchmarkChannel_zero :
    symCapacity (bitSubchannel benchmarkChannel (Equiv.refl _) 0) = 1 := by
  rw [bitSubchannel_symCapacity_eq_sum]; simp only [Fin.val_zero, zero_add,
    prefixTransProb_benchmarkChannel_one, prefixTransProb_benchmarkChannel_zero,
    Fintype.sum_prod_type, sum_zmod2]
  rw [sum_fin1_zmod2]; norm_num [_root_.Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

/-- Bit subchannel `0` of `benchmarkChannel` has zero channel dispersion. -/
theorem symDispersion_bitSubchannel_benchmarkChannel_zero :
    symDispersion (bitSubchannel benchmarkChannel (Equiv.refl _) 0) = 0 := by
  rw [bitSubchannel_symDispersion_eq_sum, symCapacity_bitSubchannel_benchmarkChannel_zero]
  simp only [Fin.val_zero, zero_add, prefixTransProb_benchmarkChannel_one,
    prefixTransProb_benchmarkChannel_zero, Fintype.sum_prod_type, sum_zmod2]
  rw [sum_fin1_zmod2]; norm_num [_root_.Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

private lemma qaryEntropyBase_two_quarter :
    _root_.Real.qaryEntropyBase 2 (1 / 4 : ℝ) = 2 - (3 / 4 : ℝ) * _root_.Real.logb 2 3 := by
  have hlog2 : _root_.Real.log (2 : ℝ) ≠ 0 := (_root_.Real.log_pos (by norm_num)).ne'
  rw [_root_.Real.qaryEntropyBase_def, Nat.cast_ofNat, _root_.Real.qaryEntropy_two,
    _root_.Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; dsimp only [_root_.Real.negMulLog]
  rw [show _root_.Real.log (1 / 4 : ℝ) = -2 * _root_.Real.log 2 by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, _root_.Real.log_zpow]; push_cast; ring,
    show _root_.Real.log (1 - (1 / 4 : ℝ)) = _root_.Real.log 3 - 2 * _root_.Real.log 2 by
      rw [show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num,
        _root_.Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, _root_.Real.log_pow]; push_cast; ring,
    _root_.Real.logb]
  field_simp [hlog2]; ring

private lemma logb_two_ratios : _root_.Real.logb 2 (3 / 2 : ℝ) = _root_.Real.logb 2 3 - 1 ∧
    _root_.Real.logb 2 (1 / 2 : ℝ) = -1 :=
  ⟨by rw [_root_.Real.logb_div (by norm_num) (by norm_num),
      _root_.Real.logb_self_eq_one (by norm_num)],
   by rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, _root_.Real.logb_inv,
      _root_.Real.logb_self_eq_one (by norm_num)]⟩

/-- Bit subchannel `1` of `benchmarkChannel` has capacity `1 - H₂(1 / 4)`. -/
theorem symCapacity_bitSubchannel_benchmarkChannel_one :
    symCapacity (bitSubchannel benchmarkChannel (Equiv.refl _) 1) =
      1 - _root_.Real.qaryEntropyBase 2 (1 / 4 : ℝ) := by
  rw [bitSubchannel_symCapacity_eq_sum]; simp only [Fin.val_one,
    prefixTransProb_benchmarkChannel_two, prefixTransProb_benchmarkChannel_one,
    Fintype.sum_prod_type, sum_zmod2]
  rw [sum_fin2_zmod2, qaryEntropyBase_two_quarter]
  norm_num [logb_two_ratios.1, logb_two_ratios.2]; ring

/-- Bit subchannel `1` of `benchmarkChannel` has dispersion `(3 / 16) * (log₂ 3) ^ 2`. -/
theorem symDispersion_bitSubchannel_benchmarkChannel_one :
    symDispersion (bitSubchannel benchmarkChannel (Equiv.refl _) 1) =
      (3 / 16 : ℝ) * (_root_.Real.logb 2 3) ^ 2 := by
  rw [bitSubchannel_symDispersion_eq_sum, symCapacity_bitSubchannel_benchmarkChannel_one,
    qaryEntropyBase_two_quarter]
  simp only [Fin.val_one, prefixTransProb_benchmarkChannel_two,
    prefixTransProb_benchmarkChannel_one, Fintype.sum_prod_type, sum_zmod2]
  rw [sum_fin2_zmod2]; norm_num [logb_two_ratios.1, logb_two_ratios.2]; ring

private lemma logb_two_three_bounds :
    (11 / 7 : ℝ) < _root_.Real.logb 2 3 ∧ _root_.Real.logb 2 3 < 8 / 5 := by
  have hlog2 : 0 < _root_.Real.log (2 : ℝ) := _root_.Real.log_pos (by norm_num)
  have h1 : 11 * _root_.Real.log 2 < 7 * _root_.Real.log 3 := by
    simpa [_root_.Real.log_pow] using
      _root_.Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ 11 < 3 ^ 7)
  have h2 : 5 * _root_.Real.log 3 < 8 * _root_.Real.log 2 := by
    simpa [_root_.Real.log_pow] using
      _root_.Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 5 < 2 ^ 8)
  rw [_root_.Real.logb]; exact ⟨(div_lt_div_iff₀ (by norm_num) hlog2).mpr (by linarith),
    (div_lt_div_iff₀ hlog2 (by norm_num)).mpr (by linarith)⟩

/-- At any block-length `N` and error level `ε0`, bit subchannel `0` has finite rate `1`. -/
theorem bitSubchannelFiniteRate_benchmarkChannel_zero (N : ℕ) (ε0 : ℝ) :
    bitSubchannelFiniteRate benchmarkChannel (Equiv.refl _) 0 N ε0 = 1 := by
  rw [bitSubchannelFiniteRate_def, normalApproxRate_def,
    symCapacity_bitSubchannel_benchmarkChannel_zero,
    symDispersion_bitSubchannel_benchmarkChannel_zero]; simp

/-- At `N = 512` and `ε = 1 / 10` (`m = 2`), bit subchannel `1` has finite rate in `(0, 1)`. -/
theorem bitSubchannelFiniteRate_benchmarkChannel_one_bounds :
    0 < bitSubchannelFiniteRate benchmarkChannel (Equiv.refl _) 1 512
        (componentErrorProb 2 (1 / 10)) ∧
      bitSubchannelFiniteRate benchmarkChannel (Equiv.refl _) 1 512
        (componentErrorProb 2 (1 / 10)) < 1 := by
  set εbar := componentErrorProb 2 (1 / 10)
  have hε0 : 0 < εbar := componentErrorProb_pos (by decide) (by norm_num) (by norm_num)
  have hε1 : εbar < 1 := componentErrorProb_lt_one (by norm_num)
  have hεle : εbar ≤ 1 / 2 :=
    (componentErrorProb_le (by decide) (by norm_num) (by norm_num)).trans (by norm_num)
  have hlogb := logb_two_three_bounds
  have hcap : (5 / 28 : ℝ) < symCapacity (bitSubchannel benchmarkChannel (Equiv.refl _) 1) ∧
      symCapacity (bitSubchannel benchmarkChannel (Equiv.refl _) 1) < 1 := by
    rw [symCapacity_bitSubchannel_benchmarkChannel_one, qaryEntropyBase_two_quarter]
    constructor <;> linarith
  have hdisp_lt : symDispersion (bitSubchannel benchmarkChannel (Equiv.refl _) 1) < 12 / 25 := by
    rw [symDispersion_bitSubchannel_benchmarkChannel_one]; nlinarith [hlogb.1, hlogb.2]
  have hsqrt_lt : _root_.Real.sqrt
      (symDispersion (bitSubchannel benchmarkChannel (Equiv.refl _) 1) / 512) < 1 / 32 :=
    (_root_.Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hεbar_gt : (1 / 20 : ℝ) < εbar := by
    have hr : (9 / 10 : ℝ) ^ (1 / 2 : ℝ) < 19 / 20 := by
      rw [← _root_.Real.sqrt_eq_rpow]; exact (_root_.Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    dsimp [εbar]; rw [componentErrorProb_def, show (1 - (1 / 10 : ℝ)) = 9 / 10 by norm_num,
      show (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 by norm_num]; linarith
  have hQ3 : qFunc 3 < εbar := by
    have hexp9 : (400 : ℝ) < _root_.Real.exp 9 := by
      have hp : (2 : ℝ) ^ 9 < (_root_.Real.exp 1) ^ 9 := by
        gcongr; linarith [_root_.Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      rw [← _root_.Real.exp_nat_mul] at hp; norm_num at hp; linarith
    have hexp_half : (20 : ℝ) < _root_.Real.exp (9 / 2 : ℝ) := by
      have hsq : (20 : ℝ) ^ 2 < (_root_.Real.exp (9 / 2 : ℝ)) ^ 2 := by
        rw [← _root_.Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (9 / 2) = 9 by norm_num]
        norm_num; exact hexp9
      nlinarith [_root_.Real.exp_pos (9 / 2 : ℝ)]
    have hinv : _root_.Real.exp (-(9 / 2 : ℝ)) < 1 / 20 := by
      rw [_root_.Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) hexp_half
    have hpdf_le : gaussianPDFReal 0 1 3 / 3 ≤ _root_.Real.exp (-(9 / 2 : ℝ)) := by
      rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
      have hinv_le : (_root_.Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (_root_.Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi]))
      have hexp_eq : _root_.Real.exp (-3 ^ 2 / 2) = _root_.Real.exp (-(9 / 2 : ℝ)) := by
        congr 1; norm_num
      rw [hexp_eq]
      have hnum : (_root_.Real.sqrt (2 * Real.pi))⁻¹ * _root_.Real.exp (-(9 / 2 : ℝ)) ≤
          _root_.Real.exp (-(9 / 2 : ℝ)) :=
        mul_le_of_le_one_left (_root_.Real.exp_nonneg _) hinv_le
      have hnum_nn : 0 ≤ (_root_.Real.sqrt (2 * Real.pi))⁻¹ * _root_.Real.exp (-(9 / 2 : ℝ)) := by
        positivity
      linarith
    linarith [qFunc_lt_gaussianPDFReal_div (by norm_num : (0 : ℝ) < 3)]
  have hqinv_lt : qInv εbar < 3 :=
    qFunc_lt_iff.mp (by rwa [qFunc_qInv ⟨hε0, hε1⟩])
  refine ⟨?_, (bitSubchannelFiniteRate_le_symCapacity benchmarkChannel (Equiv.refl _) 1 512 hε0
    hεle).trans_lt hcap.2⟩
  rw [bitSubchannelFiniteRate_def, normalApproxRate_def]
  have hpen : _root_.Real.sqrt (symDispersion (bitSubchannel benchmarkChannel (Equiv.refl _) 1) /
      (512 : ℕ)) * qInv εbar < 3 / 32 :=
    (mul_le_mul_of_nonneg_right (by simpa [Nat.cast_ofNat] using hsqrt_lt.le)
      (qInv_pos_of_mem_Ioo ⟨hε0, (componentErrorProb_le (by decide) (by norm_num)
        (by norm_num)).trans_lt (by norm_num)⟩).le).trans_lt (by linarith)
  linarith [hcap.1]

/-- Joint non-vacuity benchmark instantiating progressive rate-filling (RF-I and RF-II) on
`benchmarkChannel` at `m = 2`, `N = 512`, `ε = 1 / 10`, verifying both the standard rate
regime `K = 512` and the high-rate regime `K = 600 > N = 512`. -/
theorem benchmark_progressiveRateFilling_and_rfII_joint_witness (polarSeq : Fin 512 ↪ Fin 512) :
    let φ : (Fin 2 → ZMod 2) ≃ (Fin 2 → ZMod 2) := Equiv.refl _
    let wI : Fin 2 → ℝ := fun k ↦ symCapacity (bitSubchannel benchmarkChannel φ k)
    let εbar : ℝ := componentErrorProb 2 (1 / 10)
    let wII : Fin 2 → ℝ := fun k ↦ bitSubchannelFiniteRate benchmarkChannel φ k 512 εbar
    let order : Fin 2 ≃ Fin 2 := Equiv.refl _
    let R : ℝ := finiteBlockLengthSumRate benchmarkChannel φ 512 (fun _ ↦ εbar) / 2
    Antitone (wI ∘ order) ∧ (∀ k : Fin 2, 0 < wI k) ∧
      totalInfoBits (progressiveInfoSets 512 512 wI order polarSeq) = 512 ∧
      totalInfoBits (progressiveInfoSets 512 600 wI order polarSeq) = 600 ∧
      (1 - ∏ _k : Fin 2, (1 - εbar) = 1 / 10) ∧
      Antitone (wII ∘ order) ∧ (∀ k : Fin 2, 0 < wII k) ∧
      finiteBlockLengthSumRate benchmarkChannel φ 512 (fun _ ↦ εbar) = 2 * R ∧
      (∀ k : Fin 2, rfIIComponentRate benchmarkChannel φ R 512 (fun _ ↦ εbar) k = wII k) ∧
      (1 / 2 : ℝ) * (∑ k : Fin 2,
        rfIIComponentRate benchmarkChannel φ R 512 (fun _ ↦ εbar) k) = R ∧
      totalInfoBits (progressiveInfoSets 512 512 wII order polarSeq) = 512 := by
  intro φ wI εbar wII order R
  have hwI0 : wI 0 = 1 := symCapacity_bitSubchannel_benchmarkChannel_zero
  have hwI1 : wI 1 = 1 - _root_.Real.qaryEntropyBase 2 (1 / 4 : ℝ) :=
    symCapacity_bitSubchannel_benchmarkChannel_one
  have hlogb := logb_two_three_bounds
  have hwI1_b : (5 / 28 : ℝ) < wI 1 ∧ wI 1 < wI 0 := by
    rw [hwI0, hwI1, qaryEntropyBase_two_quarter]; constructor <;> linarith
  have hantiI : Antitone (wI ∘ order) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | exact le_rfl | exact absurd hab (by decide) | exact hwI1_b.2.le
  have hwI_pos : ∀ k : Fin 2, 0 < wI k := fun k ↦ by
    fin_cases k
    · change 0 < wI 0; rw [hwI0]; norm_num
    · change 0 < wI 1; linarith [hwI1_b.1]
  have hwI_le1 : ∀ k : Fin 2, wI k ≤ 1 := fun k ↦ symCapacity_le_one _
  have hsumI : (∑ k : Fin 2, wI k) = wI 0 + wI 1 := Fin.sum_univ_two wI
  have hcap512 : (512 : ℝ) ≤ (512 : ℝ) * ∑ k : Fin 2, wI k := by
    rw [hsumI, hwI0]; linarith [hwI1_b.1]
  have hcap600 : (600 : ℝ) ≤ (512 : ℝ) * ∑ k : Fin 2, wI k := by
    rw [hsumI, hwI0]; linarith [hwI1_b.1]
  have hwII0 : wII 0 = 1 := bitSubchannelFiniteRate_benchmarkChannel_zero 512 εbar
  have hwII1 := bitSubchannelFiniteRate_benchmarkChannel_one_bounds
  have hantiII : Antitone (wII ∘ order) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | exact le_rfl | exact absurd hab (by decide) |
        (change wII 1 ≤ wII 0; rw [hwII0]; exact hwII1.2.le)
  have hwII_pos : ∀ k : Fin 2, 0 < wII k := fun k ↦ by
    fin_cases k
    · change 0 < wII 0; rw [hwII0]; norm_num
    · exact hwII1.1
  have hwII_le1 : ∀ k : Fin 2, wII k ≤ 1 := fun k ↦ by
    fin_cases k
    · change wII 0 ≤ 1; rw [hwII0]
    · exact hwII1.2.le
  have hcapII512 : (512 : ℝ) ≤ (512 : ℝ) * ∑ k : Fin 2, wII k := by
    rw [Fin.sum_univ_two, hwII0]; linarith [hwII1.1]
  have hsum_eq : finiteBlockLengthSumRate benchmarkChannel φ 512 (fun _ ↦ εbar) = (2 : ℝ) * R := by
    dsimp [R]; ring
  have hsum_ne : finiteBlockLengthSumRate benchmarkChannel φ 512 (fun _ ↦ εbar) ≠ 0 := by
    rw [finiteBlockLengthSumRate_def, Fin.sum_univ_two]
    exact (add_pos (hwII_pos 0) (hwII_pos 1)).ne'
  have hmean : (1 / 2 : ℝ) * (∑ k : Fin 2,
      rfIIComponentRate benchmarkChannel φ R 512 (fun _ ↦ εbar) k) = R := by
    simpa using mean_rfIIComponentRate_eq (by decide) benchmarkChannel φ R 512
      (fun _ ↦ εbar) hsum_ne
  refine ⟨hantiI, hwI_pos,
    totalInfoBits_progressiveInfoSets_eq_of_le_mul_sum 512 512
      (fun k ↦ (hwI_pos k).le) hwI_le1 order hcap512 polarSeq,
    totalInfoBits_progressiveInfoSets_eq_of_le_mul_sum 512 600
      (fun k ↦ (hwI_pos k).le) hwI_le1 order hcap600 polarSeq,
    one_sub_prod_one_sub_componentErrorProb (by decide) (by norm_num),
    hantiII, hwII_pos, hsum_eq, fun k ↦ rfIIComponentRate_eq_bitSubchannelFiniteRate
      benchmarkChannel φ R 512 (fun _ ↦ εbar) (by simpa using hsum_eq) hsum_ne k,
    hmean,
    totalInfoBits_progressiveInfoSets_eq_of_le_mul_sum 512 512
      (fun k ↦ (hwII_pos k).le) hwII_le1 order hcapII512 polarSeq⟩

end NonVacuityBenchmark

end Papers.arxiv_2011_10308

end
