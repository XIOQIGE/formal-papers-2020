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


public import PaperLib.InformationTheory.Coding.PolarCode.Basic
public import PaperLib.InformationTheory.Coding.PolarCode.ChannelUpgrading
public import PaperLib.InformationTheory.Entropy.Conditional

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multilevel Polar-Coded Modulation: Stage-1 Modulation Partition Definitions and Formulas

This module formalizes Stage-1 modulation partition definitions and explicit formulas in Section II
and Section III-A/B of Dai, Piao, and Niu, *Progressive Rate-Filling: A Framework for Agile
Construction of Multilevel Polar-Coded Modulation* (`arXiv:2011.10308v1`):

- Order-$m$ symmetric capacity expansion (`symCapacity_eq_sum_of_card_eq_two_pow`, Eq. (6)).
- Bit-vector prefix/suffix splitting equivalences (`bitPrefixSuffixEquiv`, `snocBit`,
  `snocBitEquiv`, `consSuffixBit`, `consSuffixBitEquiv`, `bitPrefixSuffixEquiv_snocBit`).
- Prefix-conditioned channels (`prefixChannel`, `prefixTransProb`, Eq. (5)) and bit subchannels
  `bitSubchannel` ($W_k$, Eq. (1)).
- Explicit bit subchannel capacity and dispersion formulas (`bitSubchannel_symCapacity_eq_sum`,
  Eq. (4); `bitSubchannel_symDispersion_eq_sum`, Eq. (9)).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2011_10308

/-! ### Order-$m$ symmetric capacity expansion (Eq. (6)) -/

section ModulationCapacityFormula

/-- Order-$m$ modulation specialization of `symCapacity_eq_sum` when `|X| = 2 ^ m`, matching
Eq. (6):
$I(\overline{W}) = \sum_{x \in X} \sum_{y \in Y} \frac{1}{2^m} \overline{W}(y \mid x)
\log_2 \frac{\overline{W}(y \mid x)}{\sum_{x' \in X} \frac{1}{2^m} \overline{W}(y \mid x')}$. -/
theorem symCapacity_eq_sum_of_card_eq_two_pow {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) {m : ℕ} (hcard : Fintype.card X = 2 ^ m) :
    symCapacity W =
      ∑ x : X, ∑ y : Y,
        (1 / (2 : ℝ) ^ m) * (W x y).toReal *
          Real.logb 2 ((W x y).toReal /
            (∑ x' : X, (1 / (2 : ℝ) ^ m) * (W x' y).toReal)) := by
  rw [symCapacity_eq_sum, hcard, Nat.cast_pow, Nat.cast_ofNat]

end ModulationCapacityFormula

/-! ### Bit-vector prefix/suffix equivalences on `Fin m → ZMod 2` -/

section BitVectorSplitting

/-- Equivalence splitting an `m`-bit vector `Fin m → ZMod 2` into a length-`r` prefix
`Fin r → ZMod 2` and a length-`(m - r)` suffix `Fin (m - r) → ZMod 2` when `r ≤ m`. -/
def bitPrefixSuffixEquiv {m r : ℕ} (hr : r ≤ m) :
    ((Fin r → ZMod 2) × (Fin (m - r) → ZMod 2)) ≃ (Fin m → ZMod 2) where
  toFun p i := if h : i.val < r then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - r, by omega⟩
  invFun b := (fun i ↦ b ⟨i.val, by omega⟩, fun j ↦ b ⟨r + j.val, by omega⟩)
  left_inv := fun ⟨bPre, bSuf⟩ ↦ by
    ext i
    · dsimp; rw [dite_eq_left i.isLt]
    · dsimp
      have hnot : ¬ (r + i.val < r) := by omega
      rw [dite_eq_right hnot]; congr 1; ext; dsimp; omega
  right_inv b := by
    ext i; dsimp
    split_ifs with h
    · rfl
    · congr 1; ext; dsimp; omega

@[simp]
theorem bitPrefixSuffixEquiv_apply_lt {m r : ℕ} (hr : r ≤ m)
    (bPre : Fin r → ZMod 2) (bSuf : Fin (m - r) → ZMod 2)
    (i : Fin m) (hi : i.val < r) :
    bitPrefixSuffixEquiv hr (bPre, bSuf) i = bPre ⟨i.val, hi⟩ := by
  dsimp [bitPrefixSuffixEquiv]; rw [dite_eq_left hi]

@[simp]
theorem bitPrefixSuffixEquiv_apply_ge {m r : ℕ} (hr : r ≤ m)
    (bPre : Fin r → ZMod 2) (bSuf : Fin (m - r) → ZMod 2)
    (i : Fin m) (hi : ¬ i.val < r) :
    bitPrefixSuffixEquiv hr (bPre, bSuf) i = bSuf ⟨i.val - r, by omega⟩ := by
  dsimp [bitPrefixSuffixEquiv]; rw [dite_eq_right hi]

@[simp]
theorem bitPrefixSuffixEquiv_symm_fst {m r : ℕ} (hr : r ≤ m)
    (b : Fin m → ZMod 2) (i : Fin r) :
    ((bitPrefixSuffixEquiv hr).symm b).1 i = b ⟨i.val, by omega⟩ := by
  rfl

@[simp]
theorem bitPrefixSuffixEquiv_symm_snd {m r : ℕ} (hr : r ≤ m)
    (b : Fin m → ZMod 2) (j : Fin (m - r)) :
    ((bitPrefixSuffixEquiv hr).symm b).2 j = b ⟨r + j.val, by omega⟩ := by
  rfl

/-- Append a single bit `bk : ZMod 2` to the end of a length-`k` bit prefix `Fin k → ZMod 2`. -/
def snocBit {k : ℕ} (bPre : Fin k → ZMod 2) (bk : ZMod 2) : Fin (k + 1) → ZMod 2 :=
  fun i ↦ if h : i.val < k then bPre ⟨i.val, h⟩ else bk

/-- Definitional unfolding of `snocBit`. -/
lemma snocBit_def {k : ℕ} (bPre : Fin k → ZMod 2) (bk : ZMod 2) (i : Fin (k + 1)) :
    snocBit bPre bk i = if h : i.val < k then bPre ⟨i.val, h⟩ else bk := by
  rfl

@[simp]
theorem snocBit_apply_lt {k : ℕ} (bPre : Fin k → ZMod 2) (bk : ZMod 2)
    (i : Fin (k + 1)) (hi : i.val < k) :
    snocBit bPre bk i = bPre ⟨i.val, hi⟩ := by
  rw [snocBit_def, dite_eq_left hi]

@[simp]
theorem snocBit_apply_eq {k : ℕ} (bPre : Fin k → ZMod 2) (bk : ZMod 2)
    (i : Fin (k + 1)) (hi : ¬ i.val < k) :
    snocBit bPre bk i = bk := by
  rw [snocBit_def, dite_eq_right hi]

theorem snocBit_castSucc {k : ℕ} (bPre : Fin k → ZMod 2) (bk : ZMod 2) (i : Fin k) :
    snocBit bPre bk i.castSucc = bPre i := by
  rw [snocBit_def, Fin.val_castSucc, dite_eq_left i.isLt]

theorem snocBit_last {k : ℕ} (bPre : Fin k → ZMod 2) (bk : ZMod 2) :
    snocBit bPre bk (Fin.last k) = bk := by
  rw [snocBit_def, Fin.val_last, dite_eq_right (lt_irrefl k)]

/-- Equivalence between `((Fin k → ZMod 2) × ZMod 2)` and `Fin (k + 1) → ZMod 2` via `snocBit`. -/
def snocBitEquiv (k : ℕ) : ((Fin k → ZMod 2) × ZMod 2) ≃ (Fin (k + 1) → ZMod 2) where
  toFun p := snocBit p.1 p.2
  invFun b := (fun i ↦ b i.castSucc, b (Fin.last k))
  left_inv := fun ⟨bPre, bk⟩ ↦ by
    ext i
    · exact snocBit_castSucc bPre bk i
    · exact snocBit_last bPre bk
  right_inv b := by
    ext i; dsimp [snocBit]
    split_ifs with h
    · rfl
    · congr 1; ext; dsimp; omega

@[simp]
theorem snocBitEquiv_apply (k : ℕ) (p : (Fin k → ZMod 2) × ZMod 2) :
    snocBitEquiv k p = snocBit p.1 p.2 := by
  rfl

/-- Prepend a single bit `bk : ZMod 2` to a length-`(m - (k + 1))` suffix to obtain a
length-`(m - k)` suffix when `k + 1 ≤ m`. -/
def consSuffixBit {m k : ℕ} (hk : k + 1 ≤ m) (bk : ZMod 2)
    (bSuf : Fin (m - (k + 1)) → ZMod 2) : Fin (m - k) → ZMod 2 :=
  fun j ↦ if _ : j.val = 0 then bk else bSuf ⟨j.val - 1, by omega⟩

/-- Equivalence splitting `Fin (m - k) → ZMod 2` into its head bit `ZMod 2` and tail
`Fin (m - (k + 1)) → ZMod 2` when `k + 1 ≤ m`. -/
def consSuffixBitEquiv {m k : ℕ} (hk : k + 1 ≤ m) :
    (ZMod 2 × (Fin (m - (k + 1)) → ZMod 2)) ≃ (Fin (m - k) → ZMod 2) where
  toFun p := consSuffixBit hk p.1 p.2
  invFun s := (s ⟨0, by omega⟩, fun j ↦ s ⟨j.val + 1, by omega⟩)
  left_inv := fun ⟨bk, bSuf⟩ ↦ by
    ext j
    · dsimp [consSuffixBit]
    · dsimp [consSuffixBit]
  right_inv s := by
    ext j; dsimp [consSuffixBit]
    split_ifs with h
    · exact congrArg s (Fin.ext h.symm)
    · congr 1; ext; dsimp; omega

/-- Compatibility between extending the prefix by `bk` and prepending `bk` to the suffix. -/
theorem bitPrefixSuffixEquiv_snocBit {m k : ℕ} (hk : k + 1 ≤ m)
    (bPre : Fin k → ZMod 2) (bk : ZMod 2) (bSuf : Fin (m - (k + 1)) → ZMod 2) :
    bitPrefixSuffixEquiv hk (snocBit bPre bk, bSuf) =
      bitPrefixSuffixEquiv (by omega : k ≤ m) (bPre, consSuffixBit hk bk bSuf) := by
  ext i
  dsimp [bitPrefixSuffixEquiv, snocBit, consSuffixBit]
  by_cases h1 : i.val < k
  · have h2 : i.val < k + 1 := by omega
    rw [dite_eq_left h2, dite_eq_left h1, dite_eq_left h1]
  · by_cases h2 : i.val < k + 1
    · have h3 : i.val - k = 0 := by omega
      rw [dite_eq_left h2, dite_eq_right h1, dite_eq_right h1, dite_eq_left h3]
    · have h3 : i.val - k ≠ 0 := by omega
      rw [dite_eq_right h2, dite_eq_right h1, dite_eq_right h3]
      congr 1

end BitVectorSplitting

/-! ### Stage 1: Order-$m$ Modulation Partition (MP) and bit subchannels (Eqs. (1), (4), (5), (9))
-/

section ModulationPartitionDefs

variable {X Y : Type*} {m : ℕ}

/-- Prefix-conditioned channel mapping a length-`r` bit prefix `b₁^r : Fin r → ZMod 2` (`r ≤ m`)
to the output distribution on `Y` obtained by averaging `W (φ b₁^m)` uniformly over all suffixes
`b_{r+1}^m ∈ {0, 1}^{m-r}`. -/
def prefixChannel (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) {r : ℕ} (hr : r ≤ m) :
    DiscreteChannel (Fin r → ZMod 2) Y :=
  fun bPre ↦ (PMF.uniformFintype (Fin (m - r) → ZMod 2)).bind fun bSuf ↦
    W (φ (bitPrefixSuffixEquiv hr (bPre, bSuf)))

/-- Definitional unfolding of `prefixChannel`. -/
lemma prefixChannel_def (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) {r : ℕ}
    (hr : r ≤ m) (bPre : Fin r → ZMod 2) :
    prefixChannel W φ hr bPre =
      (PMF.uniformFintype (Fin (m - r) → ZMod 2)).bind fun bSuf ↦
        W (φ (bitPrefixSuffixEquiv hr (bPre, bSuf))) := by
  rfl

/-- Real-valued prefix-conditioned transition probability $\Pr(y \mid b_1^r)$ (Eq. (5)). -/
def prefixTransProb (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) {r : ℕ} (hr : r ≤ m)
    (bPre : Fin r → ZMod 2) (y : Y) : ℝ :=
  (prefixChannel W φ hr bPre y).toReal

/-- Definitional unfolding of `prefixTransProb`. -/
lemma prefixTransProb_def (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) {r : ℕ}
    (hr : r ≤ m) (bPre : Fin r → ZMod 2) (y : Y) :
    prefixTransProb W φ hr bPre y = (prefixChannel W φ hr bPre y).toReal := by
  rfl

/-- Nonnegativity of `prefixTransProb`. -/
theorem prefixTransProb_nonneg (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) {r : ℕ}
    (hr : r ≤ m) (bPre : Fin r → ZMod 2) (y : Y) :
    0 ≤ prefixTransProb W φ hr bPre y :=
  ENNReal.toReal_nonneg

/-- Explicit suffix-averaging formula for $\Pr(y \mid b_1^r)$ (Eq. (5)):
$\Pr(y \mid b_1^r) = \frac{1}{2^{m - r}} \sum_{b_{r+1}^m \in \{0, 1\}^{m - r}}
W(y \mid \varphi(b_1^m))$. -/
theorem prefixTransProb_eq_sum (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) {r : ℕ}
    (hr : r ≤ m) (bPre : Fin r → ZMod 2) (y : Y) :
    prefixTransProb W φ hr bPre y =
      (1 / (2 : ℝ) ^ (m - r)) *
        ∑ bSuf : Fin (m - r) → ZMod 2,
          (W (φ (bitPrefixSuffixEquiv hr (bPre, bSuf))) y).toReal := by
  rw [prefixTransProb_def, prefixChannel_def, ← channelOutputPMF_def,
    toReal_channelOutputPMF_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun bSuf _ ↦ ?_
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card 2,
    Nat.cast_pow, Nat.cast_ofNat, one_div]

/-- One-step prefix marginalization relation:
$\Pr(y \mid b_1^k) = \frac{1}{2} \sum_{b_{k+1} \in \{0, 1\}} \Pr(y \mid (b_1^k, b_{k+1}))$. -/
theorem prefixTransProb_eq_half_sum_snocBit (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X)
    {k : ℕ} (hk : k + 1 ≤ m) (bPre : Fin k → ZMod 2) (y : Y) :
    prefixTransProb W φ (by omega : k ≤ m) bPre y =
      (1 / 2 : ℝ) * ∑ bk : ZMod 2, prefixTransProb W φ hk (snocBit bPre bk) y := by
  simp_rw [prefixTransProb_eq_sum]
  rw [← Finset.mul_sum, ← mul_assoc]
  have hpow : (1 / (2 : ℝ) ^ (m - k)) = (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ (m - (k + 1))) := by
    have hsub : m - k = (m - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ', one_div, one_div, one_div, mul_inv]
  rw [hpow]
  congr 1
  rw [← (consSuffixBitEquiv hk).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun bk _ ↦ Finset.sum_congr rfl fun bSuf _ ↦ ?_
  rw [bitPrefixSuffixEquiv_snocBit hk bPre bk bSuf]
  rfl

/-- The $k$-th bit subchannel $W_k$ (`k : Fin m`) under the order-$m$ modulation partition (MP)
$\varphi : W \to (W_1, \dots, W_m)$, taking input bit $b_k \in \mathrm{ZMod}\,2$ and producing an
output pair $(y, b_1^{k-1}) \in Y \times (\mathrm{Fin}\,k.\mathrm{val} \to \mathrm{ZMod}\,2)$. -/
def bitSubchannel (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (k : Fin m) :
    DiscreteChannel (ZMod 2) (Y × (Fin k.val → ZMod 2)) :=
  fun bk ↦ (PMF.uniformFintype (Fin k.val → ZMod 2)).bind fun bPre ↦
    (prefixChannel W φ k.is_lt (snocBit bPre bk)).map fun y ↦ (y, bPre)

/-- Definitional unfolding of `bitSubchannel`. -/
lemma bitSubchannel_def (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (k : Fin m)
    (bk : ZMod 2) :
    bitSubchannel W φ k bk =
      (PMF.uniformFintype (Fin k.val → ZMod 2)).bind fun bPre ↦
        (prefixChannel W φ k.is_lt (snocBit bPre bk)).map fun y ↦ (y, bPre) := by
  rfl

/-- Pointwise evaluation of `bitSubchannel W φ k bk` at `(y, bPre)`. -/
@[simp]
theorem bitSubchannel_apply (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (k : Fin m)
    (bk : ZMod 2) (y : Y) (bPre : Fin k.val → ZMod 2) :
    bitSubchannel W φ k bk (y, bPre) =
      ((2 : ℝ≥0∞) ^ k.val)⁻¹ * prefixChannel W φ k.is_lt (snocBit bPre bk) y := by
  classical
  rw [bitSubchannel_def, PMF.bind_apply, tsum_eq_single bPre]
  · rw [PMF.uniformFintype_apply, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ZMod.card 2, Nat.cast_pow, Nat.cast_ofNat, PMF.map_apply,
      tsum_eq_single y]
    · simp
    · intro y' hy'; simp [hy'.symm]
  · intro bPre' hb'; rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hb'.symm], mul_zero]

/-- Real transition probability of `bitSubchannel W φ k` in terms of `prefixTransProb`:
$W_k(y, b_1^{k-1} \mid b_k) = \frac{1}{2^{k-1}} \Pr(y \mid b_1^k)$. -/
theorem toReal_bitSubchannel_apply_eq_prefix (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X)
    (k : Fin m) (bk : ZMod 2) (y : Y) (bPre : Fin k.val → ZMod 2) :
    (bitSubchannel W φ k bk (y, bPre)).toReal =
      (1 / (2 : ℝ) ^ k.val) * prefixTransProb W φ k.is_lt (snocBit bPre bk) y := by
  rw [bitSubchannel_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, one_div, prefixTransProb_def]

/-- Exact transition probability formula for the $k$-th bit subchannel $W_k$ (Eq. (1)):
$W_k(y, b_1^{k-1} \mid b_k) = \frac{1}{2^{m - 1}} \sum_{b_{k+1}^m \in \{0, 1\}^{m - k}}
W(y \mid \varphi(b_1^m))$. -/
theorem toReal_bitSubchannel_apply (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X)
    (k : Fin m) (bk : ZMod 2) (y : Y) (bPre : Fin k.val → ZMod 2) :
    (bitSubchannel W φ k bk (y, bPre)).toReal =
      (1 / (2 : ℝ) ^ (m - 1)) *
        ∑ bSuf : Fin (m - (k.val + 1)) → ZMod 2,
          (W (φ (bitPrefixSuffixEquiv k.is_lt (snocBit bPre bk, bSuf))) y).toReal := by
  rw [toReal_bitSubchannel_apply_eq_prefix, prefixTransProb_eq_sum, ← mul_assoc]
  congr 1
  have hpow : k.val + (m - (k.val + 1)) = m - 1 := by omega
  rw [one_div, one_div, one_div, ← mul_inv, ← pow_add, hpow]

/-- Uniform output marginal of the $k$-th bit subchannel $W_k$ at `(y, bPre)`:
$(\mathrm{symOutputPMF}\,W_k)(y, b_1^{k-1}) = \frac{1}{2^{k-1}} \Pr(y \mid b_1^{k-1})$. -/
theorem toReal_symOutputPMF_bitSubchannel_apply (W : DiscreteChannel X Y)
    (φ : (Fin m → ZMod 2) → X) (k : Fin m) (y : Y) (bPre : Fin k.val → ZMod 2) :
    (symOutputPMF (bitSubchannel W φ k) (y, bPre)).toReal =
      (1 / (2 : ℝ) ^ k.val) * prefixTransProb W φ (by omega : k.val ≤ m) bPre y := by
  rw [toReal_symOutputPMF_apply, ZMod.card 2, Nat.cast_ofNat]
  simp_rw [toReal_bitSubchannel_apply_eq_prefix]
  rw [← Finset.mul_sum, ← Finset.mul_sum, prefixTransProb_eq_half_sum_snocBit W φ k.is_lt bPre y]
  ring

end ModulationPartitionDefs

/-! ### Bit subchannel capacity, dispersion, and Eq. (2) mutual information chain -/

section ModulationPartitionCapacity

variable {X Y : Type*} [Fintype Y] {m : ℕ}

private lemma sum_snocBit {k : ℕ} (g : (Fin (k + 1) → ZMod 2) → ℝ) :
    (∑ bPre : Fin k → ZMod 2, ∑ bk : ZMod 2, g (snocBit bPre bk)) =
      ∑ b : Fin (k + 1) → ZMod 2, g b := by
  rw [← (snocBitEquiv k).sum_comp, Fintype.sum_prod_type]; rfl

/-- Explicit bit subchannel capacity formula (Eq. (4)):
$I(W_k) = \sum_{b_1^k \in \{0, 1\}^k} \sum_{y \in Y} \frac{\Pr(y \mid b_1^k)}{2^k}
\log_2 \frac{\Pr(y \mid b_1^k)}{\Pr(y \mid b_1^{k-1})}$. -/
theorem bitSubchannel_symCapacity_eq_sum (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X)
    (k : Fin m) :
    symCapacity (bitSubchannel W φ k) =
      ∑ b : Fin (k.val + 1) → ZMod 2, ∑ y : Y,
        (prefixTransProb W φ k.is_lt b y / (2 : ℝ) ^ (k.val + 1)) *
          Real.logb 2 (prefixTransProb W φ k.is_lt b y /
            prefixTransProb W φ (by omega : k.val ≤ m) (fun i ↦ b i.castSucc) y) := by
  rw [symCapacity_eq_sum]
  simp_rw [← toReal_symOutputPMF_apply (bitSubchannel W φ k), Fintype.sum_prod_type, ZMod.card 2,
    Nat.cast_ofNat]
  have h1 :
      (∑ bk : ZMod 2, ∑ y : Y, ∑ bPre : Fin k.val → ZMod 2,
        (1 / 2 : ℝ) * (bitSubchannel W φ k bk (y, bPre)).toReal *
          Real.logb 2 ((bitSubchannel W φ k bk (y, bPre)).toReal /
            (symOutputPMF (bitSubchannel W φ k) (y, bPre)).toReal)) =
      ∑ bk : ZMod 2, ∑ bPre : Fin k.val → ZMod 2, ∑ y : Y,
        (prefixTransProb W φ k.is_lt (snocBit bPre bk) y / (2 : ℝ) ^ (k.val + 1)) *
          Real.logb 2 (prefixTransProb W φ k.is_lt (snocBit bPre bk) y /
            prefixTransProb W φ (by omega : k.val ≤ m)
              (fun i ↦ snocBit bPre bk i.castSucc) y) := by
    refine Finset.sum_congr rfl fun bk _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun bPre _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hpre : (fun i : Fin k.val ↦ snocBit bPre bk i.castSucc) = bPre := by
      ext i; exact snocBit_castSucc bPre bk i
    rw [hpre, toReal_bitSubchannel_apply_eq_prefix, toReal_symOutputPMF_bitSubchannel_apply]
    have hpow_ne : (1 / (2 : ℝ) ^ k.val) ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ hpow_ne]; congr 1; rw [pow_succ]; ring
  rw [h1, Finset.sum_comm]
  exact sum_snocBit fun b ↦ ∑ y : Y,
    (prefixTransProb W φ k.is_lt b y / (2 : ℝ) ^ (k.val + 1)) *
      Real.logb 2 (prefixTransProb W φ k.is_lt b y /
        prefixTransProb W φ (by omega : k.val ≤ m) (fun i ↦ b i.castSucc) y)

/-- Explicit bit subchannel dispersion formula (Eq. (9)):
$V_k = \sum_{b_1^k \in \{0, 1\}^k} \sum_{y \in Y} \frac{\Pr(y \mid b_1^k)}{2^k}
\bigl[\log_2 \frac{\Pr(y \mid b_1^k)}{\Pr(y \mid b_1^{k-1})}\bigr]^2 - I(W_k)^2$. -/
theorem bitSubchannel_symDispersion_eq_sum (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X)
    (k : Fin m) :
    symDispersion (bitSubchannel W φ k) =
      (∑ b : Fin (k.val + 1) → ZMod 2, ∑ y : Y,
        (prefixTransProb W φ k.is_lt b y / (2 : ℝ) ^ (k.val + 1)) *
          (Real.logb 2 (prefixTransProb W φ k.is_lt b y /
            prefixTransProb W φ (by omega : k.val ≤ m) (fun i ↦ b i.castSucc) y)) ^ 2) -
        (symCapacity (bitSubchannel W φ k)) ^ 2 := by
  rw [symDispersion_eq_sum_sub_sq]; congr 1
  simp_rw [Fintype.sum_prod_type, ZMod.card 2, Nat.cast_ofNat]
  have h1 :
      (∑ bk : ZMod 2, ∑ y : Y, ∑ bPre : Fin k.val → ZMod 2,
        (1 / 2 : ℝ) * (bitSubchannel W φ k bk (y, bPre)).toReal *
          (Real.logb 2 ((bitSubchannel W φ k bk (y, bPre)).toReal /
            (symOutputPMF (bitSubchannel W φ k) (y, bPre)).toReal)) ^ 2) =
      ∑ bk : ZMod 2, ∑ bPre : Fin k.val → ZMod 2, ∑ y : Y,
        (prefixTransProb W φ k.is_lt (snocBit bPre bk) y / (2 : ℝ) ^ (k.val + 1)) *
          (Real.logb 2 (prefixTransProb W φ k.is_lt (snocBit bPre bk) y /
            prefixTransProb W φ (by omega : k.val ≤ m)
              (fun i ↦ snocBit bPre bk i.castSucc) y)) ^ 2 := by
    refine Finset.sum_congr rfl fun bk _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun bPre _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hpre : (fun i : Fin k.val ↦ snocBit bPre bk i.castSucc) = bPre := by
      ext i; exact snocBit_castSucc bPre bk i
    rw [hpre, toReal_bitSubchannel_apply_eq_prefix, toReal_symOutputPMF_bitSubchannel_apply]
    have hpow_ne : (1 / (2 : ℝ) ^ k.val) ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ hpow_ne]; congr 1; rw [pow_succ]; ring
  rw [h1, Finset.sum_comm]
  exact sum_snocBit fun b ↦ ∑ y : Y,
    (prefixTransProb W φ k.is_lt b y / (2 : ℝ) ^ (k.val + 1)) *
      (Real.logb 2 (prefixTransProb W φ k.is_lt b y /
        prefixTransProb W φ (by omega : k.val ≤ m) (fun i ↦ b i.castSucc) y)) ^ 2


end ModulationPartitionCapacity

end Papers.arxiv_2011_10308

end
