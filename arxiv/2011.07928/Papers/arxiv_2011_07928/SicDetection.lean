module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikun Mei, Zhen Gao, Yongpeng Wu, Wei Chen,
   Jun Zhang, Derrick Wing Kwan Ng, Marco Di Renzo, "Compressive Sensing Based Joint Activity
   and Data Detection for Grant-Free Massive IoT Access", arXiv:2011.07928 (v1),
   https://arxiv.org/abs/2011.07928v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2011_07928.OampAlgorithms

import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Successive Interference Cancellation Based Joint Activity and Data Detection

Formalization under standard Lean axioms of successive interference cancellation (SIC) residual
subtraction, sparsity reduction, bit-labeled constellations, exact soft-decision log-likelihood
ratios (LLRs), max-log approximate LLRs (ALLRs), reliability-ordered active device selection,
block channel coding/modulation interfaces, and iterative SIC-based OAMP-MMV-SSL and OAMP-MMV-ASL
algorithms from Mei, Gao, Wu, Chen, Zhang, Ng, and Di Renzo (`arXiv:2011.07928v1`).

## Main declarations

- **SIC residual & sparsity**: `sicResidualVec`, `sicResidualMatrix`, `sicResidualVec_eq_compl_sum`,
  `sicResidualVec_trans_of_disjoint`, `sicResidualMatrix_col_eq`, `l0Norm_sicMasked_eq`,
  `l0Norm_sicMasked_lt`.
- **Bit-labeled constellations, LLR & ALLR**: `BitLabeledConstellation`, `qpskBitLabeled`,
  `zeroBitIndices`, `oneBitIndices`, `coordDistSq`, `coordDistSq_eq_normSq_sub`, `exactBitLlr`,
  `exactBitLlr_eq_bayesLogOdds`, `minBitDistSq`, `approxBitLlr`,
  `abs_exactBitLlr_sub_approxBitLlr_le`, `exactBitLlr_eq_approxBitLlr_of_bpsk`,
  `tendsto_mul_exactBitLlr_nhdsGT_zero`, `avgApproxLlr`, `avgApproxLlr_nonneg`.
- **SIC-based OAMP-MMV**: `llrDescOrder`, `selectTopActiveDevices`,
  `llr_ge_of_mem_selectTopActiveDevices`, `nearestSymbolIndex`, `BlockChannelCodec`,
  `hardDecisionCodec`, `hardDecisionCodec_decode_encode`, `SicIterate`, `sicInit`, `sicStep`,
  `sicRun`, `sicOampSslRun`, `sicOampAslRun`, `sicStep_kappa_mono`, `sicRun_terminates`,
  `sicRun_yRes_eq_of_disjoint`, `sicOamp_qpsk_partialDft_joint`.

## Source correspondence

- `massive_access_v4.tex` (`arXiv:2011.07928v1`), Section III-D
  (, lines 529–611): residual signal (, Eq. (37), Fig. 4
  ), exact LLR (, Eq. (38)), max-log ALLR (,
  Eq. (39)), average ALLR (, Eq. (40)), and Algorithm 3
  (, lines 579–611).

## Formalization Notes

None in Section III-D; `sicOampSslRun` and `sicOampAslRun` inherit `phaseTransitionInit` via
`oampSslRun` and `oampAslRun` (see `README.md#formalization-notes`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2011_07928

private lemma withDensity_sum_dirac_apply {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset ι) (x : ι → α) (w : α → ℝ≥0∞)
    {A : Set α} (hA : MeasurableSet A) :
    ((∑ i ∈ s, Measure.dirac (x i)).withDensity w) A = ∑ i ∈ s, A.indicator w (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, withDensity_add_measure, add_apply, ih, Finset.sum_insert hi,
      withDensity_apply _ hA, restrict_dirac]
    by_cases hx : x i ∈ A <;> simp [hx]

private lemma log_sum_exp_neg_div_bounds {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {sigmaSq : ℝ} (hsig : 0 < sigmaSq) (d : ι → ℝ) :
    let m := s.inf' hs d;
    -(1 / sigmaSq) * m ≤ Real.log (∑ i ∈ s, Real.exp (-(1 / sigmaSq) * d i)) ∧
      Real.log (∑ i ∈ s, Real.exp (-(1 / sigmaSq) * d i)) ≤
        -(1 / sigmaSq) * m + Real.log (s.card : ℝ) := by
  intro m; obtain ⟨i₀, hi₀, hdi₀⟩ := Finset.exists_mem_eq_inf' hs d
  have hsum_pos : 0 < ∑ i ∈ s, Real.exp (-(1 / sigmaSq) * d i) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs
  have hlow : Real.exp (-(1 / sigmaSq) * m) ≤ ∑ i ∈ s, Real.exp (-(1 / sigmaSq) * d i) := by
    rw [show m = d i₀ from hdi₀]
    exact Finset.single_le_sum (f := fun i ↦ Real.exp (-(1 / sigmaSq) * d i))
      (fun _ _ ↦ (Real.exp_pos _).le) hi₀
  have hhigh : ∑ i ∈ s, Real.exp (-(1 / sigmaSq) * d i) ≤
      (s.card : ℝ) * Real.exp (-(1 / sigmaSq) * m) := by
    calc ∑ i ∈ s, Real.exp (-(1 / sigmaSq) * d i)
        ≤ ∑ _ ∈ s, Real.exp (-(1 / sigmaSq) * m) := Finset.sum_le_sum fun i hi ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Finset.inf'_le d hi)
            (neg_nonpos.mpr (one_div_nonneg.mpr hsig.le)))
      _ = (s.card : ℝ) * Real.exp (-(1 / sigmaSq) * m) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  refine ⟨?_, (Real.log_le_log hsum_pos hhigh).trans_eq ?_⟩
  · rw [← Real.log_exp (-(1 / sigmaSq) * m)]; exact Real.log_le_log (Real.exp_pos _) hlow
  · rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, add_comm]

/-! ### SIC Residual Signal and Sparsity Reduction -/

/-- Residual received vector `y - \sum_{k \in \kappa} \tilde{x}_k s_k` after cancelling `kappa`. -/
def sicResidualVec {M K : ℕ} (s : Fin K → Fin M → ℂ) (y : Fin M → ℂ) (kappa : Finset (Fin K))
    (xTilde : Fin K → ℂ) : Fin M → ℂ := y - ∑ k ∈ kappa, xTilde k • s k
/-- Definitional equality for `sicResidualVec`. -/
theorem sicResidualVec_def {M K : ℕ} (s : Fin K → Fin M → ℂ) (y : Fin M → ℂ)
    (kappa : Finset (Fin K)) (xTilde : Fin K → ℂ) :
    sicResidualVec s y kappa xTilde = y - ∑ k ∈ kappa, xTilde k • s k := rfl
/-- Entrywise evaluation of `sicResidualVec`. -/
@[simp, grind =] theorem sicResidualVec_apply {M K : ℕ} (s : Fin K → Fin M → ℂ) (y : Fin M → ℂ)
    (kappa : Finset (Fin K)) (xTilde : Fin K → ℂ) (m : Fin M) :
    sicResidualVec s y kappa xTilde m = y m - ∑ k ∈ kappa, xTilde k * s k m := by
  simp [sicResidualVec]

/-- Residual received matrix `Y_{m,t} - \sum_{k \in \kappa} \widetilde{S}_{m,k} \widetilde{X}_{k,t}`
across `M` subcarriers and `T` symbol slots. -/
def sicResidualMatrix {M K T : ℕ} (STilde : Matrix (Fin M) (Fin K) ℂ)
    (Y : Matrix (Fin M) (Fin T) ℂ) (kappa : Finset (Fin K)) (XTilde : Matrix (Fin K) (Fin T) ℂ) :
    Matrix (Fin M) (Fin T) ℂ :=
  Matrix.of fun m t ↦ Y m t - ∑ k ∈ kappa, STilde m k * XTilde k t
/-- Definitional equality for `sicResidualMatrix`. -/
theorem sicResidualMatrix_def {M K T : ℕ} (STilde : Matrix (Fin M) (Fin K) ℂ)
    (Y : Matrix (Fin M) (Fin T) ℂ) (kappa : Finset (Fin K)) (XTilde : Matrix (Fin K) (Fin T) ℂ) :
    sicResidualMatrix STilde Y kappa XTilde =
      Matrix.of fun m t ↦ Y m t - ∑ k ∈ kappa, STilde m k * XTilde k t := rfl
/-- Entrywise evaluation of `sicResidualMatrix`. -/
@[simp, grind =] theorem sicResidualMatrix_apply {M K T : ℕ} (STilde : Matrix (Fin M) (Fin K) ℂ)
    (Y : Matrix (Fin M) (Fin T) ℂ) (kappa : Finset (Fin K)) (XTilde : Matrix (Fin K) (Fin T) ℂ)
    (m : Fin M) (t : Fin T) :
    sicResidualMatrix STilde Y kappa XTilde m t = Y m t - ∑ k ∈ kappa, STilde m k * XTilde k t :=
  rfl

/-- Exact cancellation identity: when `xTilde` agrees with `sparseSymbolVec alpha x` on `kappa`,
the SIC residual retains only devices in `Finset.univ \ kappa` plus noise `w`. -/
theorem sicResidualVec_eq_compl_sum {M K : ℕ} (s : Fin K → Fin M → ℂ) (alpha : Fin K → Bool)
    (x : Fin K → ℂ) (w y : Fin M → ℂ) (kappa : Finset (Fin K)) (xTilde : Fin K → ℂ)
    (hy : y = (∑ k : Fin K, sparseSymbolVec alpha x k • s k) + w)
    (hx : ∀ k ∈ kappa, xTilde k = sparseSymbolVec alpha x k) :
    sicResidualVec s y kappa xTilde =
      (∑ k ∈ Finset.univ \ kappa, sparseSymbolVec alpha x k • s k) + w := by
  have hc : (∑ k ∈ kappa, xTilde k • s k) = ∑ k ∈ kappa, sparseSymbolVec alpha x k • s k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hx k hk]
  rw [sicResidualVec_def, hy, ← Finset.sum_sdiff (Finset.subset_univ kappa), hc]; abel

/-- Cumulative subtraction identity for two sequential SIC stages on disjoint device sets. -/
theorem sicResidualVec_trans_of_disjoint {M K : ℕ} (s : Fin K → Fin M → ℂ) (y : Fin M → ℂ)
    {kappa₁ kappa₂ : Finset (Fin K)} (hdisj : Disjoint kappa₁ kappa₂)
    (xTilde₁ xTilde₂ xTilde : Fin K → ℂ)
    (hx₁ : ∀ k ∈ kappa₁, xTilde₁ k = xTilde k) (hx₂ : ∀ k ∈ kappa₂, xTilde₂ k = xTilde k) :
    sicResidualVec s (sicResidualVec s y kappa₁ xTilde₁) kappa₂ xTilde₂ =
      sicResidualVec s y (kappa₁ ∪ kappa₂) xTilde := by
  rw [sicResidualVec_def, sicResidualVec_def, sicResidualVec_def, sub_sub, Finset.sum_union hdisj,
    Finset.sum_congr rfl fun k hk ↦ congrArg (· • s k) (hx₁ k hk),
    Finset.sum_congr rfl fun k hk ↦ congrArg (· • s k) (hx₂ k hk)]

/-- Column-wise matrix-vector representation and error-propagation decomposition of
`sicResidualMatrix` on `mmvReceivedMatrix STilde X W`. -/
theorem sicResidualMatrix_col_eq {M K T : ℕ} (STilde : Matrix (Fin M) (Fin K) ℂ)
    (X XTilde : Matrix (Fin K) (Fin T) ℂ) (W Y : Matrix (Fin M) (Fin T) ℂ)
    (kappa : Finset (Fin K)) (t : Fin T) :
    (fun m ↦ sicResidualMatrix STilde Y kappa XTilde m t) =
        (fun m ↦ Y m t) - STilde *ᵥ (fun k ↦ if k ∈ kappa then XTilde k t else 0) ∧
      (fun m ↦ sicResidualMatrix STilde (mmvReceivedMatrix STilde X W) kappa XTilde m t) =
        STilde *ᵥ (fun k ↦ if k ∈ kappa then 0 else X k t) +
          STilde *ᵥ (fun k ↦ if k ∈ kappa then X k t - XTilde k t else 0) + (fun m ↦ W m t) := by
  refine ⟨funext fun m ↦ ?_, funext fun m ↦ ?_⟩
  · simp only [sicResidualMatrix_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, mul_ite, mul_zero,
      Finset.sum_ite_mem, Finset.univ_inter]
  · simp only [sicResidualMatrix_apply, mmvReceivedMatrix_apply, Matrix.mul_apply, Pi.add_apply,
      Matrix.mulVec, dotProduct]
    have hmask : (∑ k : Fin K, STilde m k * (if k ∈ kappa then 0 else X k t)) =
        ∑ k ∈ Finset.univ \ kappa, STilde m k * X k t := by
      have h₁ : (∑ k ∈ Finset.univ \ kappa, STilde m k * (if k ∈ kappa then 0 else X k t)) =
          ∑ k ∈ Finset.univ \ kappa, STilde m k * X k t :=
        Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_sdiff.mp hk).2]
      have h₂ : (∑ k ∈ kappa, STilde m k * (if k ∈ kappa then 0 else X k t)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [hk]
      rw [← Finset.sum_sdiff (Finset.subset_univ kappa), h₁, h₂, add_zero]
    have herr : (∑ k : Fin K, STilde m k * (if k ∈ kappa then X k t - XTilde k t else 0)) =
        (∑ k ∈ kappa, STilde m k * X k t) - ∑ k ∈ kappa, STilde m k * XTilde k t := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, mul_sub,
        Finset.sum_sub_distrib]
    rw [← Finset.sum_sdiff (Finset.subset_univ kappa), hmask, herr]; ring

/-- Exact `ℓ₀` sparsity accounting after masking out `kappa`. -/
theorem l0Norm_sicMasked_eq {K : ℕ} (kappa : Finset (Fin K)) (x : Fin K → ℂ) :
    l0Norm (fun k ↦ if k ∈ kappa then 0 else x k) + (kappa ∩ symbolSupport x).card = l0Norm x := by
  rw [l0Norm_eq_card_symbolSupport, l0Norm_eq_card_symbolSupport]
  have hs : symbolSupport (fun k ↦ if k ∈ kappa then 0 else x k) = symbolSupport x \ kappa := by
    ext k; by_cases hk : k ∈ kappa <;> simp [hk]
  rw [hs, Finset.inter_comm, Finset.card_sdiff_add_card_inter]

/-- Strict `ℓ₀` sparsity reduction when `kappa` intersects `symbolSupport x`. -/
theorem l0Norm_sicMasked_lt {K : ℕ} (kappa : Finset (Fin K)) (x : Fin K → ℂ)
    (hne : (kappa ∩ symbolSupport x).Nonempty) :
    l0Norm (fun k ↦ if k ∈ kappa then 0 else x k) < l0Norm x := by
  have hpos := hne.card_pos; have heq := l0Norm_sicMasked_eq kappa x; omega

/-! ### Bit-Labeled Constellation, Exact LLR, Max-Log ALLR, and Average Reliability -/

/-- Discrete modulation constellation of size `2 ^ B` with bijective `B`-bit labeling and distinct
complex points. -/
@[ext] structure BitLabeledConstellation (B : ℕ) where
  /-- Underlying complex constellation of size `2 ^ B`. -/
  toConstellation : Constellation (2 ^ B)
  /-- Bijection mapping each constellation symbol index to its `B`-bit label. -/
  bitEquiv : Fin (2 ^ B) ≃ (Fin B → Bool)
  /-- Pairwise distinctness of the `2 ^ B` complex constellation symbols. -/
  symbols_injective : Function.Injective toConstellation.symbols

/-- Gray-coded QPSK bit-labeled constellation on `{1, i, -1, -i}` with labels `00, 01, 11, 10`. -/
def qpskBitLabeled : BitLabeledConstellation 2 where
  toConstellation := qpskConstellation
  bitEquiv :=
    { toFun := ![![false, false], ![false, true], ![true, true], ![true, false]]
      invFun := fun b ↦ match b 0, b 1 with
        | false, false => 0 | false, true => 1 | true, true => 2 | true, false => 3
      left_inv := fun l ↦ by fin_cases l <;> rfl
      right_inv := fun b ↦ by
        ext j; fin_cases j <;> cases h0 : b 0 <;> cases h1 : b 1 <;> simp [h0, h1] }
  symbols_injective := by
    have hsym : qpskConstellation.symbols = ![1, Complex.I, -1, -Complex.I] := rfl
    intro l₁ l₂ h; rw [hsym] at h
    fin_cases l₁ <;> fin_cases l₂ <;> simp [Complex.ext_iff] at h ⊢ <;> norm_num at h

/-- Subset of constellation indices whose `b`-th bit equals `0` (`false`). -/
def zeroBitIndices {B : ℕ} (bc : BitLabeledConstellation B) (b : Fin B) : Finset (Fin (2 ^ B)) :=
  Finset.univ.filter fun l ↦ bc.bitEquiv l b = false
/-- Definitional equality for `zeroBitIndices`. -/
theorem zeroBitIndices_def {B : ℕ} (bc : BitLabeledConstellation B) (b : Fin B) :
    zeroBitIndices bc b = Finset.univ.filter fun l ↦ bc.bitEquiv l b = false := rfl
/-- Membership characterization for `zeroBitIndices`. -/
@[simp, grind =] theorem mem_zeroBitIndices {B : ℕ} (bc : BitLabeledConstellation B) (b : Fin B)
    (l : Fin (2 ^ B)) : l ∈ zeroBitIndices bc b ↔ bc.bitEquiv l b = false := by
  simp [zeroBitIndices]

/-- Subset of constellation indices whose `b`-th bit equals `1` (`true`). -/
def oneBitIndices {B : ℕ} (bc : BitLabeledConstellation B) (b : Fin B) : Finset (Fin (2 ^ B)) :=
  Finset.univ.filter fun l ↦ bc.bitEquiv l b = true
/-- Definitional equality for `oneBitIndices`. -/
theorem oneBitIndices_def {B : ℕ} (bc : BitLabeledConstellation B) (b : Fin B) :
    oneBitIndices bc b = Finset.univ.filter fun l ↦ bc.bitEquiv l b = true := rfl
/-- Membership characterization for `oneBitIndices`. -/
@[simp, grind =] theorem mem_oneBitIndices {B : ℕ} (bc : BitLabeledConstellation B) (b : Fin B)
    (l : Fin (2 ^ B)) : l ∈ oneBitIndices bc b ↔ bc.bitEquiv l b = true := by
  simp [oneBitIndices]

/-- Disjointness of `zeroBitIndices bc b` and `oneBitIndices bc b`. -/
theorem disjoint_zeroBitIndices_oneBitIndices {B : ℕ} (bc : BitLabeledConstellation B)
    (b : Fin B) : Disjoint (zeroBitIndices bc b) (oneBitIndices bc b) := by
  rw [Finset.disjoint_left]; intro l h0 h1
  rw [mem_zeroBitIndices] at h0; rw [mem_oneBitIndices, h0] at h1; exact Bool.false_ne_true h1
/-- `zeroBitIndices bc b` and `oneBitIndices bc b` partition `Fin (2 ^ B)`. -/
theorem zeroBitIndices_union_oneBitIndices {B : ℕ} (bc : BitLabeledConstellation B) (b : Fin B) :
    zeroBitIndices bc b ∪ oneBitIndices bc b = Finset.univ := by
  ext l; cases h : bc.bitEquiv l b <;> simp [h]

private lemma card_zeroBitIndices_eq_card_oneBitIndices {B : ℕ} (bc : BitLabeledConstellation B)
    (b : Fin B) : (zeroBitIndices bc b).card = (oneBitIndices bc b).card := by
  refine Finset.card_bij (fun l _ ↦ bc.bitEquiv.symm (Function.update (bc.bitEquiv l) b true))
    (fun l _ ↦ by simp [Function.update_self]) ?_ ?_
  · intro l₁ hl₁ l₂ hl₂ heq; rw [mem_zeroBitIndices] at hl₁ hl₂
    have hupd := congr_arg bc.bitEquiv heq; simp only [Equiv.apply_symm_apply] at hupd
    apply bc.bitEquiv.injective; ext j
    by_cases hjb : j = b
    · subst hjb; rw [hl₁, hl₂]
    · simpa [Function.update_of_ne hjb] using congr_fun hupd j
  · intro l hl; rw [mem_oneBitIndices] at hl
    refine ⟨bc.bitEquiv.symm (Function.update (bc.bitEquiv l) b false),
      by simp [Function.update_self], bc.bitEquiv.injective ?_⟩
    simp only [Equiv.apply_symm_apply, Function.update_idem]
    ext j; by_cases hjb : j = b <;> simp [hjb, hl]

/-- For every bit position `b : Fin B`, `zeroBitIndices bc b` has cardinality `2 ^ (B - 1)`. -/
theorem card_zeroBitIndices {B : ℕ} (bc : BitLabeledConstellation B) (b : Fin B) :
    (zeroBitIndices bc b).card = 2 ^ (B - 1) := by
  have hsum : (zeroBitIndices bc b).card + (oneBitIndices bc b).card = 2 ^ B := by
    rw [← Finset.card_union_of_disjoint (disjoint_zeroBitIndices_oneBitIndices bc b),
      zeroBitIndices_union_oneBitIndices, Finset.card_univ, Fintype.card_fin]
  have heq := card_zeroBitIndices_eq_card_oneBitIndices bc b
  have hpow : 2 ^ B = 2 * 2 ^ (B - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel b.pos, pow_succ, mul_comm]
  omega
/-- For every bit position `b : Fin B`, `oneBitIndices bc b` has cardinality `2 ^ (B - 1)`. -/
theorem card_oneBitIndices {B : ℕ} (bc : BitLabeledConstellation B) (b : Fin B) :
    (oneBitIndices bc b).card = 2 ^ (B - 1) := by
  rw [← card_zeroBitIndices_eq_card_oneBitIndices, card_zeroBitIndices]
/-- Nonemptiness of `zeroBitIndices bc b`. -/
theorem zeroBitIndices_nonempty {B : ℕ} (bc : BitLabeledConstellation B) (b : Fin B) :
    (zeroBitIndices bc b).Nonempty :=
  Finset.card_pos.mp (by rw [card_zeroBitIndices]; exact Nat.two_pow_pos _)
/-- Nonemptiness of `oneBitIndices bc b`. -/
theorem oneBitIndices_nonempty {B : ℕ} (bc : BitLabeledConstellation B) (b : Fin B) :
    (oneBitIndices bc b).Nonempty :=
  Finset.card_pos.mp (by rw [card_oneBitIndices]; exact Nat.two_pow_pos _)

/-- Squared Euclidean distance `(xHat.re - a.re)^2 + (xHat.im - a.im)^2` in constellation plane. -/
def coordDistSq (xHat a : ℂ) : ℝ := (xHat.re - a.re) ^ 2 + (xHat.im - a.im) ^ 2
/-- Definitional equality for `coordDistSq`. -/
theorem coordDistSq_def (xHat a : ℂ) :
    coordDistSq xHat a = (xHat.re - a.re) ^ 2 + (xHat.im - a.im) ^ 2 := rfl
/-- Evaluation of `coordDistSq`. -/
@[simp, grind =] theorem coordDistSq_apply (xHat a : ℂ) :
    coordDistSq xHat a = (xHat.re - a.re) ^ 2 + (xHat.im - a.im) ^ 2 := rfl
/-- Euclidean coordinate squared distance equals complex squared modulus `‖xHat - a‖ ^ 2`. -/
theorem coordDistSq_eq_normSq_sub (xHat a : ℂ) :
    coordDistSq xHat a = ‖xHat - a‖ ^ 2 := by
  rw [coordDistSq_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im]
  ring

/-- Exact soft-decision log-likelihood ratio for bit `b` of complex estimate `xHat`. -/
noncomputable def exactBitLlr {B : ℕ} (bc : BitLabeledConstellation B) (sigmaSq : ℝ) (xHat : ℂ)
    (b : Fin B) : ℝ := Real.log ((∑ l ∈ zeroBitIndices bc b,
      Real.exp (-(1 / sigmaSq) * coordDistSq xHat (bc.toConstellation.symbols l))) /
    (∑ l ∈ oneBitIndices bc b,
      Real.exp (-(1 / sigmaSq) * coordDistSq xHat (bc.toConstellation.symbols l))))
/-- Definitional equality for `exactBitLlr`. -/
theorem exactBitLlr_def {B : ℕ} (bc : BitLabeledConstellation B) (sigmaSq : ℝ) (xHat : ℂ) :
    exactBitLlr bc sigmaSq xHat = fun b ↦ Real.log ((∑ l ∈ zeroBitIndices bc b,
        Real.exp (-(1 / sigmaSq) * coordDistSq xHat (bc.toConstellation.symbols l))) /
      (∑ l ∈ oneBitIndices bc b,
        Real.exp (-(1 / sigmaSq) * coordDistSq xHat (bc.toConstellation.symbols l)))) := rfl
/-- Evaluation of `exactBitLlr` at bit position `b`. -/
@[simp, grind =] theorem exactBitLlr_apply {B : ℕ} (bc : BitLabeledConstellation B) (sigmaSq : ℝ)
    (xHat : ℂ) (b : Fin B) : exactBitLlr bc sigmaSq xHat b = Real.log ((∑ l ∈ zeroBitIndices bc b,
        Real.exp (-(1 / sigmaSq) * coordDistSq xHat (bc.toConstellation.symbols l))) /
      (∑ l ∈ oneBitIndices bc b,
        Real.exp (-(1 / sigmaSq) * coordDistSq xHat (bc.toConstellation.symbols l)))) := rfl

/-- Exact Bayesian log-posterior-odds derivation of `exactBitLlr` under the uniform constellation
prior `(1 / 2 ^ B) \sum_l \delta_{a_l}` reweighted by `complexGaussianPdf xHat · sigmaSq`. -/
theorem exactBitLlr_eq_bayesLogOdds {B : ℕ} (bc : BitLabeledConstellation B) {sigmaSq : ℝ}
    (hsig : 0 < sigmaSq) (xHat : ℂ) (b : Fin B) :
    let prior : Measure ℂ :=
      (1 / (2 ^ B : ℝ≥0∞)) • ∑ l : Fin (2 ^ B), Measure.dirac (bc.toConstellation.symbols l)
    let μ : Measure ℂ :=
      prior.withDensity (fun a ↦ ENNReal.ofReal (complexGaussianPdf xHat a sigmaSq))
    let omega0 : Set ℂ := bc.toConstellation.symbols '' (zeroBitIndices bc b : Set (Fin (2 ^ B)))
    let omega1 : Set ℂ := bc.toConstellation.symbols '' (oneBitIndices bc b : Set (Fin (2 ^ B)))
    Real.log ((μ omega0).toReal / (μ omega1).toReal) = exactBitLlr bc sigmaSq xHat b := by
  intro prior μ omega0 omega1
  have heval : ∀ idx : Finset (Fin (2 ^ B)),
      (μ (bc.toConstellation.symbols '' (idx : Set (Fin (2 ^ B))))).toReal = (1 / (2 ^ B : ℝ)) *
        ∑ l ∈ idx, complexGaussianPdf xHat (bc.toConstellation.symbols l) sigmaSq := fun idx ↦ by
    have hmeas := (idx.finite_toSet.image bc.toConstellation.symbols).measurableSet
    dsimp only [μ, prior]
    rw [withDensity_smul_measure, smul_apply, smul_eq_mul, withDensity_sum_dirac_apply _ _ _ hmeas]
    have hmem : ∀ l ∈ (Finset.univ : Finset (Fin (2 ^ B))),
        (bc.toConstellation.symbols '' (idx : Set (Fin (2 ^ B)))).indicator
          (fun a ↦ ENNReal.ofReal (complexGaussianPdf xHat a sigmaSq))
          (bc.toConstellation.symbols l) =
        if l ∈ idx then ENNReal.ofReal (complexGaussianPdf xHat (bc.toConstellation.symbols l)
          sigmaSq) else 0 := fun l _ ↦ by
      have hm : bc.toConstellation.symbols l ∈
          bc.toConstellation.symbols '' (idx : Set (Fin (2 ^ B))) ↔ l ∈ idx :=
        ⟨by rintro ⟨l', hl', heq⟩; exact bc.symbols_injective heq ▸ hl', fun hl ↦ ⟨l, hl, rfl⟩⟩
      classical
      rw [Set.indicator_apply]
      by_cases hl : l ∈ idx
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hm.mpr hl) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hl h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hm.mp h) hl,
          ite_eq_right_iff.mpr fun h ↦ absurd h hl]
    rw [Finset.sum_congr rfl hmem, Finset.sum_ite_mem, Finset.univ_inter,
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (complexGaussianPdf_pos xHat _ hsig).le,
      ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ (complexGaussianPdf_pos xHat _ hsig).le)]
  have hpdf : ∀ l : Fin (2 ^ B), complexGaussianPdf xHat (bc.toConstellation.symbols l) sigmaSq =
      (1 / (Real.pi * sigmaSq)) *
        Real.exp (-(1 / sigmaSq) * coordDistSq xHat (bc.toConstellation.symbols l)) := fun l ↦ by
    rw [complexGaussianPdf_def, ← coordDistSq_eq_normSq_sub]; congr 2; ring
  dsimp only [omega0, omega1]; rw [heval (zeroBitIndices bc b), heval (oneBitIndices bc b)]
  simp_rw [hpdf, ← Finset.mul_sum, ← mul_assoc]
  have hc : 0 < (1 / (2 ^ B : ℝ)) * (1 / (Real.pi * sigmaSq)) :=
    mul_pos (one_div_pos.mpr (pow_pos (by norm_num) B)) (one_div_pos.mpr (mul_pos Real.pi_pos hsig))
  rw [mul_div_mul_left _ _ hc.ne', exactBitLlr_apply]
/-- Minimum coordinate squared distance from `xHat` to symbols with bit `bitVal` at `b`. -/
noncomputable def minBitDistSq {B : ℕ} (bc : BitLabeledConstellation B) (bitVal : Bool) (xHat : ℂ)
    (b : Fin B) : ℝ := match bitVal with
  | false => (zeroBitIndices bc b).inf' (zeroBitIndices_nonempty bc b)
      (coordDistSq xHat <| bc.toConstellation.symbols ·)
  | true => (oneBitIndices bc b).inf' (oneBitIndices_nonempty bc b)
      (coordDistSq xHat <| bc.toConstellation.symbols ·)
/-- Definitional equality for `minBitDistSq`. -/
theorem minBitDistSq_def {B : ℕ} (bc : BitLabeledConstellation B) (bitVal : Bool) (xHat : ℂ) :
    minBitDistSq bc bitVal xHat = fun b ↦ match bitVal with
      | false => (zeroBitIndices bc b).inf' (zeroBitIndices_nonempty bc b)
          (coordDistSq xHat <| bc.toConstellation.symbols ·)
      | true => (oneBitIndices bc b).inf' (oneBitIndices_nonempty bc b)
          (coordDistSq xHat <| bc.toConstellation.symbols ·) := rfl
/-- Evaluation of `minBitDistSq` for bit `0` (`false`). -/
@[simp, grind =] theorem minBitDistSq_false {B : ℕ} (bc : BitLabeledConstellation B) (xHat : ℂ)
    (b : Fin B) : minBitDistSq bc false xHat b = (zeroBitIndices bc b).inf'
      (zeroBitIndices_nonempty bc b) (coordDistSq xHat <| bc.toConstellation.symbols ·) := rfl
/-- Evaluation of `minBitDistSq` for bit `1` (`true`). -/
@[simp, grind =] theorem minBitDistSq_true {B : ℕ} (bc : BitLabeledConstellation B) (xHat : ℂ)
    (b : Fin B) : minBitDistSq bc true xHat b = (oneBitIndices bc b).inf'
      (oneBitIndices_nonempty bc b) (coordDistSq xHat <| bc.toConstellation.symbols ·) := rfl
/-- Max-log approximate log-likelihood ratio (ALLR) for bit `b` of symbol estimate `xHat`. -/
noncomputable def approxBitLlr {B : ℕ} (bc : BitLabeledConstellation B) (sigmaSq : ℝ) (xHat : ℂ)
    (b : Fin B) : ℝ := -(1 / sigmaSq) * (minBitDistSq bc false xHat b - minBitDistSq bc true xHat b)
/-- Definitional equality for `approxBitLlr`. -/
theorem approxBitLlr_def {B : ℕ} (bc : BitLabeledConstellation B) (sigmaSq : ℝ) (xHat : ℂ) :
    approxBitLlr bc sigmaSq xHat = fun b ↦
      -(1 / sigmaSq) * (minBitDistSq bc false xHat b - minBitDistSq bc true xHat b) := rfl
/-- Evaluation of `approxBitLlr` at bit position `b`. -/
@[simp, grind =] theorem approxBitLlr_apply {B : ℕ} (bc : BitLabeledConstellation B) (sigmaSq : ℝ)
    (xHat : ℂ) (b : Fin B) : approxBitLlr bc sigmaSq xHat b =
      -(1 / sigmaSq) * (minBitDistSq bc false xHat b - minBitDistSq bc true xHat b) := rfl
/-- Uniform max-log error bound `|exactBitLlr - approxBitLlr| ≤ \ln(2 ^ (B - 1))`. -/
theorem abs_exactBitLlr_sub_approxBitLlr_le {B : ℕ} (bc : BitLabeledConstellation B) {sigmaSq : ℝ}
    (hsig : 0 < sigmaSq) (xHat : ℂ) (b : Fin B) :
    |exactBitLlr bc sigmaSq xHat b - approxBitLlr bc sigmaSq xHat b| ≤
      Real.log ((2 ^ (B - 1) : ℕ) : ℝ) := by
  let d : Fin (2 ^ B) → ℝ := (coordDistSq xHat <| bc.toConstellation.symbols ·)
  have hb0 := log_sum_exp_neg_div_bounds (zeroBitIndices_nonempty bc b) hsig d
  have hb1 := log_sum_exp_neg_div_bounds (oneBitIndices_nonempty bc b) hsig d
  rw [card_zeroBitIndices] at hb0; rw [card_oneBitIndices] at hb1
  have hpos0 : 0 < ∑ l ∈ zeroBitIndices bc b, Real.exp (-(1 / sigmaSq) * d l) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (zeroBitIndices_nonempty bc b)
  have hpos1 : 0 < ∑ l ∈ oneBitIndices bc b, Real.exp (-(1 / sigmaSq) * d l) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (oneBitIndices_nonempty bc b)
  rw [exactBitLlr_apply, approxBitLlr_apply, minBitDistSq_false, minBitDistSq_true,
    Real.log_div hpos0.ne' hpos1.ne', mul_sub, abs_le]
  change -Real.log ((2 ^ (B - 1) : ℕ) : ℝ) ≤
      (Real.log (∑ l ∈ zeroBitIndices bc b, Real.exp (-(1 / sigmaSq) * d l)) -
        Real.log (∑ l ∈ oneBitIndices bc b, Real.exp (-(1 / sigmaSq) * d l))) -
      (-(1 / sigmaSq) * (zeroBitIndices bc b).inf' (zeroBitIndices_nonempty bc b) d -
        -(1 / sigmaSq) * (oneBitIndices bc b).inf' (oneBitIndices_nonempty bc b) d) ∧ _
  constructor <;> linarith [hb0.1, hb0.2, hb1.1, hb1.2]
/-- For binary constellations (`B = 1`), `approxBitLlr` equals `exactBitLlr` identically. -/
theorem exactBitLlr_eq_approxBitLlr_of_bpsk (bc : BitLabeledConstellation 1) {sigmaSq : ℝ}
    (hsig : 0 < sigmaSq) (xHat : ℂ) (b : Fin 1) :
    exactBitLlr bc sigmaSq xHat b = approxBitLlr bc sigmaSq xHat b := by
  have hle := abs_exactBitLlr_sub_approxBitLlr_le bc hsig xHat b
  rw [show Real.log ((2 ^ (1 - 1) : ℕ) : ℝ) = 0 by norm_num] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
/-- High-SNR (`\sigma^2 \to 0^+`) asymptotic exactness of `approxBitLlr`. -/
theorem tendsto_mul_exactBitLlr_nhdsGT_zero {B : ℕ} (bc : BitLabeledConstellation B) (xHat : ℂ)
    (b : Fin B) : Tendsto (fun s ↦ s * exactBitLlr bc s xHat b) (𝓝[>] 0)
      (𝓝 (-(minBitDistSq bc false xHat b - minBitDistSq bc true xHat b))) := by
  let C : ℝ := Real.log ((2 ^ (B - 1) : ℕ) : ℝ)
  have hzero : Tendsto (fun s : ℝ ↦ s * C) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ ↦ s * C) (𝓝 0) (𝓝 (0 * C)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at h; exact h.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_pos : 0 < s := hs
  have happ : s * approxBitLlr bc s xHat b =
      -(minBitDistSq bc false xHat b - minBitDistSq bc true xHat b) := by
    rw [approxBitLlr_apply]
    set diff := minBitDistSq bc false xHat b - minBitDistSq bc true xHat b; field_simp [hs_pos.ne']
  rw [Real.norm_eq_abs, ← happ, ← mul_sub, abs_mul, abs_of_pos hs_pos]
  exact mul_le_mul_of_nonneg_left (abs_exactBitLlr_sub_approxBitLlr_le bc hs_pos xHat b) hs_pos.le

/-- Slot-and-bit-averaged absolute ALLR reliability metric across `T` slots and `B` bits. -/
noncomputable def avgApproxLlr {B T : ℕ} (bc : BitLabeledConstellation B) (sigmaSq : ℝ)
    (xHat : Fin T → ℂ) : ℝ :=
  (1 / ((T : ℝ) * (B : ℝ))) * ∑ t : Fin T, ∑ b : Fin B, |approxBitLlr bc sigmaSq (xHat t) b|
/-- Definitional equality for `avgApproxLlr`. -/
theorem avgApproxLlr_def {B T : ℕ} (bc : BitLabeledConstellation B) (sigmaSq : ℝ) :
    avgApproxLlr bc sigmaSq = fun (xHat : Fin T → ℂ) ↦ (1 / ((T : ℝ) * (B : ℝ))) *
      ∑ t : Fin T, ∑ b : Fin B, |approxBitLlr bc sigmaSq (xHat t) b| := rfl
/-- Evaluation of `avgApproxLlr` on symbol trajectory `xHat`. -/
@[simp, grind =] theorem avgApproxLlr_apply {B T : ℕ} (bc : BitLabeledConstellation B) (sigmaSq : ℝ)
    (xHat : Fin T → ℂ) : avgApproxLlr bc sigmaSq xHat = (1 / ((T : ℝ) * (B : ℝ))) *
      ∑ t : Fin T, ∑ b : Fin B, |approxBitLlr bc sigmaSq (xHat t) b| := rfl
/-- Nonnegativity of `avgApproxLlr`. -/
theorem avgApproxLlr_nonneg {B T : ℕ} (bc : BitLabeledConstellation B) (sigmaSq : ℝ)
    (xHat : Fin T → ℂ) : 0 ≤ avgApproxLlr bc sigmaSq xHat := by
  rw [avgApproxLlr_apply]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-! ### Iterative SIC-Based OAMP-MMV Detection Algorithms -/

/-- Lexicographic descending reliability order on `Fin K`, breaking ties by index `k₁ ≤ k₂`. -/
def llrDescOrder {K : ℕ} (llrBar : Fin K → ℝ) (k₁ k₂ : Fin K) : Prop :=
  llrBar k₂ < llrBar k₁ ∨ (llrBar k₁ = llrBar k₂ ∧ k₁ ≤ k₂)
/-- Definitional equality for `llrDescOrder`. -/
theorem llrDescOrder_def {K : ℕ} (llrBar : Fin K → ℝ) (k₁ k₂ : Fin K) :
    llrDescOrder llrBar k₁ k₂ = (llrBar k₂ < llrBar k₁ ∨ (llrBar k₁ = llrBar k₂ ∧ k₁ ≤ k₂)) := rfl
/-- Characterization of `llrDescOrder`. -/
@[simp, grind =] theorem llrDescOrder_iff {K : ℕ} (llrBar : Fin K → ℝ) (k₁ k₂ : Fin K) :
    llrDescOrder llrBar k₁ k₂ ↔ llrBar k₂ < llrBar k₁ ∨ (llrBar k₁ = llrBar k₂ ∧ k₁ ≤ k₂) :=
  Iff.rfl

/-- Transitivity of `llrDescOrder llrBar`. -/
instance instIsTransLlrDescOrder {K : ℕ} (llrBar : Fin K → ℝ) :
    IsTrans (Fin K) (llrDescOrder llrBar) where
  trans _ _ _ hab hbc := by
    rcases hab with h₁ | ⟨heq₁, hle₁⟩ <;> rcases hbc with h₂ | ⟨heq₂, hle₂⟩
    · exact Or.inl (lt_trans h₂ h₁)
    · exact Or.inl (heq₂ ▸ h₁)
    · exact Or.inl (heq₁.symm ▸ h₂)
    · exact Or.inr ⟨heq₁.trans heq₂, le_trans hle₁ hle₂⟩
/-- Antisymmetry of `llrDescOrder llrBar`. -/
instance instAntisymmLlrDescOrder {K : ℕ} (llrBar : Fin K → ℝ) :
    Std.Antisymm (llrDescOrder llrBar) where
  antisymm _ _ hab hba := by
    rcases hab with h₁ | ⟨_, hle₁⟩ <;> rcases hba with h₂ | ⟨_, hle₂⟩
    · exact absurd (lt_trans h₁ h₂) (lt_irrefl _)
    · linarith
    · linarith
    · exact le_antisymm hle₁ hle₂
/-- Totality of `llrDescOrder llrBar`. -/
instance instTotalLlrDescOrder {K : ℕ} (llrBar : Fin K → ℝ) :
    Std.Total (llrDescOrder llrBar) where
  total a b := by
    rcases lt_trichotomy (llrBar a) (llrBar b) with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · exact (le_total a b).imp (fun hab ↦ Or.inr ⟨heq, hab⟩) (fun hba ↦ Or.inr ⟨heq.symm, hba⟩)
    · exact Or.inl (Or.inl hgt)

/-- Selection of up to `nSic` highest-reliability active devices from `kappaHat`. -/
noncomputable def selectTopActiveDevices {K : ℕ} (kappaHat : Finset (Fin K)) (llrBar : Fin K → ℝ)
    (nSic : ℕ) : Finset (Fin K) := by
  classical
  exact if kappaHat.card ≤ nSic then kappaHat
    else ((kappaHat.sort (llrDescOrder llrBar)).take nSic).toFinset
/-- `selectTopActiveDevices` is a subset of `kappaHat`. -/
theorem selectTopActiveDevices_subset {K : ℕ} (kappaHat : Finset (Fin K)) (llrBar : Fin K → ℝ)
    (nSic : ℕ) : selectTopActiveDevices kappaHat llrBar nSic ⊆ kappaHat := by
  classical
  dsimp [selectTopActiveDevices]; split_ifs with hle
  · exact Finset.Subset.refl _
  · intro k hk; exact (Finset.mem_sort (llrDescOrder llrBar)).mp
      (List.mem_of_mem_take (List.mem_toFinset.mp hk))
/-- When `kappaHat.card ≤ nSic`, `selectTopActiveDevices` returns `kappaHat`. -/
theorem selectTopActiveDevices_eq_of_card_le {K : ℕ} (kappaHat : Finset (Fin K))
    (llrBar : Fin K → ℝ) {nSic : ℕ} (hle : kappaHat.card ≤ nSic) :
    selectTopActiveDevices kappaHat llrBar nSic = kappaHat := by
  classical dsimp [selectTopActiveDevices]; exact ite_eq_left_iff.mpr fun h ↦ absurd hle h
/-- Exact cardinality `min kappaHat.card nSic` of `selectTopActiveDevices`. -/
theorem card_selectTopActiveDevices {K : ℕ} (kappaHat : Finset (Fin K)) (llrBar : Fin K → ℝ)
    (nSic : ℕ) : (selectTopActiveDevices kappaHat llrBar nSic).card = min kappaHat.card nSic := by
  classical
  dsimp [selectTopActiveDevices]; split_ifs with hle
  · exact (Nat.min_eq_left hle).symm
  · rw [List.toFinset_card_of_nodup ((kappaHat.sort_nodup (llrDescOrder llrBar)).take),
      List.length_take, Finset.length_sort]; omega
/-- Order optimality: every selected device dominates every unselected device in `kappaHat`. -/
theorem llr_ge_of_mem_selectTopActiveDevices {K : ℕ} (kappaHat : Finset (Fin K))
    (llrBar : Fin K → ℝ) (nSic : ℕ) {k k' : Fin K}
    (hk : k ∈ selectTopActiveDevices kappaHat llrBar nSic)
    (hk' : k' ∈ kappaHat \ selectTopActiveDevices kappaHat llrBar nSic) :
    llrBar k' ≤ llrBar k := by
  classical
  dsimp [selectTopActiveDevices] at hk hk'; split_ifs at hk hk' with hle
  · simp at hk'
  · rw [Finset.mem_sdiff, List.mem_toFinset] at hk'; rw [List.mem_toFinset] at hk
    let L := kappaHat.sort (llrDescOrder llrBar)
    have hk'_L : k' ∈ L := (Finset.mem_sort (llrDescOrder llrBar)).mpr hk'.1
    have hpair : L.Pairwise (llrDescOrder llrBar) := kappaHat.pairwise_sort (llrDescOrder llrBar)
    rw [← List.take_append_drop nSic L, List.mem_append] at hk'_L
    rw [← List.take_append_drop nSic L, List.pairwise_append] at hpair
    rcases hpair.2.2 k hk k' (hk'_L.resolve_left hk'.2) with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.symm.le

/-- Minimum-Euclidean-distance constellation index demodulator on `BitLabeledConstellation B`. -/
noncomputable def nearestSymbolIndex {B : ℕ} (bc : BitLabeledConstellation B) (z : ℂ) :
    Fin (2 ^ B) :=
  Classical.choose <| Finset.exists_min_image Finset.univ
    (fun l ↦ ‖z - bc.toConstellation.symbols l‖ ^ 2) ⟨⟨0, Nat.two_pow_pos B⟩, Finset.mem_univ _⟩
/-- `nearestSymbolIndex bc z` minimizes `‖z - a_l‖ ^ 2` over `Fin (2 ^ B)`. -/
theorem normSq_sub_nearestSymbolIndex_le {B : ℕ} (bc : BitLabeledConstellation B) (z : ℂ)
    (l : Fin (2 ^ B)) :
    ‖z - bc.toConstellation.symbols (nearestSymbolIndex bc z)‖ ^ 2 ≤
      ‖z - bc.toConstellation.symbols l‖ ^ 2 :=
  (Classical.choose_spec <| Finset.exists_min_image Finset.univ
    (fun l' ↦ ‖z - bc.toConstellation.symbols l'‖ ^ 2)
    ⟨⟨0, Nat.two_pow_pos B⟩, Finset.mem_univ _⟩).2 l (Finset.mem_univ l)
/-- Exact noiseless demodulation of constellation symbols by `nearestSymbolIndex`. -/
@[simp, grind =] theorem nearestSymbolIndex_symbols {B : ℕ} (bc : BitLabeledConstellation B)
    (l : Fin (2 ^ B)) : nearestSymbolIndex bc (bc.toConstellation.symbols l) = l := by
  have hle := normSq_sub_nearestSymbolIndex_le bc (bc.toConstellation.symbols l) l
  rw [sub_self, norm_zero, zero_pow two_ne_zero] at hle
  have hzero := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  exact bc.symbols_injective (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

/-- Block demodulation/decoding (`\Xi`) and coding/modulation (`\Xi^{-1}`) codec. -/
@[ext] structure BlockChannelCodec (B T M_msg : ℕ) where
  /-- Underlying `2 ^ B`-ary bit-labeled constellation. -/
  constellation : BitLabeledConstellation B
  /-- Demodulation and channel decoding map `\Xi` from `T` complex symbols to `M_msg` bits. -/
  demodDecode : (Fin T → ℂ) → (Fin M_msg → Bool)
  /-- Channel coding and modulation map `\Xi^{-1}` from `M_msg` bits to `T` complex symbols. -/
  encodeModulate : (Fin M_msg → Bool) → (Fin T → ℂ)

/-- Uncoded minimum-distance hard-decision block codec across `T` slots (`T * B` bits). -/
noncomputable def hardDecisionCodec {B T : ℕ} (bc : BitLabeledConstellation B) :
    BlockChannelCodec B T (T * B) where
  constellation := bc
  demodDecode := fun x idx ↦
    let tb := finProdFinEquiv.symm idx; bc.bitEquiv (nearestSymbolIndex bc (x tb.1)) tb.2
  encodeModulate := fun msg t ↦
    bc.toConstellation.symbols (bc.bitEquiv.symm (fun b ↦ msg (finProdFinEquiv (t, b))))
/-- Exact noiseless round-trip property `\Xi(\Xi^{-1}(msg)) = msg` for `hardDecisionCodec bc`. -/
@[simp] theorem hardDecisionCodec_decode_encode {B T : ℕ} (bc : BitLabeledConstellation B)
    (msg : Fin (T * B) → Bool) :
    (hardDecisionCodec bc).demodDecode ((hardDecisionCodec bc).encodeModulate msg) = msg := by
  ext idx; dsimp only [hardDecisionCodec]
  rw [nearestSymbolIndex_symbols, Equiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Per-iteration variables of the iterative SIC-based OAMP-MMV detector. -/
@[ext] structure SicIterate (M K T M_msg : ℕ) where
  /-- Loop continuation flag `f^{\mathrm{sic}}`. -/
  activeFlag : Bool
  /-- Completed SIC iteration counter `i^{\mathrm{sic}}`. -/
  iterIdx : ℕ
  /-- Current residual received signal across `T` slots and `M` subcarriers. -/
  yRes : Fin T → Fin M → ℂ
  /-- Accumulated decoded bit vectors `\hat{X}^{\mathrm{sic}}` per device. -/
  decodedBits : Fin K → Fin M_msg → Bool
  /-- Reconstructed modulated symbol trajectories `\widetilde{X}` per device. -/
  reconstructed : Fin K → Fin T → ℂ
  /-- Cumulative set `\kappa` of detected and cancelled active devices. -/
  kappa : Finset (Fin K)

/-- Initial iterate (`iterIdx = 0`, `activeFlag = true`, `kappa = ∅`) on observation `y`. -/
def sicInit {M K T M_msg : ℕ} (y : Fin T → Fin M → ℂ) : SicIterate M K T M_msg :=
  ⟨true, 0, y, fun _ _ ↦ false, fun _ _ ↦ 0, ∅⟩
/-- Single guarded iteration of the SIC-based detector. -/
noncomputable def sicStep {B M K T M_msg : ℕ} (STilde : Matrix (Fin M) (Fin K) ℂ)
    (codec : BlockChannelCodec B T M_msg)
    (detector : (Fin T → Fin M → ℂ) → (Fin T → Fin K → ℂ) × Finset (Fin K) × ℝ)
    (nSic iMax : ℕ) (prev : SicIterate M K T M_msg) : SicIterate M K T M_msg :=
  if prev.activeFlag then
    let det := detector prev.yRes
    let llrBar : Fin K → ℝ := fun k ↦
      avgApproxLlr codec.constellation det.2.2 (fun t ↦ det.1 t k)
    let kappaA := selectTopActiveDevices det.2.1 llrBar nSic
    let decodedNext : Fin K → Fin M_msg → Bool := fun k ↦
      if k ∈ kappaA then codec.demodDecode (fun t ↦ det.1 t k) else prev.decodedBits k
    let reconNext : Fin K → Fin T → ℂ := fun k ↦
      if k ∈ kappaA then codec.encodeModulate (decodedNext k) else prev.reconstructed k
    let yResNext : Fin T → Fin M → ℂ := fun t ↦
      sicResidualVec (fun k m ↦ STilde m k) (prev.yRes t) kappaA (fun k ↦ reconNext k t)
    let activeNext : Bool :=
      if det.2.1.card ≤ nSic then false else if iMax < prev.iterIdx then false else true
    let iterNext : ℕ := if iMax < prev.iterIdx then prev.iterIdx else prev.iterIdx + 1
    ⟨activeNext, iterNext, yResNext, decodedNext, reconNext, prev.kappa ∪ kappaA⟩
  else prev
/-- `n`-step execution of the iterative SIC detector starting from `sicInit y`. -/
noncomputable def sicRun {B M K T M_msg : ℕ} (STilde : Matrix (Fin M) (Fin K) ℂ)
    (codec : BlockChannelCodec B T M_msg)
    (detector : (Fin T → Fin M → ℂ) → (Fin T → Fin K → ℂ) × Finset (Fin K) × ℝ)
    (nSic iMax : ℕ) (y : Fin T → Fin M → ℂ) : ℕ → SicIterate M K T M_msg
  | 0 => sicInit y
  | n + 1 => sicStep STilde codec detector nSic iMax (sicRun STilde codec detector nSic iMax y n)
/-- Iterative SIC-based OAMP-MMV-SSL algorithm wired to `oampSslRun` and `oampDetectedSet`. -/
noncomputable def sicOampSslRun {B M K T M_msg : ℕ} (STilde : Matrix (Fin M) (Fin K) ℂ)
    (codec : BlockChannelCodec B T M_msg) (snr0 : ℝ) (iIter nSic iMax : ℕ)
    (y : Fin T → Fin M → ℂ) : ℕ → SicIterate M K T M_msg :=
  sicRun STilde codec (fun yRes ↦
    let out := oampSslRun codec.constellation.toConstellation STilde yRes snr0 iIter
    (out.mu, oampDetectedSet (emSslSparsityUpdate out.pi), out.sigmaSq)) nSic iMax y
/-- Iterative SIC-based OAMP-MMV-ASL algorithm wired to `oampAslRun` and `oampDetectedSet`. -/
noncomputable def sicOampAslRun {B M K T M_msg : ℕ} (STilde : Matrix (Fin M) (Fin K) ℂ)
    (codec : BlockChannelCodec B T M_msg) (snr0 : ℝ) (iIter nSic iMax : ℕ)
    (y : Fin T → Fin M → ℂ) : ℕ → SicIterate M K T M_msg :=
  sicRun STilde codec (fun yRes ↦
    let out := oampAslRun codec.constellation.toConstellation STilde yRes snr0 iIter
    (out.mu, oampDetectedSet out.lam, out.sigmaSq)) nSic iMax y

/-- When `prev.activeFlag = false`, `sicStep` is a fixed point returning `prev`. -/
@[simp] theorem sicStep_of_activeFlag_false {B M K T M_msg : ℕ} (STilde : Matrix (Fin M) (Fin K) ℂ)
    (codec : BlockChannelCodec B T M_msg)
    (detector : (Fin T → Fin M → ℂ) → (Fin T → Fin K → ℂ) × Finset (Fin K) × ℝ) (nSic iMax : ℕ)
    (prev : SicIterate M K T M_msg) (h : prev.activeFlag = false) :
    sicStep STilde codec detector nSic iMax prev = prev := by simp [sicStep, h]
/-- Support monotonicity: `prev.kappa ⊆ (sicStep ... prev).kappa`. -/
theorem sicStep_kappa_mono {B M K T M_msg : ℕ} (STilde : Matrix (Fin M) (Fin K) ℂ)
    (codec : BlockChannelCodec B T M_msg)
    (detector : (Fin T → Fin M → ℂ) → (Fin T → Fin K → ℂ) × Finset (Fin K) × ℝ) (nSic iMax : ℕ)
    (prev : SicIterate M K T M_msg) :
    prev.kappa ⊆ (sicStep STilde codec detector nSic iMax prev).kappa := by
  cases h : prev.activeFlag <;> simp only [sicStep, h, Bool.false_eq_true, ↓reduceIte,
    Finset.Subset.refl, Finset.subset_union_left]

private lemma sicRun_activeFlag_false_or_iterIdx_eq {B M K T M_msg : ℕ}
    (STilde : Matrix (Fin M) (Fin K) ℂ) (codec : BlockChannelCodec B T M_msg)
    (detector : (Fin T → Fin M → ℂ) → (Fin T → Fin K → ℂ) × Finset (Fin K) × ℝ)
    (nSic iMax : ℕ) (y : Fin T → Fin M → ℂ) (n : ℕ) :
    (sicRun STilde codec detector nSic iMax y n).activeFlag = false ∨
      (sicRun STilde codec detector nSic iMax y n).iterIdx = n := by
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih =>
    rcases ih with hfalse | hidx
    · exact Or.inl (by rw [sicRun, sicStep_of_activeFlag_false _ _ _ _ _ _ hfalse, hfalse])
    · rw [sicRun]; set prev := sicRun STilde codec detector nSic iMax y n
      cases hact : prev.activeFlag
      · exact Or.inl (by simp only [sicStep, hact, Bool.false_eq_true, ↓reduceIte])
      · simp only [sicStep, hact, hidx, ↓reduceIte]
        by_cases hgt : iMax < n
        · exact Or.inl (by simp only [hgt, ↓reduceIte, ite_self])
        · exact Or.inr (by simp only [hgt, ↓reduceIte])

/-- Bounded termination of `sicRun`: after at most `iMax + 2` steps `activeFlag = false` and all
subsequent iterates remain stationary. -/
theorem sicRun_terminates {B M K T M_msg : ℕ} (STilde : Matrix (Fin M) (Fin K) ℂ)
    (codec : BlockChannelCodec B T M_msg)
    (detector : (Fin T → Fin M → ℂ) → (Fin T → Fin K → ℂ) × Finset (Fin K) × ℝ)
    (nSic iMax : ℕ) (y : Fin T → Fin M → ℂ) :
    (sicRun STilde codec detector nSic iMax y (iMax + 2)).activeFlag = false ∧
      ∀ m ≥ iMax + 2, sicRun STilde codec detector nSic iMax y m =
        sicRun STilde codec detector nSic iMax y (iMax + 2) := by
  have hterm : (sicRun STilde codec detector nSic iMax y (iMax + 2)).activeFlag = false := by
    change (sicStep STilde codec detector nSic iMax
      (sicRun STilde codec detector nSic iMax y (iMax + 1))).activeFlag = false
    rcases sicRun_activeFlag_false_or_iterIdx_eq STilde codec detector nSic iMax y (iMax + 1) with
      hfalse | hidx
    · rw [sicStep_of_activeFlag_false _ _ _ _ _ _ hfalse, hfalse]
    · set prev := sicRun STilde codec detector nSic iMax y (iMax + 1)
      cases hact : prev.activeFlag
      · simp only [sicStep, hact, Bool.false_eq_true, ↓reduceIte]
      · have hgt : iMax < prev.iterIdx := by omega
        simp only [sicStep, hact, hgt, ↓reduceIte, ite_self]
  refine ⟨hterm, fun m hm ↦ ?_⟩; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
  induction d with
  | zero => rfl
  | succ d ih =>
    change sicStep STilde codec detector nSic iMax
      (sicRun STilde codec detector nSic iMax y (iMax + 2 + d)) = _
    rw [ih, sicStep_of_activeFlag_false _ _ _ _ _ _ hterm]

/-- Cumulative subtraction invariant for `sicRun` when selected batches are disjoint from prior
cancelled devices. -/
theorem sicRun_yRes_eq_of_disjoint {B M K T M_msg : ℕ} (STilde : Matrix (Fin M) (Fin K) ℂ)
    (codec : BlockChannelCodec B T M_msg)
    (detector : (Fin T → Fin M → ℂ) → (Fin T → Fin K → ℂ) × Finset (Fin K) × ℝ)
    (nSic iMax : ℕ) (y : Fin T → Fin M → ℂ) (n : ℕ)
    (hdisj : ∀ j < n, let it := sicRun STilde codec detector nSic iMax y j
      it.activeFlag = true → let det := detector it.yRes
        Disjoint it.kappa (selectTopActiveDevices det.2.1
          (fun k ↦ avgApproxLlr codec.constellation det.2.2 (fun t ↦ det.1 t k)) nSic))
    (t : Fin T) :
    (sicRun STilde codec detector nSic iMax y n).yRes t =
      sicResidualVec (fun k m ↦ STilde m k) (y t) (sicRun STilde codec detector nSic iMax y n).kappa
        (fun k ↦ (sicRun STilde codec detector nSic iMax y n).reconstructed k t) := by
  induction n with
  | zero => ext m; simp [sicRun, sicInit]
  | succ n ih =>
    have ih_n := ih fun j hj ↦ hdisj j (Nat.lt_succ_of_lt hj)
    set prev := sicRun STilde codec detector nSic iMax y n
    rw [show sicRun STilde codec detector nSic iMax y (n + 1) =
        sicStep STilde codec detector nSic iMax prev from rfl]
    cases hact : prev.activeFlag
    · rw [sicStep_of_activeFlag_false _ _ _ _ _ _ hact]; exact ih_n
    · have hd := hdisj n (Nat.lt_succ_self n) hact
      simp only [sicStep, hact, ↓reduceIte]; rw [ih_n]
      refine sicResidualVec_trans_of_disjoint (fun k m ↦ STilde m k) (y t) hd _ _ _
        (fun k hk ↦ (congrFun (ite_eq_right_iff.mpr
          fun h ↦ absurd h (Finset.disjoint_left.mp hd hk)) t).symm) (fun _ _ ↦ rfl)

/-- Concrete joint non-vacuity check on Gray-coded QPSK (`qpskBitLabeled`) and a `2 × 4` partial
DFT spreading matrix (`partialDftMatrix`). -/
theorem sicOamp_qpsk_partialDft_joint :
    let STilde := partialDftMatrix (Fin.castLEEmb (by decide : 2 ≤ 4))
    let codec := hardDecisionCodec (T := 2) qpskBitLabeled
    let xTrue : Fin 4 → ℂ := ![1, 0, -Complex.I, 0]
    let kappa0 : Finset (Fin 4) := {0}
    let yObs : Fin 2 → Fin 2 → ℂ := fun _ ↦ STilde *ᵥ xTrue
    IsPartialUnitary STilde ∧ qpskBitLabeled.toConstellation.HasUnitAvgPower ∧
      (∀ msg : Fin (2 * 2) → Bool, codec.demodDecode (codec.encodeModulate msg) = msg) ∧
      l0Norm (fun k ↦ if k ∈ kappa0 then 0 else xTrue k) < l0Norm xTrue ∧
      |exactBitLlr qpskBitLabeled 1 (1 + (1 / 5 : ℝ) * Complex.I) 0 -
        approxBitLlr qpskBitLabeled 1 (1 + (1 / 5 : ℝ) * Complex.I) 0| ≤ Real.log 2 ∧
      (sicOampSslRun STilde codec 10 3 1 2 yObs (2 + 2)).activeFlag = false ∧
      (sicOampAslRun STilde codec 10 3 1 2 yObs (2 + 2)).activeFlag = false := by
  intro STilde codec xTrue kappa0 yObs
  refine ⟨isPartialUnitary_partialDftMatrix _, hasUnitAvgPower_qpskConstellation,
    fun msg ↦ hardDecisionCodec_decode_encode qpskBitLabeled msg,
    l0Norm_sicMasked_lt _ _ ⟨0, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self 0,
      by rw [mem_symbolSupport]; simp [xTrue]⟩⟩, ?_,
    (sicRun_terminates STilde codec _ 1 2 yObs).1, (sicRun_terminates STilde codec _ 1 2 yObs).1⟩
  have hlog : Real.log ((2 ^ (2 - 1) : ℕ) : ℝ) = Real.log 2 := by norm_num
  rw [← hlog]
  exact abs_exactBitLlr_sub_approxBitLlr_le qpskBitLabeled one_pos (1 + (1 / 5 : ℝ) * Complex.I) 0

end Papers.arxiv_2011_07928
