module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh V. Pham, Thang V. Nguyen, Anh T.
   Pham, "A General Conditional BER Expression of Rectangular QAM in the Presence of Phase
   Noise", arXiv:2012.03422 (v1), https://arxiv.org/abs/2012.03422v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03422.PamDecisionRegions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Form Bit-Error Rate of M-PAM over AWGN Channels

This module formalizes the $M$-ary pulse-amplitude modulation ($M$-PAM, $M = 2^K$) AWGN baseband
channel model (Section II.A, Eq. (3)) and derives the exact closed-form bit-error rate (BER)
expression $P_{\mathrm{PAM}}(b_{K, k})$ for each bit position $k \in \{1, \dots, K\}$
(Section II.C, Eq. (13)), together with the total $M$-PAM BER and the $2$-PAM (BPSK)
specialization $P_{\mathrm{PAM}}(b_{1, 1}) = \frac{1}{2}\mathrm{erfc}(d / \sqrt{N_0})$.

## Main declarations

- `pamNoiseMeasure`, `pamReceived`: zero-mean AWGN measure $\mathcal{N}(0, N_0/2)$ and baseband
  received sample $r = A_M + n$ with $A_M = (2i + 1 - 2^K)d$ (Eqs. (1), (3)).
- `pamBitErrorEvent`, `pamBitBerContribution`, `pamBer`: exact decision-region bit error events
  and average bit-error probabilities $P_{\mathrm{PAM}}(b_{K, k})$ (Eqs. (5), (13)).
- `pamBitBerClosedForm`, `pamBitBerContribution_eq_closedForm`, `pamBer_eq_closedForm`: exact
  closed-form $\mathrm{erfc}$ sum representation of Eq. (13) and its proof.
- `pamBer_one_eq`: closed-form verification for $2$-PAM ($K = 1$).

## Source correspondence

- `2020.08.14.thanh-working-first-draft-pham-DONE.tex`
  (`arXiv:2012.03422v1`, Section II.A–II.C, Eqs. (1)–(3), Eq. (13)):
  - Eqs. (1), (3): `pamNoiseMeasure`, `pamReceived`.
  - Eq. (13): `pamBitBerContribution`, `pamBitBerClosedForm`,
    `pamBitBerContribution_eq_closedForm`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2012_03422

/-- Zero-mean AWGN probability measure $\mathcal{N}(0, N_0 / 2)$ for two-sided noise PSD $N_0 / 2$
(`0 ≤ N₀`). -/
noncomputable def pamNoiseMeasure (N₀ : ℝ) (hN : 0 ≤ N₀) : Measure ℝ :=
  gaussianReal 0 ⟨N₀ / 2, by positivity⟩

/-- Defining formula for `pamNoiseMeasure`. -/
theorem pamNoiseMeasure_def (N₀ : ℝ) (hN : 0 ≤ N₀) :
    pamNoiseMeasure N₀ hN = gaussianReal 0 ⟨N₀ / 2, by positivity⟩ := rfl

/-- Baseband matched-filter received sample $r = (2i + 1 - 2^K) d + n$ for transmitted $2^K$-PAM
symbol index `i : Fin (2 ^ K)`, adjacent half-distance `d`, and AWGN sample `n` (Eqs. (1), (3)). -/
def pamReceived (K : ℕ) (d : ℝ) (i : Fin (2 ^ K)) (n : ℝ) : ℝ :=
  (pamLevel K i : ℝ) * d + n

/-- Defining formula for `pamReceived`. -/
theorem pamReceived_def (K : ℕ) (d : ℝ) (i : Fin (2 ^ K)) (n : ℝ) :
    pamReceived K d i n = (pamLevel K i : ℝ) * d + n := rfl

/-- Noise event on which bit `k` (`1 ≤ k ≤ K`) of $2^K$-PAM symbol `i` is decoded erroneously
(Eqs. (5), (13)). -/
def pamBitErrorEvent (K k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (d : ℝ) (i : Fin (2 ^ K)) : Set ℝ :=
  if bitSequence K k hk1 hkK i then
    {n : ℝ | inBitZeroRegion K k d (pamReceived K d i n)}
  else
    {n : ℝ | inBitOneRegion K k d (pamReceived K d i n)}

/-- Defining formula for `pamBitErrorEvent`. -/
theorem pamBitErrorEvent_def (K k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (d : ℝ) (i : Fin (2 ^ K)) :
    pamBitErrorEvent K k hk1 hkK d i =
      if bitSequence K k hk1 hkK i then
        {n : ℝ | inBitZeroRegion K k d (pamReceived K d i n)}
      else
        {n : ℝ | inBitOneRegion K k d (pamReceived K d i n)} := rfl

/-- Bit-error rate contribution $P_{\mathrm{PAM}}(b_{K, k})$ of the $k$-th bit in $2^K$-PAM
(Eq. (13)). -/
noncomputable def pamBitBerContribution (K k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (d N₀ : ℝ) (hN : 0 ≤ N₀) : ℝ :=
  ((2 : ℝ) ^ K * (K : ℝ))⁻¹ *
    ∑ i : Fin (2 ^ K), (pamNoiseMeasure N₀ hN).real (pamBitErrorEvent K k hk1 hkK d i)

/-- Defining formula for `pamBitBerContribution`. -/
theorem pamBitBerContribution_def (K k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (d N₀ : ℝ) (hN : 0 ≤ N₀) :
    pamBitBerContribution K k hk1 hkK d N₀ hN =
      ((2 : ℝ) ^ K * (K : ℝ))⁻¹ *
        ∑ i : Fin (2 ^ K), (pamNoiseMeasure N₀ hN).real (pamBitErrorEvent K k hk1 hkK d i) := rfl

/-- Total bit-error rate $\sum_{k=1}^{K} P_{\mathrm{PAM}}(b_{K, k})$ of $2^K$-PAM. -/
noncomputable def pamBer (K : ℕ) (d N₀ : ℝ) (hN : 0 ≤ N₀) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K,
    if hk : 1 ≤ k ∧ k ≤ K then pamBitBerContribution K k hk.1 hk.2 d N₀ hN else 0

/-- Defining formula for `pamBer`. -/
theorem pamBer_def (K : ℕ) (d N₀ : ℝ) (hN : 0 ≤ N₀) :
    pamBer K d N₀ hN =
      ∑ k ∈ Finset.Icc 1 K,
        if hk : 1 ≤ k ∧ k ≤ K then pamBitBerContribution K k hk.1 hk.2 d N₀ hN else 0 := rfl

/-- Closed-form $\mathrm{erfc}$ sum for $P_{\mathrm{PAM}}(b_{K, k})$ in Eq. (13), using the
extended-real convention $\mathrm{erfc}(-\infty) = 2$ and $\mathrm{erfc}(+\infty) = 0$ via
`erfcEReal`. -/
noncomputable def pamBitBerClosedForm (K k : ℕ) (d N₀ : ℝ) : ℝ :=
  (2 * (2 : ℝ) ^ K * (K : ℝ))⁻¹ *
    (((pBarZero k).map fun p₀ ↦
        ((jRangeZero p₀ K k).map fun j₀ ↦
          ((pOne k).map fun p₁ ↦
            erfcEReal (erealShiftScale (d / Real.sqrt N₀) (deltaLowerOne K k p₁)
              (-(bitZeroPos K k p₀ j₀ : ℝ))) -
            erfcEReal (erealShiftScale (d / Real.sqrt N₀) (deltaUpperOne K k p₁)
              (-(bitZeroPos K k p₀ j₀ : ℝ)))).sum).sum).sum +
      ((pBarOne k).map fun p₁ ↦
        ((jRangeOne p₁ K k).map fun j₁ ↦
          ((pZero k).map fun p₀ ↦
            erfcEReal (erealShiftScale (d / Real.sqrt N₀) (deltaLowerZero K k p₀)
              (-(bitOnePos K k p₁ j₁ : ℝ))) -
            erfcEReal (erealShiftScale (d / Real.sqrt N₀) (deltaUpperZero K k p₀)
              (-(bitOnePos K k p₁ j₁ : ℝ)))).sum).sum).sum)

private lemma measurableSet_inScaledIco_shift (l u : EReal) {d : ℝ} (hd : 0 < d) (s : ℝ) :
    MeasurableSet {n : ℝ | inScaledIco l u d (s * d + n)} := by
  cases l with
  | bot =>
    cases u with
    | bot =>
      have hemp : {n : ℝ | inScaledIco ⊥ (⊥ : EReal) d (s * d + n)} = ∅ := by
        ext n; simp [inScaledIco_def]
      rw [hemp]; exact MeasurableSet.empty
    | top =>
      have huniv : {n : ℝ | inScaledIco ⊥ (⊤ : EReal) d (s * d + n)} = univ := by
        ext n; simp [inScaledIco_def]
      rw [huniv]; exact MeasurableSet.univ
    | coe b =>
      have hset : {n : ℝ | inScaledIco ⊥ (b : EReal) d (s * d + n)} = Iio (b * d - s * d) := by
        ext n
        simp only [mem_ofPred_eq, inScaledIco_bot_coe hd, mem_Iio]
        constructor <;> intro h <;> linarith
      rw [hset]; exact measurableSet_Iio
  | top =>
    have hemp : {n : ℝ | inScaledIco (⊤ : EReal) u d (s * d + n)} = ∅ := by
      ext n; simp [inScaledIco_def]
    rw [hemp]; exact MeasurableSet.empty
  | coe a =>
    cases u with
    | bot =>
      have hemp : {n : ℝ | inScaledIco (a : EReal) (⊥ : EReal) d (s * d + n)} = ∅ := by
        ext n; simp [inScaledIco_def]
      rw [hemp]; exact MeasurableSet.empty
    | top =>
      have hset : {n : ℝ | inScaledIco (a : EReal) ⊤ d (s * d + n)} = Ici (a * d - s * d) := by
        ext n
        simp only [mem_ofPred_eq, inScaledIco_coe_top hd, mem_Ici]
        constructor <;> intro h <;> linarith
      rw [hset]; exact measurableSet_Ici
    | coe b =>
      have hset : {n : ℝ | inScaledIco (a : EReal) (b : EReal) d (s * d + n)} =
          Ico (a * d - s * d) (b * d - s * d) := by
        ext n
        simp only [mem_ofPred_eq, inScaledIco_coe_coe hd, mem_Ico]
        constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [hset]; exact measurableSet_Ico

private lemma measurableSet_exists_inScaledIco_shift (L : List ℤ) (lo hi : ℤ → EReal)
    {d : ℝ} (hd : 0 < d) (s : ℝ) :
    MeasurableSet {n : ℝ | ∃ p ∈ L, inScaledIco (lo p) (hi p) d (s * d + n)} := by
  induction L with
  | nil =>
    have hemp : {n : ℝ | ∃ p ∈ ([] : List ℤ), inScaledIco (lo p) (hi p) d (s * d + n)} = ∅ := by
      ext n; simp
    rw [hemp]; exact MeasurableSet.empty
  | cons p ps ih =>
    have hunion :
        {n : ℝ | ∃ q ∈ p :: ps, inScaledIco (lo q) (hi q) d (s * d + n)} =
          {n : ℝ | inScaledIco (lo p) (hi p) d (s * d + n)} ∪
            {n : ℝ | ∃ q ∈ ps, inScaledIco (lo q) (hi q) d (s * d + n)} := by
      ext n
      simp only [List.mem_cons, exists_eq_or_imp, mem_ofPred_eq, mem_union]
    rw [hunion]
    exact (measurableSet_inScaledIco_shift (lo p) (hi p) hd s).union ih

private lemma measureReal_exists_inScaledIco_shift (L : List ℤ) (lo hi : ℤ → EReal)
    {d N₀ : ℝ} (hd : 0 < d) (hN : 0 < N₀) (s : ℝ)
    (hbounds : ∀ p ∈ L, lo p ≤ hi p ∧ ¬ (lo p = ⊥ ∧ hi p = ⊤))
    (hdisj : L.Pairwise fun p₁ p₂ ↦
      Disjoint
        {r : ℝ | inScaledIco (lo p₁) (hi p₁) d r}
        {r : ℝ | inScaledIco (lo p₂) (hi p₂) d r}) :
    (pamNoiseMeasure N₀ hN.le).real {n : ℝ | ∃ p ∈ L, inScaledIco (lo p) (hi p) d (s * d + n)} =
      (L.map fun p ↦
        (erfcEReal (erealShiftScale (d / Real.sqrt N₀) (lo p) (-s)) -
          erfcEReal (erealShiftScale (d / Real.sqrt N₀) (hi p) (-s))) / 2).sum := by
  induction L with
  | nil =>
    simp
  | cons p ps ih =>
    rw [List.pairwise_cons] at hdisj
    have hunion :
        {n : ℝ | ∃ q ∈ p :: ps, inScaledIco (lo q) (hi q) d (s * d + n)} =
          {n : ℝ | inScaledIco (lo p) (hi p) d (s * d + n)} ∪
            {n : ℝ | ∃ q ∈ ps, inScaledIco (lo q) (hi q) d (s * d + n)} := by
      ext n
      simp only [List.mem_cons, exists_eq_or_imp, mem_ofPred_eq, mem_union]
    have hset_disj :
        Disjoint
          {n : ℝ | inScaledIco (lo p) (hi p) d (s * d + n)}
          {n : ℝ | ∃ q ∈ ps, inScaledIco (lo q) (hi q) d (s * d + n)} := by
      rw [Set.disjoint_left]
      intro n hn1 ⟨q, hq, hn2⟩
      exact Set.disjoint_left.mp (hdisj.1 q hq) hn1 hn2
    have hm_enn :
        (pamNoiseMeasure N₀ hN.le)
          ({n : ℝ | inScaledIco (lo p) (hi p) d (s * d + n)} ∪
            {n : ℝ | ∃ q ∈ ps, inScaledIco (lo q) (hi q) d (s * d + n)}) =
        (pamNoiseMeasure N₀ hN.le) {n : ℝ | inScaledIco (lo p) (hi p) d (s * d + n)} +
          (pamNoiseMeasure N₀ hN.le)
            {n : ℝ | ∃ q ∈ ps, inScaledIco (lo q) (hi q) d (s * d + n)} :=
      MeasureTheory.measure_union hset_disj
        (measurableSet_exists_inScaledIco_shift ps lo hi hd s)
    have huniv_ne_top : (pamNoiseMeasure N₀ hN.le) Set.univ ≠ ⊤ := by
      unfold pamNoiseMeasure
      have h1_real : (gaussianReal 0 ⟨N₀ / 2, by positivity⟩).real (Iio 0) = 1 / 2 := by
        rw [gaussianReal_Iio_eq_erfc hN, zero_div, TauCeti.Real.erfc_zero]
        norm_num
      have h2_real : (gaussianReal 0 ⟨N₀ / 2, by positivity⟩).real (Ici 0) = 1 / 2 := by
        rw [gaussianReal_Ici_eq_erfc hN, zero_div, TauCeti.Real.erfc_zero]
      have h1_top : (gaussianReal 0 ⟨N₀ / 2, by positivity⟩) (Iio 0) ≠ ⊤ := by
        intro htop
        rw [MeasureTheory.Measure.real, htop, ENNReal.toReal_top] at h1_real
        norm_num at h1_real
      have h2_top : (gaussianReal 0 ⟨N₀ / 2, by positivity⟩) (Ici 0) ≠ ⊤ := by
        intro htop
        rw [MeasureTheory.Measure.real, htop, ENNReal.toReal_top] at h2_real
        norm_num at h2_real
      have huniv_eq : (Set.univ : Set ℝ) = Iio 0 ∪ Ici 0 := Set.Iio_union_Ici.symm
      rw [huniv_eq]
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h1_top, h2_top⟩)
        (MeasureTheory.measure_union_le _ _)
    have hne1 :
        (pamNoiseMeasure N₀ hN.le) {n : ℝ | inScaledIco (lo p) (hi p) d (s * d + n)} ≠ ⊤ :=
      ne_top_of_le_ne_top huniv_ne_top (MeasureTheory.measure_mono (Set.subset_univ _))
    have hne2 :
        (pamNoiseMeasure N₀ hN.le)
          {n : ℝ | ∃ q ∈ ps, inScaledIco (lo q) (hi q) d (s * d + n)} ≠ ⊤ :=
      ne_top_of_le_ne_top huniv_ne_top (MeasureTheory.measure_mono (Set.subset_univ _))
    have hm :
        (pamNoiseMeasure N₀ hN.le).real
          ({n : ℝ | inScaledIco (lo p) (hi p) d (s * d + n)} ∪
            {n : ℝ | ∃ q ∈ ps, inScaledIco (lo q) (hi q) d (s * d + n)}) =
        (pamNoiseMeasure N₀ hN.le).real {n : ℝ | inScaledIco (lo p) (hi p) d (s * d + n)} +
          (pamNoiseMeasure N₀ hN.le).real
            {n : ℝ | ∃ q ∈ ps, inScaledIco (lo q) (hi q) d (s * d + n)} := by
      simp only [MeasureTheory.Measure.real, hm_enn, ENNReal.toReal_add hne1 hne2]
    obtain ⟨hlu, hne⟩ := hbounds p List.mem_cons_self
    have hhead :
        (pamNoiseMeasure N₀ hN.le).real {n : ℝ | inScaledIco (lo p) (hi p) d (s * d + n)} =
          (erfcEReal (erealShiftScale (d / Real.sqrt N₀) (lo p) (-s)) -
            erfcEReal (erealShiftScale (d / Real.sqrt N₀) (hi p) (-s))) / 2 :=
      gaussianReal_interval_eq_erfcEReal hN hd hlu hne
    rw [hunion, hm, hhead,
      ih (fun q hq ↦ hbounds q (List.mem_cons_of_mem p hq)) hdisj.2, List.map_cons, List.sum_cons]

private lemma finset_univ_filter_sum_eq_list {n : ℕ} (P : Fin n → Bool) (f : Fin n → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ P i = true), f i) =
      (((List.finRange n).filter P).map f).sum := by
  change ((Finset.univ.filter (fun i : Fin n ↦ P i = true)).val.map f).sum = _
  have hval : (Finset.univ.filter (fun i : Fin n ↦ P i = true)).val =
      (((List.finRange n).filter P : List (Fin n)) : Multiset (Fin n)) := by
    rw [Finset.filter_val, Fin.univ_def]
    simp [Multiset.filter_coe]
  rw [hval, Multiset.map_coe, Multiset.sum_coe]

private lemma list_sum_flatMap {α : Type*} (L : List α) (f : α → List ℝ) :
    (L.flatMap f).sum = (L.map fun a ↦ (f a).sum).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [ih]

private lemma triple_list_sum_div_two {α β γ : Type*}
    (L₁ : List α) (L₂ : α → List β) (L₃ : α → β → List γ) (f : α → β → γ → ℝ) :
    (L₁.map fun a ↦ ((L₂ a).map fun b ↦ ((L₃ a b).map fun c ↦ f a b c / 2).sum).sum).sum =
      (L₁.map fun a ↦ ((L₂ a).map fun b ↦ ((L₃ a b).map fun c ↦ f a b c).sum).sum).sum / 2 := by
  have h1 : ∀ (L : List γ) (g : γ → ℝ), (L.map fun c ↦ g c / 2).sum = (L.map g).sum / 2 := by
    intro L g; induction L with | nil => simp | cons x xs ih => simp [ih, add_div]
  have h2 : ∀ (L : List β) (g : β → ℝ), (L.map fun b ↦ g b / 2).sum = (L.map g).sum / 2 := by
    intro L g; induction L with | nil => simp | cons x xs ih => simp [ih, add_div]
  have h3 : ∀ (L : List α) (g : α → ℝ), (L.map fun a ↦ g a / 2).sum = (L.map g).sum / 2 := by
    intro L g; induction L with | nil => simp | cons x xs ih => simp [ih, add_div]
  simp only [h1, h2, h3]

/-- **Main Theorem of Section II (Eq. (13))**: For `1 ≤ k ≤ K`, step size `d > 0`, and noise
PSD `N₀ > 0`, the bit-error probability $P_{\mathrm{PAM}}(b_{K, k})$ of the $k$-th bit in
$2^K$-PAM equals the closed-form $\mathrm{erfc}$ sum `pamBitBerClosedForm K k d N₀`. -/
theorem pamBitBerContribution_eq_closedForm {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {d N₀ : ℝ} (hd : 0 < d) (hN : 0 < N₀) :
    pamBitBerContribution K k hk1 hkK d N₀ hN.le = pamBitBerClosedForm K k d N₀ := by
  simp only [pamBitBerContribution]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (2 ^ K) ↦ bitSequence K k hk1 hkK i = true)]
  have htrue_sum :
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ K) ↦ bitSequence K k hk1 hkK i = true),
        (pamNoiseMeasure N₀ hN.le).real (pamBitErrorEvent K k hk1 hkK d i)) =
      ((pBarOne k).map fun p₁ ↦
        ((jRangeOne p₁ K k).map fun j₁ ↦
          ((pZero k).map fun p₀ ↦
            (erfcEReal (erealShiftScale (d / Real.sqrt N₀) (deltaLowerZero K k p₀)
              (-(bitOnePos K k p₁ j₁ : ℝ))) -
            erfcEReal (erealShiftScale (d / Real.sqrt N₀) (deltaUpperZero K k p₀)
              (-(bitOnePos K k p₁ j₁ : ℝ)))) / 2).sum).sum).sum := by
    have hcongr :
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ K) ↦ bitSequence K k hk1 hkK i = true),
          (pamNoiseMeasure N₀ hN.le).real (pamBitErrorEvent K k hk1 hkK d i)) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ K) ↦ bitSequence K k hk1 hkK i = true),
          (pamNoiseMeasure N₀ hN.le).real
            {n : ℝ | inBitZeroRegion K k d ((pamLevel K i : ℝ) * d + n)}) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      simp only [pamBitErrorEvent, hi.2, ↓reduceIte, pamReceived_def]
    rw [hcongr, finset_univ_filter_sum_eq_list
      (fun i : Fin (2 ^ K) ↦ bitSequence K k hk1 hkK i)
      (fun i ↦ (pamNoiseMeasure N₀ hN.le).real
        {n : ℝ | inBitZeroRegion K k d ((pamLevel K i : ℝ) * d + n)})]
    have hmap :
        (((List.finRange (2 ^ K)).filter (fun i ↦ bitSequence K k hk1 hkK i)).map
          (fun i ↦ (pamNoiseMeasure N₀ hN.le).real
            {n : ℝ | inBitZeroRegion K k d ((pamLevel K i : ℝ) * d + n)})) =
        ((((List.finRange (2 ^ K)).filter (fun i ↦ bitSequence K k hk1 hkK i)).map
          (pamLevel K)).map fun s : ℤ ↦
            (pamNoiseMeasure N₀ hN.le).real
              {n : ℝ | inBitZeroRegion K k d ((s : ℝ) * d + n)}) := by
      rw [List.map_map]
      rfl
    rw [hmap, ← bitOnePos_eq_filter_pamLevel hk1 hkK, List.map_flatMap, list_sum_flatMap]
    congr 1
    refine List.map_congr_left fun p₁ _ ↦ ?_
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun j₁ _ ↦ ?_
    exact measureReal_exists_inScaledIco_shift (pZero k) (deltaLowerZero K k) (deltaUpperZero K k)
      hd hN (bitOnePos K k p₁ j₁ : ℝ)
      (fun p₀ hp₀ ↦ deltaZero_bounds hk1 hkK hp₀)
      (inBitZeroRegion_pairwise_disjoint hk1 hkK hd)
  have hfalse_sum :
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ K) ↦ ¬ bitSequence K k hk1 hkK i = true),
        (pamNoiseMeasure N₀ hN.le).real (pamBitErrorEvent K k hk1 hkK d i)) =
      ((pBarZero k).map fun p₀ ↦
        ((jRangeZero p₀ K k).map fun j₀ ↦
          ((pOne k).map fun p₁ ↦
            (erfcEReal (erealShiftScale (d / Real.sqrt N₀) (deltaLowerOne K k p₁)
              (-(bitZeroPos K k p₀ j₀ : ℝ))) -
            erfcEReal (erealShiftScale (d / Real.sqrt N₀) (deltaUpperOne K k p₁)
              (-(bitZeroPos K k p₀ j₀ : ℝ)))) / 2).sum).sum).sum := by
    have hcongr :
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ K) ↦ ¬ bitSequence K k hk1 hkK i = true),
          (pamNoiseMeasure N₀ hN.le).real (pamBitErrorEvent K k hk1 hkK d i)) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ K) ↦ (!bitSequence K k hk1 hkK i) = true),
          (pamNoiseMeasure N₀ hN.le).real
            {n : ℝ | inBitOneRegion K k d ((pamLevel K i : ℝ) * d + n)}) := by
      refine Finset.sum_congr (by ext i; simp) fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      simp only [Bool.not_eq_true'] at hi
      simp only [pamBitErrorEvent, hi.2, Bool.false_eq_true, ↓reduceIte, pamReceived_def]
    rw [hcongr, finset_univ_filter_sum_eq_list
      (fun i : Fin (2 ^ K) ↦ !bitSequence K k hk1 hkK i)
      (fun i ↦ (pamNoiseMeasure N₀ hN.le).real
        {n : ℝ | inBitOneRegion K k d ((pamLevel K i : ℝ) * d + n)})]
    have hmap :
        (((List.finRange (2 ^ K)).filter (fun i ↦ !bitSequence K k hk1 hkK i)).map
          (fun i ↦ (pamNoiseMeasure N₀ hN.le).real
            {n : ℝ | inBitOneRegion K k d ((pamLevel K i : ℝ) * d + n)})) =
        ((((List.finRange (2 ^ K)).filter (fun i ↦ !bitSequence K k hk1 hkK i)).map
          (pamLevel K)).map fun s : ℤ ↦
            (pamNoiseMeasure N₀ hN.le).real
              {n : ℝ | inBitOneRegion K k d ((s : ℝ) * d + n)}) := by
      rw [List.map_map]
      rfl
    rw [hmap, ← bitZeroPos_eq_filter_pamLevel hk1 hkK, List.map_flatMap, list_sum_flatMap]
    congr 1
    refine List.map_congr_left fun p₀ _ ↦ ?_
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun j₀ _ ↦ ?_
    exact measureReal_exists_inScaledIco_shift (pOne k) (deltaLowerOne K k) (deltaUpperOne K k)
      hd hN (bitZeroPos K k p₀ j₀ : ℝ)
      (fun p₁ hp₁ ↦ deltaOne_bounds hk1 hkK hp₁)
      (inBitOneRegion_pairwise_disjoint hk1 hkK hd)
  rw [htrue_sum, hfalse_sum, triple_list_sum_div_two, triple_list_sum_div_two]
  simp only [pamBitBerClosedForm, div_eq_mul_inv, mul_inv]
  ring

/-- Total closed-form BER of $2^K$-PAM summed over all $K$ bit positions. -/
theorem pamBer_eq_closedForm (K : ℕ) {d N₀ : ℝ} (hd : 0 < d) (hN : 0 < N₀) :
    pamBer K d N₀ hN.le = ∑ k ∈ Finset.Icc 1 K, pamBitBerClosedForm K k d N₀ := by
  simp only [pamBer]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  simp [hk, pamBitBerContribution_eq_closedForm hk.1 hk.2 hd hN]

/-- Specialization of `pamBer_eq_closedForm` to $2$-PAM ($K = 1$, BPSK):
$P_{\mathrm{PAM}}(b_{1, 1}) = \frac{1}{2}\mathrm{erfc}(d / \sqrt{N_0})$. -/
theorem pamBer_one_eq {d N₀ : ℝ} (hd : 0 < d) (hN : 0 < N₀) :
    pamBer 1 d N₀ hN.le = TauCeti.Real.erfc (d / Real.sqrt N₀) / 2 := by
  rw [pamBer_eq_closedForm 1 hd hN, Finset.Icc_self, Finset.sum_singleton]
  simp only [pamBitBerClosedForm, pBarZero_one, pBarOne_one, pZero_one, pOne_one,
    jRangeZero_one_one, jRangeOne_one_one, bitZeroPos_one_one, bitOnePos_one_one,
    deltaLowerOne_one_one, deltaUpperOne_one_one, deltaLowerZero_one_one, deltaUpperZero_one_one,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
    Int.cast_neg, neg_neg, erealShiftScale_bot, erealShiftScale_top, erfcEReal_bot, erfcEReal_top]
  rw [← EReal.coe_zero]
  simp only [erealShiftScale_coe, erfcEReal_coe]
  norm_num [TauCeti.Real.erfc_neg, div_eq_mul_inv]
  ring

end Papers.arxiv_2012_03422
