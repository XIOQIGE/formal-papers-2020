module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ram S. Dubey, Giorgio Laguzzi, "Equitable
   preference relations on infinite utility streams", arXiv:2012.06481 (v1),
   https://arxiv.org/abs/2012.06481. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2012_06481.InfiniteEquityHelpers

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Theorem 1 and Question 1: Infinite Equity vs. Finite Anonymity

Formalization of Section 4.1 (`\label{T1}`), Question 1 (`\label{Q1}`), and the bounded-pairing
half of Remark 2 (`\label{R2}`) of Ram S. Dubey and Giorgio Laguzzi, *"Equitable preference
relations on infinite utility streams"* (`arXiv:2012.06481v1`).

## Main declarations

- `Papers.«arxiv-2012.06481».t1Alpha`, `t1Beta`: 1-bounded parity-block pairing functions used for
  `x(r) ≺ y(r)` and `y' ≺ x(s)` in Theorem 1.
- `Papers.«arxiv-2012.06481».theorem1_pairing_bounded`: proof that `t1Alpha` and `t1Beta` satisfy
  `PairingFn.IsBounded` with step bound `1`.
- `Papers.«arxiv-2012.06481».no_swf_ie_an_of_four_elts`, `theorem1`, `theorem1_ncard`,
  `theorem1_ipd_of_equal_step`: impossibility of real-valued social welfare functions satisfying
  Infinite Equity (or equal-step Infinite Pigou-Dalton) and Finite Anonymity whenever `|Y| ≥ 4`.
- `Papers.«arxiv-2012.06481».question1_negative`: negative answer to Question 1 (`\label{Q1}`).
- `Papers.«arxiv-2012.06481».theorem1_unitInterval_witness`: concrete instantiation of Theorem 1
  and equal-step IPD impossibility on `Y = [0, 1]`.

## Source correspondence

- `GSE-2021-02-02-2021.tex` (`arXiv:2012.06481v1`):
  - Section 4 (lines 698–702): Question `\label{Q1}`.
  - Section 4.1 (lines 735–830): Theorem `\label{T1}`.
  - Section 4.2 & Section 5 (lines 876–880, 986–987): bounded pairing property of Remark
    `\label{R2}`.

## Formalization notes

- **Zero-indexed parity convention**: the proof of `\label{T1}` in `arXiv:2012.06481v1` pairs
  `1`-indexed coordinates `(2n - 1, 2n)`; under Lean's `0`-based `ℕ`, these correspond to
  `(2n, 2n + 1)` without changing any statement.
- **Equal-step assumption for IPD**: `IsGPDPair` requires exact additive transfer steps
  `(y i : ℝ) + ε = x i` and `(x (α i) : ℝ) = y (α i) - ε`, so the IPD analogue requires four
  elements `a < b < c < d` with `b - a = d - c` (`theorem1_ipd_of_equal_step`).
-/

public section

namespace Papers.arxiv_2012_06481

section TheoremOneAndQuestionOne

private lemma exists_t1Seq_step (r : Set.Ioo (0 : ℝ) 1) (k m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ r.1 < qn n ∧ qn n < r.1 + 1 / ((k : ℝ) + 1) := by
  let v : ℝ := min 1 (r.1 + 1 / ((k : ℝ) + 1))
  have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hrv : r.1 < v := lt_min r.2.2 (by linarith)
  have hinf := infinite_qn_in_Ioo r.2.1.le (min_le_left _ _) hrv
  obtain ⟨n, hn, hn_mem⟩ := hinf.exists_notMem_finset (Finset.range m)
  rw [Finset.mem_range, not_lt] at hn_mem
  exact ⟨n, hn_mem, hn.1, lt_of_lt_of_le hn.2 (min_le_right _ _)⟩

private noncomputable def t1Seq (r : Set.Ioo (0 : ℝ) 1) : ℕ → ℕ
  | 0 => Classical.choose (exists_t1Seq_step r 0 0)
  | k + 1 => Classical.choose (exists_t1Seq_step r (k + 1) (t1Seq r k + 1))

private lemma t1Seq_spec (r : Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    r.1 < qn (t1Seq r k) ∧ qn (t1Seq r k) < r.1 + 1 / ((k : ℝ) + 1) := by
  cases k with
  | zero => exact (Classical.choose_spec (exists_t1Seq_step r 0 0)).2
  | succ k => exact (Classical.choose_spec (exists_t1Seq_step r (k + 1) (t1Seq r k + 1))).2

private lemma t1Seq_strictMono (r : Set.Ioo (0 : ℝ) 1) : StrictMono (t1Seq r) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have h := (Classical.choose_spec (exists_t1Seq_step r (k + 1) (t1Seq r k + 1))).1
  change t1Seq r k < Classical.choose (exists_t1Seq_step r (k + 1) (t1Seq r k + 1))
  omega

private noncomputable def t1N (r : Set.Ioo (0 : ℝ) 1) : Set ℕ :=
  Set.range (t1Seq r)

private lemma t1N_infinite (r : Set.Ioo (0 : ℝ) 1) : (t1N r).Infinite :=
  Set.infinite_range_of_injective (t1Seq_strictMono r).injective

private lemma t1N_subset_U (r : Set.Ioo (0 : ℝ) 1) : t1N r ⊆ t1U r.1 := by
  rintro n ⟨k, rfl⟩
  exact le_of_lt (t1Seq_spec r k).1

/-- Pairing function used for `x(r) ≺ y(r)` in Theorem 1. -/
noncomputable def t1Alpha (r : Set.Ioo (0 : ℝ) 1) : PairingFn :=
  parityBlockPairing (t1N r)

private lemma t1Alpha_eq (r : Set.Ioo (0 : ℝ) 1) : t1Alpha r = parityBlockPairing (t1N r) :=
  rfl

private noncomputable def t1Exceed (r s : Set.Ioo (0 : ℝ) 1) : Set ℕ :=
  {n : ℕ | n ∈ t1N r ∧ s.1 ≤ qn n}

private lemma t1Exceed_finite (r s : Set.Ioo (0 : ℝ) 1) (hrs : r < s) :
    (t1Exceed r s).Finite := by
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (sub_pos.mpr (show (r : ℝ) < s from hrs))
  refine ((Finset.range K).image (t1Seq r)).finite_toSet.subset ?_
  rintro n ⟨⟨k, rfl⟩, hqn⟩
  have hlt := (t1Seq_spec r k).2
  have hinv : (1 : ℝ) / ((K : ℝ) + 1) < 1 / ((k : ℝ) + 1) := by linarith
  have hkK : k < K := by
    rw [one_div_lt_one_div (by positivity) (by positivity)] at hinv
    exact_mod_cast (by linarith : (k : ℝ) < K)
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hkK))

private noncomputable def t1Gap (r s : Set.Ioo (0 : ℝ) 1) : Set ℕ :=
  (t1U r.1 ∩ t1L s.1) \ t1N r

private lemma t1Gap_infinite (r s : Set.Ioo (0 : ℝ) 1) (hrs : r < s) :
    (t1Gap r s).Infinite := by
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (sub_pos.mpr (show (r : ℝ) < s from hrs))
  have hMpos : (0 : ℝ) < (1 : ℝ) / ((M : ℝ) + 1) := by positivity
  let u : ℝ := r.1 + 1 / ((M : ℝ) + 1)
  have hus : u < s.1 := by dsimp [u]; linarith
  have hu0 : 0 ≤ u := by dsimp [u]; linarith [r.2.1]
  have hinf := infinite_qn_in_Ioo hu0 s.2.2.le hus
  have hinter : ({n : ℕ | u < qn n ∧ qn n < s.1} ∩ t1N r).Finite := by
    refine ((Finset.range M).image (t1Seq r)).finite_toSet.subset ?_
    rintro n ⟨⟨hun, _⟩, ⟨k, rfl⟩⟩
    have hlt := (t1Seq_spec r k).2
    have hinv : (1 : ℝ) / ((M : ℝ) + 1) < 1 / ((k : ℝ) + 1) := by dsimp [u] at hun; linarith
    have hkM : k < M := by
      rw [one_div_lt_one_div (by positivity) (by positivity)] at hinv
      exact_mod_cast (by linarith : (k : ℝ) < M)
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hkM))
  refine (hinf.sdiff hinter).mono ?_
  rintro n ⟨⟨hun, hns⟩, hnN⟩
  refine ⟨⟨?_, hns⟩, fun h ↦ hnN ⟨⟨hun, hns⟩, h⟩⟩
  change (r : ℝ) ≤ qn n
  dsimp [u] at hun
  linarith

private noncomputable def t1ExceedFinset (r s : Set.Ioo (0 : ℝ) 1) (hrs : r < s) : Finset ℕ :=
  (t1Exceed_finite r s hrs).toFinset

private noncomputable def t1GapMatch (r s : Set.Ioo (0 : ℝ) 1) (hrs : r < s) :
    {E : Finset ℕ // ↑E ⊆ t1Gap r s ∧ E.card = (t1ExceedFinset r s hrs).card} := by
  classical
  have hex := (t1Gap_infinite r s hrs).exists_subset_card_eq (t1ExceedFinset r s hrs).card
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

private noncomputable def t1BetaSet (r s : Set.Ioo (0 : ℝ) 1) (hrs : r < s) : Set ℕ :=
  (t1U r.1 ∩ t1L s.1) \ (t1N r ∪ ↑(t1GapMatch r s hrs).1)

private lemma t1BetaSet_infinite (r s : Set.Ioo (0 : ℝ) 1) (hrs : r < s) :
    (t1BetaSet r s hrs).Infinite := by
  refine ((t1Gap_infinite r s hrs).sdiff (t1GapMatch r s hrs).1.finite_toSet).mono ?_
  rintro n ⟨⟨⟨hu, hl⟩, hnN⟩, hnE⟩
  exact ⟨⟨hu, hl⟩, fun h ↦ h.elim hnN hnE⟩

/-- Pairing function used for `y' ≺ x(s)` in Theorem 1. -/
noncomputable def t1Beta (r s : Set.Ioo (0 : ℝ) 1) (hrs : r < s) : PairingFn :=
  parityBlockPairing (t1BetaSet r s hrs)

private lemma t1Beta_eq (r s : Set.Ioo (0 : ℝ) 1) (hrs : r < s) :
    t1Beta r s hrs = parityBlockPairing (t1BetaSet r s hrs) :=
  rfl

/-- **Remark 2 (Theorem 1 boundedness)**: Both pairing functions used for `x(r) ≺ y(r)` and
`y' ≺ x(s)` in Theorem 1 satisfy `PairingFn.IsBounded` with explicit bound `1`. -/
theorem theorem1_pairing_bounded :
    (∀ r : Set.Ioo (0 : ℝ) 1,
      (t1Alpha r).IsBounded ∧
        ∀ n (hn : n ∈ (t1Alpha r).Dom),
          Int.natAbs (((t1Alpha r).apply n hn : ℤ) - n) ≤ 1) ∧
    (∀ (r s : Set.Ioo (0 : ℝ) 1) (hrs : r < s),
      (t1Beta r s hrs).IsBounded ∧
        ∀ n (hn : n ∈ (t1Beta r s hrs).Dom),
          Int.natAbs (((t1Beta r s hrs).apply n hn : ℤ) - n) ≤ 1) := by
  refine ⟨fun r ↦ ?_, fun r s hrs ↦ ?_⟩
  · rw [t1Alpha_eq]
    exact ⟨parityBlockPairing_isBounded _, parityBlockPairing_bound_one _⟩
  · rw [t1Beta_eq]
    exact ⟨parityBlockPairing_isBounded _, parityBlockPairing_bound_one _⟩

private noncomputable def t1Stream {Y : Set ℝ} (a b c d : Y) (B : Set ℕ) (t : ℕ) : Y := by
  classical
  exact if t / 2 ∈ B then (if t % 2 = 0 then b else c) else (if t % 2 = 0 then a else d)

private lemma t1Stream_mem {Y : Set ℝ} (a b c d : Y) {B : Set ℕ} {n : ℕ} (hn : n ∈ B) :
    t1Stream a b c d B (2 * n) = b ∧ t1Stream a b c d B (2 * n + 1) = c := by
  classical
  have h0 : (2 * n) / 2 = n := by omega
  have h1 : (2 * n + 1) / 2 = n := by omega
  have h0m : (2 * n) % 2 = 0 := by omega
  simp [t1Stream, h0, h1, h0m, hn]

private lemma t1Stream_notMem {Y : Set ℝ} (a b c d : Y) {B : Set ℕ} {n : ℕ} (hn : n ∉ B) :
    t1Stream a b c d B (2 * n) = a ∧ t1Stream a b c d B (2 * n + 1) = d := by
  classical
  have h0 : (2 * n) / 2 = n := by omega
  have h1 : (2 * n + 1) / 2 = n := by omega
  have h0m : (2 * n) % 2 = 0 := by omega
  simp [t1Stream, h0, h1, h0m, hn]

private lemma t1_xr_lt_yr_quad {Y : Set ℝ} (a b c d : Y) (r : Set.Ioo (0 : ℝ) 1) :
    let x := t1Stream a b c d (t1L r.1)
    let y := t1Stream a b c d (t1L r.1 ∪ t1N r)
    (∀ n ∈ t1N r,
      (x (2 * n) : ℝ) = a ∧ (y (2 * n) : ℝ) = b ∧
        (y (2 * n + 1) : ℝ) = c ∧ (x (2 * n + 1) : ℝ) = d) ∧
    (∀ n ∉ t1N r, y (2 * n) = x (2 * n) ∧ y (2 * n + 1) = x (2 * n + 1)) := by
  constructor
  · intro n hn
    have hnL : n ∉ t1L r.1 := not_lt.mpr (show (r : ℝ) ≤ qn n from t1N_subset_U r hn)
    have hnU : n ∈ t1L r.1 ∪ t1N r := Or.inr hn
    obtain ⟨hx0, hx1⟩ := t1Stream_notMem a b c d hnL
    obtain ⟨hy0, hy1⟩ := t1Stream_mem a b c d hnU
    rw [hx0, hy0, hy1, hx1]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro n hn
    by_cases hnL : n ∈ t1L r.1
    · have hnU : n ∈ t1L r.1 ∪ t1N r := Or.inl hnL
      obtain ⟨hx0, hx1⟩ := t1Stream_mem a b c d hnL
      obtain ⟨hy0, hy1⟩ := t1Stream_mem a b c d hnU
      exact ⟨hy0.trans hx0.symm, hy1.trans hx1.symm⟩
    · have hnot : n ∉ t1L r.1 ∪ t1N r := fun h ↦ h.elim hnL hn
      obtain ⟨hx0, hx1⟩ := t1Stream_notMem a b c d hnL
      obtain ⟨hy0, hy1⟩ := t1Stream_notMem a b c d hnot
      exact ⟨hy0.trans hx0.symm, hy1.trans hx1.symm⟩

private noncomputable def t1SwapPerm (r s : Set.Ioo (0 : ℝ) 1) (hrs : r < s) :
    {g : ℕ → ℕ // (∀ t, g (g t) = t) ∧
      (∃ S : Finset ℕ, ∀ t, t ∉ S → g t = t) ∧
      (∀ n ∈ t1ExceedFinset r s hrs,
        (g (2 * n)) / 2 ∈ t1Gap r s ∧ (g (2 * n)) / 2 ∉ t1N r) ∧
      (∀ n ∈ (t1GapMatch r s hrs).1, (g (2 * n)) / 2 ∈ t1ExceedFinset r s hrs) ∧
      (∀ n, g (2 * n + 1) = g (2 * n) + 1 ∧ g (2 * n) % 2 = 0) ∧
      (∀ n, n ∉ t1ExceedFinset r s hrs → n ∉ (t1GapMatch r s hrs).1 →
        g (2 * n) = 2 * n ∧ g (2 * n + 1) = 2 * n + 1)} := by
  classical
  let F := t1ExceedFinset r s hrs
  let E := (t1GapMatch r s hrs).1
  have hEsub : ↑E ⊆ t1Gap r s := (t1GapMatch r s hrs).2.1
  have hcard : E.card = F.card := (t1GapMatch r s hrs).2.2
  have hdisj : Disjoint F E := Finset.disjoint_left.mpr fun n hnF hnE ↦
    (hEsub (Finset.mem_coe.mpr hnE)).2 ((t1Exceed_finite r s hrs).mem_toFinset.mp hnF).1
  let e : ↥F ≃ ↥E := (F.equivFin.trans (Fin.castOrderIso hcard.symm).toEquiv).trans E.equivFin.symm
  let b : ℕ → ℕ := fun n ↦
    if hF : n ∈ F then (e ⟨n, hF⟩).1 else if hE : n ∈ E then (e.symm ⟨n, hE⟩).1 else n
  have hb_invol : ∀ n, b (b n) = n := by
    intro n
    by_cases hF : n ∈ F
    · have hbnE : b n ∈ E := by simp only [b, hF, ↓reduceDIte]; exact (e ⟨n, hF⟩).2
      have hbnF : b n ∉ F := Finset.disjoint_right.mp hdisj hbnE
      have hsub : (⟨b n, hbnE⟩ : ↥E) = e ⟨n, hF⟩ := Subtype.ext (by simp only [b, hF, ↓reduceDIte])
      simp only [b, hbnF, ↓reduceDIte, hbnE, hsub, e.symm_apply_apply]
    · by_cases hE : n ∈ E
      · have hbnF : b n ∈ F := by simp only [b, hF, ↓reduceDIte, hE]; exact (e.symm ⟨n, hE⟩).2
        have hsub : (⟨b n, hbnF⟩ : ↥F) = e.symm ⟨n, hE⟩ :=
          Subtype.ext (by simp only [b, hF, ↓reduceDIte, hE])
        simp only [b, hbnF, ↓reduceDIte, hsub, e.apply_symm_apply]
      · simp only [b, hF, ↓reduceDIte, hE]
  let g : ℕ → ℕ := fun t ↦ 2 * b (t / 2) + t % 2
  have hg_even : ∀ n, g (2 * n) = 2 * b n := fun n ↦ by
    dsimp only [g]
    have hdiv : (2 * n) / 2 = n := by omega
    have hmod : (2 * n) % 2 = 0 := by omega
    rw [hdiv, hmod]
    omega
  have hg_odd : ∀ n, g (2 * n + 1) = 2 * b n + 1 := fun n ↦ by
    dsimp only [g]
    have hdiv : (2 * n + 1) / 2 = n := by omega
    have hmod : (2 * n + 1) % 2 = 1 := by omega
    rw [hdiv, hmod]
  refine ⟨g, fun t ↦ ?_, ?_, ?_, ?_, fun n ↦ ?_, fun n hnF hnE ↦ ?_⟩
  · have hdiv : g t / 2 = b (t / 2) := by dsimp only [g]; omega
    have hmod : g t % 2 = t % 2 := by dsimp only [g]; omega
    change 2 * b (g t / 2) + g t % 2 = t
    rw [hdiv, hmod, hb_invol]
    omega
  · refine ⟨(F ∪ E).biUnion fun n ↦ {2 * n, 2 * n + 1}, fun t ht ↦ ?_⟩
    rw [Finset.mem_biUnion, not_exists] at ht
    have hsub := ht (t / 2)
    rw [not_and_or, Finset.mem_union, not_or] at hsub
    have hnot : t / 2 ∉ F ∧ t / 2 ∉ E :=
      hsub.resolve_right (fun h ↦ h (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega))
    dsimp only [g]
    rw [show b (t / 2) = t / 2 by simp only [b, hnot.1, ↓reduceDIte, hnot.2]]
    omega
  · intro n hnF
    rw [hg_even n, show (2 * b n) / 2 = b n by omega]
    have hnF' : n ∈ F := hnF
    have hbn : b n = (e ⟨n, hnF'⟩).1 := by simp only [b, hnF', ↓reduceDIte]
    have hmG : (e ⟨n, hnF'⟩).1 ∈ t1Gap r s := hEsub (Finset.mem_coe.mpr (e ⟨n, hnF'⟩).2)
    rw [hbn]
    exact ⟨hmG, hmG.2⟩
  · intro n hnE
    have hnE' : n ∈ E := hnE
    have hnF : n ∉ F := Finset.disjoint_right.mp hdisj hnE'
    rw [hg_even n, show (2 * b n) / 2 = b n by omega]
    have hbn : b n = (e.symm ⟨n, hnE'⟩).1 := by simp only [b, hnF, ↓reduceDIte, hnE']
    rw [hbn]
    exact (e.symm ⟨n, hnE'⟩).2
  · rw [hg_even n, hg_odd n]; omega
  · have hnF' : n ∉ F := hnF
    have hnE' : n ∉ E := hnE
    have hbn : b n = n := by simp only [b, hnF', ↓reduceDIte, hnE']
    rw [hg_even n, hg_odd n, hbn]
    exact ⟨rfl, rfl⟩

private lemma t1_yr'_rel_xs {Y : Set ℝ} (a b c d : Y) (r s : Set.Ioo (0 : ℝ) 1) (hrs : r < s) :
    let g := (t1SwapPerm r s hrs).1
    let x := t1Stream a b c d (t1L s.1)
    let y' : ℕ → Y := fun t ↦ t1Stream a b c d (t1L r.1 ∪ t1N r) (g t)
    (∀ n ∈ t1BetaSet r s hrs,
      (y' (2 * n) : ℝ) = a ∧ (x (2 * n) : ℝ) = b ∧
        (x (2 * n + 1) : ℝ) = c ∧ (y' (2 * n + 1) : ℝ) = d) ∧
    (∀ n ∉ t1BetaSet r s hrs,
      x (2 * n) = y' (2 * n) ∧ x (2 * n + 1) = y' (2 * n + 1)) := by
  classical
  obtain ⟨g, _, _, hF_map, hE_map, hparity, hrest_map⟩ := t1SwapPerm r s hrs
  dsimp only
  set x := t1Stream a b c d (t1L s.1)
  set y := t1Stream a b c d (t1L r.1 ∪ t1N r)
  set y' : ℕ → Y := fun t ↦ y (g t)
  constructor
  · rintro n ⟨⟨hnUr, hnLs⟩, hnNE⟩
    have hnN : n ∉ t1N r := fun h ↦ hnNE (Or.inl h)
    have hnF : n ∉ t1ExceedFinset r s hrs := fun h ↦
      hnN ((t1Exceed_finite r s hrs).mem_toFinset.mp h).1
    rcases hrest_map n hnF (fun h ↦ hnNE (Or.inr (Finset.mem_coe.mpr h))) with ⟨hg0, hg1⟩
    have hnot : n ∉ t1L r.1 ∪ t1N r :=
      fun h ↦ h.elim (not_lt.mpr (show (r : ℝ) ≤ qn n from hnUr)) hnN
    obtain ⟨hx0, hx1⟩ := t1Stream_mem a b c d hnLs
    obtain ⟨hy0, hy1⟩ := t1Stream_notMem a b c d hnot
    change (y (g (2 * n)) : ℝ) = a ∧ (x (2 * n) : ℝ) = b ∧
      (x (2 * n + 1) : ℝ) = c ∧ (y (g (2 * n + 1)) : ℝ) = d
    rw [hg0, hg1]
    have hx0' : x (2 * n) = b := hx0
    have hx1' : x (2 * n + 1) = c := hx1
    have hy0' : y (2 * n) = a := hy0
    have hy1' : y (2 * n + 1) = d := hy1
    rw [hx0', hx1', hy0', hy1']
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro n hnB
    obtain ⟨hg_succ, hg_mod⟩ := hparity n
    set m := (g (2 * n)) / 2
    have hg0 : g (2 * n) = 2 * m := by omega
    have hg1 : g (2 * n + 1) = 2 * m + 1 := by rw [hg_succ, hg0]
    change x (2 * n) = y (g (2 * n)) ∧ x (2 * n + 1) = y (g (2 * n + 1))
    rw [hg0, hg1]
    have hiff : n ∈ t1L s.1 ↔ m ∈ t1L r.1 ∪ t1N r := by
      by_cases hnF : n ∈ t1ExceedFinset r s hrs
      · obtain ⟨hmG, hmN⟩ := hF_map n hnF
        have hnUs : n ∉ t1L s.1 := not_lt.mpr ((t1Exceed_finite r s hrs).mem_toFinset.mp hnF).2
        have hmLr : m ∉ t1L r.1 := not_lt.mpr (show (r : ℝ) ≤ qn m from hmG.1.1)
        exact iff_of_false hnUs (fun h ↦ h.elim hmLr hmN)
      · by_cases hnE : n ∈ (t1GapMatch r s hrs).1
        · have hnLs : n ∈ t1L s.1 := ((t1GapMatch r s hrs).2.1 (Finset.mem_coe.mpr hnE)).1.2
          have hmN : m ∈ t1N r := ((t1Exceed_finite r s hrs).mem_toFinset.mp (hE_map n hnE)).1
          exact iff_of_true hnLs (Or.inr hmN)
        · obtain ⟨hg0', _⟩ := hrest_map n hnF hnE
          have hmn : m = n := by omega
          rw [hmn]
          by_cases hnN : n ∈ t1N r
          · refine iff_of_true ?_ (Or.inr hnN)
            by_contra hnUs
            exact hnF ((t1Exceed_finite r s hrs).mem_toFinset.mpr ⟨hnN, not_lt.mp hnUs⟩)
          · have hnot : ¬ (n ∈ t1U r.1 ∧ n ∈ t1L s.1) := fun h ↦
              hnB ⟨h, fun hmem ↦ hmem.elim hnN (fun hE ↦ hnE (Finset.mem_coe.mp hE))⟩
            by_cases hnLr : n ∈ t1L r.1
            · exact iff_of_true (lt_trans (show qn n < r.1 from hnLr) hrs) (Or.inl hnLr)
            · have hnUr : n ∈ t1U r.1 := not_lt.mp (show ¬ qn n < r.1 from hnLr)
              exact iff_of_false (fun h ↦ hnot ⟨hnUr, h⟩) (fun h ↦ h.elim hnLr hnN)
    by_cases hnLs : n ∈ t1L s.1
    · obtain ⟨hx0, hx1⟩ := t1Stream_mem a b c d hnLs
      obtain ⟨hy0, hy1⟩ := t1Stream_mem a b c d (hiff.mp hnLs)
      exact ⟨hx0.trans hy0.symm, hx1.trans hy1.symm⟩
    · obtain ⟨hx0, hx1⟩ := t1Stream_notMem a b c d hnLs
      obtain ⟨hy0, hy1⟩ := t1Stream_notMem a b c d (mt hiff.mpr hnLs)
      exact ⟨hx0.trans hy0.symm, hx1.trans hy1.symm⟩

private lemma no_swf_an_of_four_elts_aux {Y : Set ℝ} (a b c d : Y)
    (W : (ℕ → Y) → ℝ) (hAN : IsANSWF W)
    (P : PairingFn → (ℕ → Y) → (ℕ → Y) → Prop)
    (hW : ∀ u v, (∃ α, α.Dom.Infinite ∧ P α v u) → W u < W v)
    (hAlpha : ∀ r : Set.Ioo (0 : ℝ) 1,
      let x := t1Stream a b c d (t1L r.1)
      let y := t1Stream a b c d (t1L r.1 ∪ t1N r)
      (∀ n ∈ t1N r,
        (x (2 * n) : ℝ) = a ∧ (y (2 * n) : ℝ) = b ∧
          (y (2 * n + 1) : ℝ) = c ∧ (x (2 * n + 1) : ℝ) = d) →
      (∀ n ∉ t1N r, y (2 * n) = x (2 * n) ∧ y (2 * n + 1) = x (2 * n + 1)) →
      P (t1Alpha r) y x)
    (hBeta : ∀ (r s : Set.Ioo (0 : ℝ) 1) (hrs : r < s),
      let x := t1Stream a b c d (t1L s.1)
      let y' : ℕ → Y := fun t ↦ t1Stream a b c d (t1L r.1 ∪ t1N r) ((t1SwapPerm r s hrs).1 t)
      (∀ n ∈ t1BetaSet r s hrs,
        (y' (2 * n) : ℝ) = a ∧ (x (2 * n) : ℝ) = b ∧
          (x (2 * n + 1) : ℝ) = c ∧ (y' (2 * n + 1) : ℝ) = d) →
      (∀ n ∉ t1BetaSet r s hrs,
        x (2 * n) = y' (2 * n) ∧ x (2 * n + 1) = y' (2 * n + 1)) →
      P (t1Beta r s hrs) x y') :
    False := by
  let x := fun r : ℝ ↦ t1Stream a b c d (t1L r)
  let y := fun r : Set.Ioo (0 : ℝ) 1 ↦ t1Stream a b c d (t1L r.1 ∪ t1N r)
  have h1 : ∀ r : Set.Ioo (0 : ℝ) 1, W (x r.1) < W (y r) := fun r ↦ by
    obtain ⟨hin, hout⟩ := t1_xr_lt_yr_quad a b c d r
    exact hW (x r.1) (y r) ⟨t1Alpha r,
      by rw [t1Alpha_eq]; exact parityBlockPairing_infinite (t1N_infinite r),
      hAlpha r hin hout⟩
  have h2 : ∀ r s : Set.Ioo (0 : ℝ) 1, r < s → W (y r) < W (x s.1) := by
    intro r s hrs
    let g := (t1SwapPerm r s hrs).1
    have hg_inv := (t1SwapPerm r s hrs).2.1
    obtain ⟨S, hg_supp⟩ := (t1SwapPerm r s hrs).2.2.1
    let y' : ℕ → Y := fun t ↦ y r (g t)
    have hy_eq : W (y r) = W y' :=
      (antisymmRel_swfRel W (y r) y').mp
        (isAN_involution_finset (swfRel_isPreferenceRel W).isPreorder hAN (y r) S g hg_inv hg_supp)
    obtain ⟨hin, hout⟩ := t1_yr'_rel_xs a b c d r s hrs
    have hlt := hW y' (x s.1) ⟨t1Beta r s hrs,
      by rw [t1Beta_eq]; exact parityBlockPairing_infinite (t1BetaSet_infinite r s hrs),
      hBeta r s hrs hin hout⟩
    linarith
  exact not_exists_disjoint_Ioo (fun r ↦ W (x r.1)) (fun r ↦ W (y r)) h1 h2

/-- **Theorem 1 (four-element form, `\label{T1}`)**: If `Y ⊆ ℝ` contains four elements
`a < b < c < d`, no social welfare function `W : (ℕ → Y) → ℝ` satisfies both Infinite Equity and
Finite Anonymity. -/
theorem no_swf_ie_an_of_four_elts {Y : Set ℝ} {a b c d : ℝ} (ha : a ∈ Y) (hb : b ∈ Y)
    (hc : c ∈ Y) (hd : d ∈ Y) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ¬ ∃ W : (ℕ → Y) → ℝ, IsIESWF W ∧ IsANSWF W := by
  rintro ⟨W, hIE, hAN⟩
  refine no_swf_an_of_four_elts_aux ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ W hAN IsGEPair
    (fun u v h ↦ (strictPart_swfRel W v u).mp (hIE v u h))
    (fun r hin hout ↦ ?_) (fun r s hrs hin hout ↦ ?_)
  · rw [t1Alpha_eq]
    refine isGEPair_parityBlock (t1N r) (t1N_infinite r).nonempty _ _ (fun n hn ↦ ?_) hout
    rcases hin n hn with ⟨h1, h2, h3, h4⟩
    rw [h1, h2, h3, h4]
    exact ⟨hab, hbc, hcd⟩
  · rw [t1Beta_eq]
    refine isGEPair_parityBlock (t1BetaSet r s hrs) (t1BetaSet_infinite r s hrs).nonempty _ _
      (fun n hn ↦ ?_) hout
    rcases hin n hn with ⟨h1, h2, h3, h4⟩
    rw [h1, h2, h3, h4]
    exact ⟨hab, hbc, hcd⟩

/-- **Theorem 1 (`\label{T1}`)**: If `Y ⊆ ℝ` has cardinality at least `4` (`4 ≤ Y.encard`), no
social welfare function `W : (ℕ → Y) → ℝ` satisfies both Infinite Equity and Finite Anonymity. -/
theorem theorem1 {Y : Set ℝ} (hcard : 4 ≤ Y.encard) :
    ¬ ∃ W : (ℕ → Y) → ℝ, IsIESWF W ∧ IsANSWF W := by
  obtain ⟨f, hf⟩ := exists_strictMono_fin_of_encard 4 hcard
  exact no_swf_ie_an_of_four_elts (f 0).2 (f 1).2 (f 2).2 (f 3).2
    (hf (by decide : (0 : Fin 4) < 1))
    (hf (by decide : (1 : Fin 4) < 2))
    (hf (by decide : (2 : Fin 4) < 3))

/-- **Theorem 1 (`ncard` form, `\label{T1}`)**: If `Y ⊆ ℝ` is infinite or has at least `4`
elements (`¬ Y.Finite ∨ 4 ≤ Y.ncard`), no SWF `W : (ℕ → Y) → ℝ` satisfies Infinite Equity and
Finite Anonymity. -/
theorem theorem1_ncard {Y : Set ℝ} (hcard : ¬ Y.Finite ∨ 4 ≤ Y.ncard) :
    ¬ ∃ W : (ℕ → Y) → ℝ, IsIESWF W ∧ IsANSWF W := by
  apply theorem1
  rcases hcard with hinf | hnc
  · have hinf' : Y.Infinite := hinf
    rw [hinf'.encard_eq]
    exact le_top
  · exact le_trans (by simp) (le_trans (Nat.cast_le.mpr hnc) Y.ncard_le_encard)

/-- **Theorem 1 (equal-step IPD form, `\label{T1}`)**: If `Y ⊆ ℝ` contains four elements
`a < b < c < d` with `b - a = d - c`, no social welfare function `W : (ℕ → Y) → ℝ` satisfies both
Infinite Pigou-Dalton and Finite Anonymity. -/
theorem theorem1_ipd_of_equal_step {Y : Set ℝ} {a b c d : ℝ} (ha : a ∈ Y) (hb : b ∈ Y)
    (hc : c ∈ Y) (hd : d ∈ Y) (hab : a < b) (hbc : b < c) (hcd : c < d) (hstep : b - a = d - c) :
    ¬ ∃ W : (ℕ → Y) → ℝ, IsIPDSWF W ∧ IsANSWF W := by
  rintro ⟨W, hIPD, hAN⟩
  have hdc : 0 < d - c := sub_pos.mpr hcd
  refine no_swf_an_of_four_elts_aux ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ W hAN IsGPDPair
    (fun u v h ↦ (strictPart_swfRel W v u).mp (hIPD v u h))
    (fun r hin hout ↦ ?_) (fun r s hrs hin hout ↦ ?_)
  · rw [t1Alpha_eq]
    refine isGPDPair_parityBlock (t1N r) (t1N_infinite r).nonempty _ _
      (fun n hn ↦ ⟨b - a, by linarith [hdc, hstep], ?_⟩) hout
    rcases hin n hn with ⟨h1, h2, h3, h4⟩
    rw [h1, h2, h3, h4]
    exact ⟨by linarith, hbc, by linarith⟩
  · rw [t1Beta_eq]
    refine isGPDPair_parityBlock (t1BetaSet r s hrs) (t1BetaSet_infinite r s hrs).nonempty _ _
      (fun n hn ↦ ⟨b - a, by linarith [hdc, hstep], ?_⟩) hout
    rcases hin n hn with ⟨h1, h2, h3, h4⟩
    rw [h1, h2, h3, h4]
    exact ⟨by linarith, hbc, by linarith⟩

/-- **Question 1 (`\label{Q1}`)**: Negative answer to Question 1 whenever `4 ≤ Y.encard`: no SWF on
`ℕ → Y` satisfies Finite Anonymity together with either Generalized Equity or Infinite Equity. -/
theorem question1_negative {Y : Set ℝ} (hcard : 4 ≤ Y.encard) :
    (¬ ∃ W : (ℕ → Y) → ℝ, IsGESWF W ∧ IsANSWF W) ∧
      (¬ ∃ W : (ℕ → Y) → ℝ, IsIESWF W ∧ IsANSWF W) :=
  ⟨fun ⟨W, hGE, hAN⟩ ↦ theorem1 hcard ⟨W, hGE.isIE, hAN⟩, theorem1 hcard⟩

/-- Non-vacuous intended-domain witness of Theorem 1 and equal-step IPD impossibility on `[0, 1]`.
-/
theorem theorem1_unitInterval_witness :
    (¬ ∃ W : (ℕ → Set.Icc (0 : ℝ) 1) → ℝ, IsIESWF W ∧ IsANSWF W) ∧
      (¬ ∃ W : (ℕ → Set.Icc (0 : ℝ) 1) → ℝ, IsIPDSWF W ∧ IsANSWF W) :=
  ⟨no_swf_ie_an_of_four_elts (a := (0 : ℝ)) (b := 1 / 3) (c := 2 / 3) (d := 1)
      (by simp) (by norm_num : (1 / 3 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num : (2 / 3 : ℝ) ∈ Set.Icc 0 1) (by simp)
      (by norm_num) (by norm_num) (by norm_num),
    theorem1_ipd_of_equal_step (a := (0 : ℝ)) (b := 1 / 3) (c := 2 / 3) (d := 1)
      (by simp) (by norm_num : (1 / 3 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num : (2 / 3 : ℝ) ∈ Set.Icc 0 1) (by simp)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end TheoremOneAndQuestionOne

end Papers.arxiv_2012_06481
