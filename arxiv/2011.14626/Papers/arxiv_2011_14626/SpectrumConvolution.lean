module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Hegland, Frank de Hoog, "Low rank
   approximation of positive semi-definite symmetric matrices using Gaussian elimination and
   volume sampling", arXiv:2011.14626, https://arxiv.org/abs/2011.14626. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2011_14626.Defs

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Finitely Supported Spectra, Cauchy Convolution, and Dyadic Representation

Section 3 `\ell_0` eigenvalue padding, head/tail splitting, discrete Cauchy convolution of
elementary symmetric sequences, tail-ratio representation, and dyadic piecewise-constant spectrum
convolution (`arXiv:2011.14626v1`, `arXiv:2011.14626`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2011.14626».padZero`, `specHead`, `specTail`, `specEffLen`, `specConcat`,
  `normTail`: Zero-padding of finite spectra into `ℕ →₀ ℝ`, head/tail truncations, effective
  length, spectrum concatenation `[λ, μ]`, and normalized tail `ρ = λ^t / λ_{k+1}`.
* `Papers.«arxiv-2011.14626».esymmSeq`, `esymmTrunc`, `seqConv`, `truncConv`: Elementary symmetric
  map on `ℕ →₀ ℝ` (`esymmSeq_padZero`), its `(k + 2)`-component truncation `f`, and discrete
  Cauchy convolution (`esymmSeq_specConcat`, `esymmTrunc_specConcat`,
  `esymmTrunc_eq_truncConv_head_tail`).
* `Papers.«arxiv-2011.14626».esymmSeq_smul`, `esymmTrunc_smul`: Repaired homogeneity identity
  `f_i(s λ) = s^i f_i(λ)`.
* `Papers.«arxiv-2011.14626».tailRatioGamma`, `esymmSeq_succ_div_eq_tailRatioGamma_mul`: Ratio
  formula `e_{k+1}(λ) / e_k(λ) = γ λ_{k+1}` via head and normalized-tail symmetric polynomials.
* `Papers.«arxiv-2011.14626».dyadicBlockSpec`, `dyadicConcatSpec`, `iterTruncConv`,
  `esymmSeq_dyadicBlockSpec`, `esymmTrunc_dyadicConcatSpec`, `dyadicConcatSpec_one_fourth`:
  Iterated convolution representation of the dyadic piecewise-constant upper spectrum.

## Source correspondence

* `main.tex` (`arXiv:2011.14626v1`), Section 3 (`main.tex:189-208`,
  `main.tex:254-292`, `main.tex:303-315`, Lemma 5, Lemma 6, Proposition 7, Proposition 9 / Eq.
  (10)).

## Formalization Notes

* `main.tex:271-274` (Lemma 6, Scaling Lemma): Under the 0-based convention `f_i(λ) = e_i(λ)` of
  `main.tex:262-263`, `f_i` is homogeneous of degree `i` rather than `i - 1`, satisfying
  `f_i(s λ) = s^i f_i(λ)` (`esymmSeq_smul`, `esymmTrunc_smul`; Proposition 7 at
  `main.tex:280-290` uses degree `i` internally). The printed `s^{i-1}` exponent is refuted by
  `counterexample_scaling_lemma_line273`.
* `main.tex:304-311` (Proposition 9 / Eq. (10)): For `u^l = f(q^l ε_{2^l})`, the binomial upper
  index is the block length `2^l` rather than `2^k`, and `u^l` has `2^l + 1` nonzero components
  `0 ≤ i ≤ 2^l` (`j = 1, …, 2^l + 1` in 1-based indexing) rather than `2^l`
  (`esymmSeq_dyadicBlockSpec`, `esymmTrunc_dyadicConcatSpec`). The two printed formulas are refuted
  by `counterexample_conv1_binom_2pow_k` and `counterexample_conv1_trunc_2pow_l`.
-/

public section

namespace Papers.arxiv_2011_14626

open Matrix BigOperators

/-! ### Zero-padding, head, tail, and concatenation on finitely supported spectra -/

/-- Zero-padding of a finite vector `lam : Fin n → ℝ` into `ℕ →₀ ℝ`. -/
noncomputable def padZero {n : ℕ} (lam : Fin n → ℝ) : ℕ →₀ ℝ :=
  Finsupp.onFinset (Finset.range n) (fun i ↦ if hi : i < n then lam ⟨i, hi⟩ else 0)
    (fun i hi ↦ Finset.mem_range.mpr (by by_contra hge; exact hi (by simp [hge])))

theorem padZero_def {n : ℕ} (lam : Fin n → ℝ) :
    padZero lam = Finsupp.onFinset (Finset.range n) (fun i ↦ if hi : i < n then lam ⟨i, hi⟩ else 0)
      (fun i hi ↦ Finset.mem_range.mpr (by by_contra hge; exact hi (by simp [hge]))) := by rfl

theorem padZero_apply {n : ℕ} (lam : Fin n → ℝ) (i : ℕ) :
    padZero lam i = if hi : i < n then lam ⟨i, hi⟩ else 0 := by rfl

@[simp] theorem padZero_apply_lt {n : ℕ} (lam : Fin n → ℝ) {i : ℕ} (hi : i < n) :
    padZero lam i = lam ⟨i, hi⟩ := by simp [padZero_apply, hi]

@[simp] theorem padZero_apply_ge {n : ℕ} (lam : Fin n → ℝ) {i : ℕ} (hi : n ≤ i) :
    padZero lam i = 0 := by simp [padZero_apply, Nat.not_lt.mpr hi]

@[simp] theorem padZero_smul {n : ℕ} (c : ℝ) (lam : Fin n → ℝ) :
    padZero (c • lam) = c • padZero lam := by
  ext i; by_cases hi : i < n <;> simp [hi, Nat.le_of_not_lt]

/-- Head truncation `λ^h` keeping entries of `lam : ℕ →₀ ℝ` at indices strictly below `k`. -/
noncomputable def specHead (k : ℕ) (lam : ℕ →₀ ℝ) : ℕ →₀ ℝ :=
  Finsupp.onFinset (Finset.range k) (fun i ↦ if i < k then lam i else 0)
    (fun i hi ↦ Finset.mem_range.mpr (by by_contra hge; exact hi (by simp [hge])))

theorem specHead_def (k : ℕ) (lam : ℕ →₀ ℝ) :
    specHead k lam = Finsupp.onFinset (Finset.range k) (fun i ↦ if i < k then lam i else 0)
      (fun i hi ↦ Finset.mem_range.mpr (by by_contra hge; exact hi (by simp [hge]))) := by rfl

@[simp] theorem specHead_apply (k : ℕ) (lam : ℕ →₀ ℝ) (i : ℕ) :
    specHead k lam i = if i < k then lam i else 0 := by rfl

/-- Tail shift `λ^t` of `lam : ℕ →₀ ℝ` starting at 0-based index `k` (`i ↦ lam (k + i)`). -/
noncomputable def specTail (k : ℕ) (lam : ℕ →₀ ℝ) : ℕ →₀ ℝ :=
  Finsupp.onFinset (lam.support.image (· - k)) (fun i ↦ lam (k + i))
    (fun i hi ↦ Finset.mem_image.mpr ⟨k + i, Finsupp.mem_support_iff.mpr hi, by omega⟩)

theorem specTail_def (k : ℕ) (lam : ℕ →₀ ℝ) :
    specTail k lam = Finsupp.onFinset (lam.support.image (· - k)) (fun i ↦ lam (k + i))
      (fun i hi ↦ Finset.mem_image.mpr ⟨k + i, Finsupp.mem_support_iff.mpr hi, by omega⟩) := by rfl

@[simp] theorem specTail_apply (k : ℕ) (lam : ℕ →₀ ℝ) (i : ℕ) :
    specTail k lam i = lam (k + i) := by rfl

@[simp] theorem specTail_smul (k : ℕ) (c : ℝ) (lam : ℕ →₀ ℝ) :
    specTail k (c • lam) = c • specTail k lam := by ext i; simp

/-- Effective finite length of `lam : ℕ →₀ ℝ` (`0` on `0`, and `m + 1` for largest nonzero `m`). -/
def specEffLen (lam : ℕ →₀ ℝ) : ℕ := lam.support.sup Nat.succ

theorem specEffLen_def (lam : ℕ →₀ ℝ) : specEffLen lam = lam.support.sup Nat.succ := by rfl

@[simp] theorem specEffLen_zero : specEffLen 0 = 0 := by simp [specEffLen]

/-- Every entry of `lam` at or beyond `specEffLen lam` vanishes. -/
theorem apply_eq_zero_of_specEffLen_le (lam : ℕ →₀ ℝ) {i : ℕ} (hi : specEffLen lam ≤ i) :
    lam i = 0 := by
  by_contra hne
  have hle : i + 1 ≤ specEffLen lam :=
    Finset.le_sup (f := Nat.succ) (Finsupp.mem_support_iff.mpr hne)
  omega

/-- Upper-bound characterization of `specEffLen lam`. -/
theorem specEffLen_le_iff (lam : ℕ →₀ ℝ) (m : ℕ) :
    specEffLen lam ≤ m ↔ ∀ i, m ≤ i → lam i = 0 := by
  refine ⟨fun hm i hi ↦ apply_eq_zero_of_specEffLen_le lam (hm.trans hi), fun hzero ↦ ?_⟩
  refine Finset.sup_le fun i hi ↦ ?_
  by_contra hgt
  exact (Finsupp.mem_support_iff.mp hi) (hzero i (by omega))

/-- Exact value of `specEffLen lam` when `lam` vanishes from `m` onward and `m = 0` or
`lam (m - 1) ≠ 0`. -/
theorem specEffLen_eq_of_last {lam : ℕ →₀ ℝ} {m : ℕ} (hge : ∀ i, m ≤ i → lam i = 0)
    (hlast : m = 0 ∨ lam (m - 1) ≠ 0) : specEffLen lam = m := by
  refine le_antisymm ((specEffLen_le_iff lam m).mpr hge) ?_
  rcases hlast with rfl | hne
  · exact Nat.zero_le _
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Nat.zero_le _
    · have hsup : (m - 1) + 1 ≤ specEffLen lam :=
        Finset.le_sup (f := Nat.succ) (Finsupp.mem_support_iff.mpr hne)
      omega

/-- Spectrum concatenation `[λ, μ]` placing `mu` immediately after `specEffLen lam`. -/
noncomputable def specConcat (lam mu : ℕ →₀ ℝ) : ℕ →₀ ℝ :=
  Finsupp.onFinset (Finset.range (specEffLen lam) ∪ mu.support.image (specEffLen lam + ·))
    (fun i ↦ if i < specEffLen lam then lam i else mu (i - specEffLen lam))
    (fun i hi ↦ if hlt : i < specEffLen lam then
      Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
    else Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨i - specEffLen lam, Finsupp.mem_support_iff.mpr fun hz ↦ hi (by simp [hlt, hz]), by omega⟩))

theorem specConcat_def (lam mu : ℕ →₀ ℝ) :
    specConcat lam mu =
      Finsupp.onFinset (Finset.range (specEffLen lam) ∪ mu.support.image (specEffLen lam + ·))
        (fun i ↦ if i < specEffLen lam then lam i else mu (i - specEffLen lam))
        (fun i hi ↦ if hlt : i < specEffLen lam then
          Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
        else Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i - specEffLen lam,
          Finsupp.mem_support_iff.mpr fun hz ↦ hi (by simp [hlt, hz]), by omega⟩)) := by rfl

@[simp] theorem specConcat_apply (lam mu : ℕ →₀ ℝ) (i : ℕ) :
    specConcat lam mu i = if i < specEffLen lam then lam i else mu (i - specEffLen lam) := by rfl

/-- Concatenation of `padZero lam` and `padZero mu` agrees with `padZero (Fin.append lam mu)`
whenever `n = 0` or the last entry of `lam` is nonzero. -/
theorem specConcat_padZero {n m : ℕ} (lam : Fin n → ℝ) (mu : Fin m → ℝ)
    (hlast : ∀ hn : 0 < n, lam ⟨n - 1, by omega⟩ ≠ 0) :
    specConcat (padZero lam) (padZero mu) = padZero (Fin.append lam mu) := by
  have hlen : specEffLen (padZero lam) = n := by
    refine specEffLen_eq_of_last (fun i hi ↦ padZero_apply_ge lam hi) ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl rfl
    · exact Or.inr (by rw [padZero_apply_lt lam (by omega)]; exact hlast hn)
  ext i; rw [specConcat_apply, hlen]
  by_cases hin : i < n
  · simp only [hin, ↓reduceIte]
    have hinm : i < n + m := by omega
    rw [padZero_apply_lt lam hin, padZero_apply_lt (Fin.append lam mu) hinm]
    have heq : (⟨i, hinm⟩ : Fin (n + m)) = Fin.castAdd m ⟨i, hin⟩ := by ext; rfl
    rw [heq, Fin.append_left]
  · simp only [hin, ↓reduceIte]
    by_cases him : i < n + m
    · have hsub : i - n < m := by omega
      rw [padZero_apply_lt mu hsub, padZero_apply_lt (Fin.append lam mu) him]
      have heq : (⟨i, him⟩ : Fin (n + m)) = Fin.natAdd n ⟨i - n, hsub⟩ := by ext; simp; omega
      rw [heq, Fin.append_right]
    · rw [padZero_apply_ge mu (by omega), padZero_apply_ge (Fin.append lam mu) (by omega)]

/-- Concatenation of `padZero lam` and `padZero mu` for a strictly positive vector `lam`. -/
theorem specConcat_padZero_of_pos {n m : ℕ} {lam : Fin n → ℝ} (hpos : ∀ i, 0 < lam i)
    (mu : Fin m → ℝ) :
    specConcat (padZero lam) (padZero mu) = padZero (Fin.append lam mu) :=
  specConcat_padZero lam mu fun _ ↦ (hpos _).ne'

/-- Reassembling `lam` as `specConcat (specHead k lam) (specTail k lam)` when `k = 0` or
`lam (k - 1) ≠ 0`. -/
theorem specConcat_head_tail {k : ℕ} {lam : ℕ →₀ ℝ} (hlast : k = 0 ∨ lam (k - 1) ≠ 0) :
    specConcat (specHead k lam) (specTail k lam) = lam := by
  have hlen : specEffLen (specHead k lam) = k := by
    refine specEffLen_eq_of_last (fun i hi ↦ by simp [Nat.not_lt.mpr hi]) ?_
    rcases hlast with rfl | hne
    · exact Or.inl rfl
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact Or.inl rfl
      · exact Or.inr (by simpa [show k - 1 < k by omega] using hne)
  ext i; rw [specConcat_apply, hlen]
  by_cases hik : i < k <;> simp [hik, show ¬ i < k → k + (i - k) = i by omega]

/-- Reassembling `lam` as `[λ^h, λ^t]` when `lam` is nonincreasing on `[0, k]` and `0 < lam k`. -/
theorem specConcat_head_tail_of_antitone_pos {k : ℕ} {lam : ℕ →₀ ℝ}
    (hant : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ k → lam j ≤ lam i) (hpos : 0 < lam k) :
    specConcat (specHead k lam) (specTail k lam) = lam := by
  refine specConcat_head_tail ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Or.inl rfl
  · exact Or.inr (by linarith [hant (show k - 1 ≤ k by omega) le_rfl])

/-- Normalized tail spectrum `ρ = λ^t / λ_{k+1}` (`(lam k)⁻¹ • specTail k lam`). -/
noncomputable def normTail (k : ℕ) (lam : ℕ →₀ ℝ) : ℕ →₀ ℝ := (lam k)⁻¹ • specTail k lam

theorem normTail_def (k : ℕ) (lam : ℕ →₀ ℝ) :
    normTail k lam = (lam k)⁻¹ • specTail k lam := by rfl

@[simp] theorem normTail_apply (k : ℕ) (lam : ℕ →₀ ℝ) (i : ℕ) :
    normTail k lam i = (lam k)⁻¹ * lam (k + i) := by simp [normTail_def]

/-- Rescaling `normTail k lam` by `lam k ≠ 0` recovers `specTail k lam`. -/
theorem smul_normTail {k : ℕ} {lam : ℕ →₀ ℝ} (h : lam k ≠ 0) :
    lam k • normTail k lam = specTail k lam := by
  rw [normTail_def, smul_smul, mul_inv_cancel₀ h, one_smul]

/-! ### Elementary symmetric map and discrete Cauchy convolution -/

/-- Degree-`i` elementary symmetric polynomial `e_i(λ)` of `lam : ℕ →₀ ℝ`. -/
noncomputable def esymmSeq (i : ℕ) (lam : ℕ →₀ ℝ) : ℝ := (lam.support.val.map lam).esymm i

theorem esymmSeq_def (i : ℕ) (lam : ℕ →₀ ℝ) :
    esymmSeq i lam = (lam.support.val.map lam).esymm i := by rfl

@[simp] theorem esymmSeq_zero (lam : ℕ →₀ ℝ) : esymmSeq 0 lam = 1 := by simp [esymmSeq_def]

@[simp] theorem esymmSeq_zero_right {i : ℕ} (hi : 1 ≤ i) : esymmSeq i 0 = 0 :=
  Multiset.esymm_of_card_lt (by simp; omega)

private theorem support_subset_range_of_ge {lam : ℕ →₀ ℝ} {m : ℕ}
    (h : ∀ j, m ≤ j → lam j = 0) : lam.support ⊆ Finset.range m := fun j hj ↦
  Finset.mem_range.mpr (by
    by_contra hge
    exact (Finsupp.mem_support_iff.mp hj) (h j (Nat.le_of_not_lt hge)))

private theorem esymm_add_of_forall_eq_zero {z : Multiset ℝ} (hz : ∀ x ∈ z, x = 0)
    (s : Multiset ℝ) (i : ℕ) : (z + s).esymm i = s.esymm i := by
  induction z using Multiset.induction_on with
  | empty => simp
  | cons a z ih =>
    obtain rfl : a = 0 := hz a (Multiset.mem_cons_self a z)
    rw [Multiset.cons_add]
    rcases i with _ | n
    · simp
    · rw [Multiset.esymm_cons_zero]
      exact ih fun x hx ↦ hz x (Multiset.mem_cons_of_mem hx)

private theorem esymmSeq_eq_esymm_finset {lam : ℕ →₀ ℝ} (S : Finset ℕ)
    (hS : lam.support ⊆ S) (i : ℕ) : esymmSeq i lam = (S.val.map lam).esymm i := by
  have hunion : S \ lam.support ∪ lam.support = S := Finset.sdiff_union_of_subset hS
  have hval : S.val = (S \ lam.support).val + lam.support.val := by
    conv_lhs => rw [← hunion]
    rw [← Finset.disjUnion_eq_union _ _ disjoint_sdiff_self_left, Finset.disjUnion_val]
  rw [hval, Multiset.map_add, esymm_add_of_forall_eq_zero, esymmSeq_def]
  intro x hx
  rcases Multiset.mem_map.mp hx with ⟨j, hj, rfl⟩
  exact Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hj).2

/-- Elementary symmetric polynomials of `padZero v` agree with `esymmVec i v` for every finite
vector `v : Fin n → ℝ` (including vectors with zero entries) and every degree `i : ℕ`. -/
theorem esymmSeq_padZero {n : ℕ} (i : ℕ) (v : Fin n → ℝ) :
    esymmSeq i (padZero v) = esymmVec i v := by
  have hsub := support_subset_range_of_ge (m := n) fun j hj ↦ padZero_apply_ge v hj
  rw [esymmSeq_eq_esymm_finset (Finset.range n) hsub i, esymmVec_def]
  have hrange : Finset.range n = (Finset.univ : Finset (Fin n)).map ⟨Fin.val, Fin.val_injective⟩ :=
    by ext j; simp [Fin.exists_iff]
  rw [hrange, Finset.map_val, Multiset.map_map]
  exact congr_arg (fun m ↦ Multiset.esymm m i) (Multiset.map_congr rfl fun j _ ↦ by simp)

/-- Elementary symmetric polynomials of `specHead k lam` vanish in all degrees strictly above
`k`. -/
theorem esymmSeq_specHead_of_gt {k m : ℕ} (hkm : k < m) (lam : ℕ →₀ ℝ) :
    esymmSeq m (specHead k lam) = 0 := by
  have hsub := support_subset_range_of_ge (lam := specHead k lam) (m := k)
    fun j hj ↦ by simp [Nat.not_lt.mpr hj]
  have hcard : (specHead k lam).support.card ≤ k := (Finset.card_le_card hsub).trans (by simp)
  exact Multiset.esymm_of_card_lt (by simpa [esymmSeq_def] using hcard.trans_lt hkm)

/-- The `(k + 1)`-st elementary symmetric polynomial of `specHead k lam` vanishes. -/
@[simp] theorem esymmSeq_succ_specHead (k : ℕ) (lam : ℕ →₀ ℝ) :
    esymmSeq (k + 1) (specHead k lam) = 0 :=
  esymmSeq_specHead_of_gt (Nat.lt_succ_self k) lam

/-- Truncated `(k + 2)`-component elementary symmetric map `f : (ℕ →₀ ℝ) → (Fin (k + 2) → ℝ)`. -/
noncomputable def esymmTrunc (k : ℕ) (lam : ℕ →₀ ℝ) : Fin (k + 2) → ℝ := fun i ↦ esymmSeq i lam

theorem esymmTrunc_def (k : ℕ) (lam : ℕ →₀ ℝ) :
    esymmTrunc k lam = fun i : Fin (k + 2) ↦ esymmSeq i lam := by rfl

@[simp] theorem esymmTrunc_apply (k : ℕ) (lam : ℕ →₀ ℝ) (i : Fin (k + 2)) :
    esymmTrunc k lam i = esymmSeq i lam := by rfl

/-- Discrete Cauchy convolution `(u * v)_m = ∑_{i + j = m} u_i v_j` on `ℕ → ℝ`. -/
def seqConv (u v : ℕ → ℝ) : ℕ → ℝ := fun m ↦ ∑ ij ∈ Finset.antidiagonal m, u ij.1 * v ij.2

theorem seqConv_def (u v : ℕ → ℝ) :
    seqConv u v = fun m ↦ ∑ ij ∈ Finset.antidiagonal m, u ij.1 * v ij.2 := by rfl

@[simp] theorem seqConv_apply (u v : ℕ → ℝ) (m : ℕ) :
    seqConv u v m = ∑ ij ∈ Finset.antidiagonal m, u ij.1 * v ij.2 := by rfl

private theorem seqConv_apply_eq_sum_range (u v : ℕ → ℝ) (m : ℕ) :
    seqConv u v m = ∑ i ∈ Finset.range (m + 1), u (m - i) * v i := by
  rw [seqConv_apply, Finset.Nat.antidiagonal_eq_map', Finset.sum_map]; rfl

private theorem mk_seqConv (u v : ℕ → ℝ) :
    PowerSeries.mk (seqConv u v) = PowerSeries.mk u * PowerSeries.mk v := by
  ext m; simp [PowerSeries.coeff_mul]

/-- Discrete Cauchy convolution on `ℕ → ℝ` is commutative. -/
theorem seqConv_comm (u v : ℕ → ℝ) : seqConv u v = seqConv v u := by
  ext m
  have h := congr_arg (PowerSeries.coeff m) (mul_comm (PowerSeries.mk u) (PowerSeries.mk v))
  simpa [← mk_seqConv] using h

/-- Discrete Cauchy convolution on `ℕ → ℝ` is associative. -/
theorem seqConv_assoc (u v w : ℕ → ℝ) :
    seqConv (seqConv u v) w = seqConv u (seqConv v w) := by
  ext m
  have h := congr_arg (PowerSeries.coeff m)
    (mul_assoc (PowerSeries.mk u) (PowerSeries.mk v) (PowerSeries.mk w))
  simpa [← mk_seqConv] using h

/-- Truncated discrete Cauchy convolution on `Fin m → ℝ`. -/
def truncConv {m : ℕ} (u v : Fin m → ℝ) : Fin m → ℝ :=
  fun r ↦ ∑ ij ∈ Finset.antidiagonal (r : ℕ),
    if h : ij.1 < m ∧ ij.2 < m then u ⟨ij.1, h.1⟩ * v ⟨ij.2, h.2⟩ else 0

theorem truncConv_def {m : ℕ} (u v : Fin m → ℝ) :
    truncConv u v = fun r : Fin m ↦ ∑ ij ∈ Finset.antidiagonal (r : ℕ),
      if h : ij.1 < m ∧ ij.2 < m then u ⟨ij.1, h.1⟩ * v ⟨ij.2, h.2⟩ else 0 := by rfl

@[simp] theorem truncConv_apply {m : ℕ} (u v : Fin m → ℝ) (r : Fin m) :
    truncConv u v r = ∑ ij ∈ Finset.antidiagonal (r : ℕ),
      if h : ij.1 < m ∧ ij.2 < m then u ⟨ij.1, h.1⟩ * v ⟨ij.2, h.2⟩ else 0 := by rfl

/-- Restriction from `ℕ → ℝ` to `Fin m → ℝ` intertwines `seqConv` and `truncConv`. -/
theorem trunc_seqConv {m : ℕ} (u v : ℕ → ℝ) :
    (fun r : Fin m ↦ seqConv u v r) =
      truncConv (fun r : Fin m ↦ u r) (fun r : Fin m ↦ v r) := by
  ext r; simp only [seqConv_apply, truncConv_apply]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  have hlt : ij.1 < m ∧ ij.2 < m := ⟨by omega, by omega⟩
  simp [hlt]

/-- Truncated discrete Cauchy convolution on `Fin m → ℝ` is commutative. -/
theorem truncConv_comm {m : ℕ} (u v : Fin m → ℝ) : truncConv u v = truncConv v u := by
  let u' : ℕ → ℝ := fun i ↦ if hi : i < m then u ⟨i, hi⟩ else 0
  let v' : ℕ → ℝ := fun i ↦ if hi : i < m then v ⟨i, hi⟩ else 0
  have hu : (fun r : Fin m ↦ u' r) = u := by ext r; simp [u']
  have hv : (fun r : Fin m ↦ v' r) = v := by ext r; simp [v']
  rw [← hu, ← hv, ← trunc_seqConv, seqConv_comm, trunc_seqConv]

/-- Truncated discrete Cauchy convolution on `Fin m → ℝ` is associative. -/
theorem truncConv_assoc {m : ℕ} (u v w : Fin m → ℝ) :
    truncConv (truncConv u v) w = truncConv u (truncConv v w) := by
  let u' : ℕ → ℝ := fun i ↦ if hi : i < m then u ⟨i, hi⟩ else 0
  let v' : ℕ → ℝ := fun i ↦ if hi : i < m then v ⟨i, hi⟩ else 0
  let w' : ℕ → ℝ := fun i ↦ if hi : i < m then w ⟨i, hi⟩ else 0
  have hu : (fun r : Fin m ↦ u' r) = u := by ext r; simp [u']
  have hv : (fun r : Fin m ↦ v' r) = v := by ext r; simp [v']
  have hw : (fun r : Fin m ↦ w' r) = w := by ext r; simp [w']
  rw [← hu, ← hv, ← hw, ← trunc_seqConv, ← trunc_seqConv, seqConv_assoc, trunc_seqConv,
    trunc_seqConv]

private theorem multiset_map_range_add (a b : ℕ) (g : ℕ → ℝ) :
    (Finset.range (a + b)).val.map g =
      (Finset.range a).val.map g + (Finset.range b).val.map (fun j ↦ g (a + j)) := by
  have hdisj : Disjoint (Finset.range a) ((Finset.range b).map (addLeftEmbedding a)) := by
    rw [Finset.disjoint_left]
    intro x hx hmap
    rcases Finset.mem_map.mp hmap with ⟨y, _, rfl⟩
    simp only [Finset.mem_range, addLeftEmbedding_apply] at hx; omega
  rw [Finset.range_add_eq_union, ← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val,
    Multiset.map_add, Finset.map_val, Multiset.map_map]; rfl

private theorem sum_antidiagonal_eq_sum_range (g : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ ij ∈ Finset.antidiagonal n, g ij.1 ij.2 = ∑ i ∈ Finset.range (n + 1), g (n - i) i := by
  rw [Finset.Nat.antidiagonal_eq_map', Finset.sum_map]; rfl

private theorem multiset_esymm_add (s t : Multiset ℝ) (r : ℕ) :
    (s + t).esymm r = ∑ ij ∈ Finset.antidiagonal r, s.esymm ij.1 * t.esymm ij.2 := by
  induction s using Multiset.induction_on generalizing r with
  | empty =>
    rw [zero_add]
    symm
    rw [Finset.sum_eq_single (0, r)]
    · simp
    · intro ij hij hne
      rw [Finset.mem_antidiagonal] at hij
      have hij1 : 0 < ij.1 := by
        by_contra hle
        have h0 : ij.1 = 0 := by omega
        exact hne (Prod.ext h0 (by omega))
      rw [Multiset.esymm_of_card_lt (by simpa using hij1), zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_antidiagonal.mpr (zero_add r)))
  | cons a s ih =>
    cases r with
    | zero => simp
    | succ m =>
      rw [Multiset.cons_add, Multiset.esymm_cons, ih m, ih (m + 1)]
      conv_rhs =>
        rw [sum_antidiagonal_eq_sum_range (fun x y ↦ (a ::ₘ s).esymm x * t.esymm y) (m + 1),
          Finset.sum_range_succ, Nat.sub_self, Multiset.esymm_zero, one_mul]
      have hsplit : ∑ i ∈ Finset.range (m + 1), (a ::ₘ s).esymm (m + 1 - i) * t.esymm i =
          (∑ i ∈ Finset.range (m + 1), a * (s.esymm (m - i) * t.esymm i)) +
            ∑ i ∈ Finset.range (m + 1), s.esymm (m + 1 - i) * t.esymm i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show m + 1 - i = (m - i) + 1 by omega, Multiset.esymm_cons]
        ring
      rw [hsplit, ← Finset.mul_sum, add_assoc]
      have h1 : ∑ i ∈ Finset.range (m + 1), s.esymm (m - i) * t.esymm i =
          ∑ ij ∈ Finset.antidiagonal m, s.esymm ij.1 * t.esymm ij.2 :=
        (sum_antidiagonal_eq_sum_range (fun x y ↦ s.esymm x * t.esymm y) m).symm
      have h2 : (∑ i ∈ Finset.range (m + 1), s.esymm (m + 1 - i) * t.esymm i) +
            t.esymm (m + 1) =
          ∑ ij ∈ Finset.antidiagonal (m + 1), s.esymm ij.1 * t.esymm ij.2 := by
        conv_rhs =>
          rw [sum_antidiagonal_eq_sum_range (fun x y ↦ s.esymm x * t.esymm y) (m + 1),
            Finset.sum_range_succ, Nat.sub_self, Multiset.esymm_zero, one_mul]
      rw [h1, h2]
      ring

/-- Convolution identity `e(specConcat λ μ) = e(λ) * e(μ)` for all `lam mu : ℕ →₀ ℝ`. -/
theorem esymmSeq_specConcat (lam mu : ℕ →₀ ℝ) :
    (fun i ↦ esymmSeq i (specConcat lam mu)) =
      seqConv (fun i ↦ esymmSeq i lam) (fun i ↦ esymmSeq i mu) := by
  let a := specEffLen lam
  let b := specEffLen mu
  have hlam := support_subset_range_of_ge (m := a) fun j hj ↦ apply_eq_zero_of_specEffLen_le lam hj
  have hmu := support_subset_range_of_ge (m := b) fun j hj ↦ apply_eq_zero_of_specEffLen_le mu hj
  have hcat := support_subset_range_of_ge (lam := specConcat lam mu) (m := a + b) fun j hj ↦ by
    simp only [specConcat_apply, a, show ¬ j < a by omega, ↓reduceIte]
    exact apply_eq_zero_of_specEffLen_le mu (by omega)
  ext r
  rw [seqConv_apply, esymmSeq_eq_esymm_finset (Finset.range (a + b)) hcat r,
    multiset_map_range_add]
  have hleft : (Finset.range a).val.map (specConcat lam mu) = (Finset.range a).val.map lam :=
    Multiset.map_congr rfl fun j hj ↦ by simp [specConcat_apply, a, Finset.mem_range.mp hj]
  have hright : (Finset.range b).val.map (fun j ↦ specConcat lam mu (a + j)) =
      (Finset.range b).val.map mu :=
    Multiset.map_congr rfl fun j _ ↦ by simp [specConcat_apply, a, show ¬ a + j < a by omega]
  rw [hleft, hright, multiset_esymm_add]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [esymmSeq_eq_esymm_finset (Finset.range a) hlam ij.1,
    esymmSeq_eq_esymm_finset (Finset.range b) hmu ij.2]

/-- Truncated convolution identity `f([λ, μ]) = f(λ) * f(μ)` for all `k : ℕ` and
`lam mu : ℕ →₀ ℝ`. -/
theorem esymmTrunc_specConcat (k : ℕ) (lam mu : ℕ →₀ ℝ) :
    esymmTrunc k (specConcat lam mu) = truncConv (esymmTrunc k lam) (esymmTrunc k mu) := by
  have h := congr_arg (fun g : ℕ → ℝ ↦ fun r : Fin (k + 2) ↦ g r) (esymmSeq_specConcat lam mu)
  exact h.trans (trunc_seqConv (m := k + 2) (fun i ↦ esymmSeq i lam) (fun i ↦ esymmSeq i mu))

/-- Unconditional head-tail convolution factorization `e(λ) = e(λ^t) * e(λ^h)` for every `k : ℕ`
and `lam : ℕ →₀ ℝ`. -/
theorem esymmSeq_eq_seqConv_head_tail (k : ℕ) (lam : ℕ →₀ ℝ) :
    (fun i ↦ esymmSeq i lam) =
      seqConv (fun i ↦ esymmSeq i (specTail k lam)) (fun i ↦ esymmSeq i (specHead k lam)) := by
  let b := specEffLen (specTail k lam)
  have hhead := support_subset_range_of_ge (lam := specHead k lam) (m := k)
    fun j hj ↦ by simp [Nat.not_lt.mpr hj]
  have htail := support_subset_range_of_ge (lam := specTail k lam) (m := b)
    fun j hj ↦ apply_eq_zero_of_specEffLen_le (specTail k lam) hj
  have hlam := support_subset_range_of_ge (lam := lam) (m := k + b) fun j hj ↦ by
    have hz : specTail k lam (j - k) = 0 :=
      apply_eq_zero_of_specEffLen_le (specTail k lam) (by omega)
    simpa [specTail_apply, show k + (j - k) = j by omega] using hz
  rw [seqConv_comm]; ext r
  rw [seqConv_apply, esymmSeq_eq_esymm_finset (Finset.range (k + b)) hlam r,
    multiset_map_range_add]
  have hleft : (Finset.range k).val.map lam = (Finset.range k).val.map (specHead k lam) :=
    Multiset.map_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
  have hright : (Finset.range b).val.map (fun j ↦ lam (k + j)) =
      (Finset.range b).val.map (specTail k lam) := rfl
  rw [hleft, hright, multiset_esymm_add]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [esymmSeq_eq_esymm_finset (Finset.range k) hhead ij.1,
    esymmSeq_eq_esymm_finset (Finset.range b) htail ij.2]

/-- Truncated head-tail convolution factorization `f(λ) = f(λ^t) * f(λ^h)` for every `k : ℕ` and
`lam : ℕ →₀ ℝ`. -/
theorem esymmTrunc_eq_truncConv_head_tail (k : ℕ) (lam : ℕ →₀ ℝ) :
    esymmTrunc k lam =
      truncConv (esymmTrunc k (specTail k lam)) (esymmTrunc k (specHead k lam)) := by
  have h := congr_arg (fun g : ℕ → ℝ ↦ fun r : Fin (k + 2) ↦ g r)
    (esymmSeq_eq_seqConv_head_tail k lam)
  exact h.trans (trunc_seqConv (m := k + 2) _ _)

/-! ### Repaired scaling homogeneity and counterexample -/

/-- Degree-`i` homogeneity of `esymmSeq`: `esymmSeq i (s • lam) = s ^ i * esymmSeq i lam`. -/
@[simp] theorem esymmSeq_smul (i : ℕ) (s : ℝ) (lam : ℕ →₀ ℝ) :
    esymmSeq i (s • lam) = s ^ i * esymmSeq i lam := by
  rw [esymmSeq_eq_esymm_finset lam.support Finsupp.support_smul i, esymmSeq_def,
    Finset.esymm_map_val, Finset.esymm_map_val, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t ht ↦ by
    simp [Finset.prod_mul_distrib, (Finset.mem_powersetCard.mp ht).2]

/-- Degree-`i` homogeneity of `esymmTrunc`: `f_i(s λ) = s^i f_i(λ)` for all `i : Fin (k + 2)`. -/
theorem esymmTrunc_smul (k : ℕ) (s : ℝ) (lam : ℕ →₀ ℝ) (i : Fin (k + 2)) :
    esymmTrunc k (s • lam) i = s ^ (i : ℕ) * esymmTrunc k lam i := esymmSeq_smul i s lam

/-- Genuine-carrier counterexample refuting the exponent `s^{i-1}` in the printed scaling formula
under 0-based indexing `f_i(λ) = e_i(λ)`: for `λ = padZero ![2, 1]`, `k = 1`, `s = 3`, and
`i = 1`, `f_1(3 λ) = 9` whereas `3^{1-1} f_1(λ) = 3`. -/
theorem counterexample_scaling_lemma_line273 :
    esymmTrunc 1 ((3 : ℝ) • padZero ![(2 : ℝ), 1]) 1 = 9 ∧
      (3 : ℝ) ^ ((1 : ℕ) - 1) * esymmTrunc 1 (padZero ![(2 : ℝ), 1]) 1 = 3 ∧
      esymmTrunc 1 ((3 : ℝ) • padZero ![(2 : ℝ), 1]) 1 ≠
        (3 : ℝ) ^ ((1 : ℕ) - 1) * esymmTrunc 1 (padZero ![(2 : ℝ), 1]) 1 := by
  have he1 : esymmSeq 1 (padZero ![(2 : ℝ), 1]) = 3 := by
    rw [esymmSeq_padZero, esymmVec_one, Fin.sum_univ_two]; norm_num
  have hlhs : esymmTrunc 1 ((3 : ℝ) • padZero ![(2 : ℝ), 1]) 1 = 9 := by
    rw [esymmTrunc_smul, esymmTrunc_apply]; norm_num [he1]
  have hrhs : (3 : ℝ) ^ ((1 : ℕ) - 1) * esymmTrunc 1 (padZero ![(2 : ℝ), 1]) 1 = 3 := by
    rw [esymmTrunc_apply]; norm_num [he1]
  exact ⟨hlhs, hrhs, by linarith⟩

/-! ### Tail-ratio representation for consecutive elementary symmetric polynomials -/

/-- Dimensionless tail-ratio factor `γ` relating `e_{k+1}(λ) / e_k(λ)` to `λ_{k+1}` (`lam k`) via
`u^h = f(λ^h)` and `w = f(ρ)`. -/
noncomputable def tailRatioGamma (k : ℕ) (lam : ℕ →₀ ℝ) : ℝ :=
  (∑ i ∈ Finset.range (k + 1),
      (lam k) ^ (k - i) * esymmSeq (k + 1 - i) (normTail k lam) * esymmSeq i (specHead k lam)) /
    (∑ i ∈ Finset.range (k + 1),
      (lam k) ^ (k - i) * esymmSeq (k - i) (normTail k lam) * esymmSeq i (specHead k lam))

theorem tailRatioGamma_def (k : ℕ) (lam : ℕ →₀ ℝ) :
    tailRatioGamma k lam =
      (∑ i ∈ Finset.range (k + 1),
          (lam k) ^ (k - i) * esymmSeq (k + 1 - i) (normTail k lam) *
            esymmSeq i (specHead k lam)) /
        (∑ i ∈ Finset.range (k + 1),
          (lam k) ^ (k - i) * esymmSeq (k - i) (normTail k lam) *
            esymmSeq i (specHead k lam)) := by rfl

/-- Reformulation of `tailRatioGamma k lam` directly in terms of `esymmTrunc k (specHead k lam)`
and `esymmTrunc k (normTail k lam)`. -/
theorem tailRatioGamma_eq_esymmTrunc (k : ℕ) (lam : ℕ →₀ ℝ) :
    tailRatioGamma k lam =
      (∑ i : Fin (k + 1),
          (lam k) ^ (k - (i : ℕ)) * esymmTrunc k (normTail k lam) ⟨k + 1 - (i : ℕ), by omega⟩ *
            esymmTrunc k (specHead k lam) ⟨(i : ℕ), by omega⟩) /
        (∑ i : Fin (k + 1),
          (lam k) ^ (k - (i : ℕ)) * esymmTrunc k (normTail k lam) ⟨k - (i : ℕ), by omega⟩ *
            esymmTrunc k (specHead k lam) ⟨(i : ℕ), by omega⟩) := by
  rw [tailRatioGamma_def, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp only [esymmTrunc_apply]

/-- When `lam k ≠ 0`, the denominator of `tailRatioGamma k lam` equals `esymmSeq k lam`. -/
theorem tailRatioGamma_denom_eq_esymmSeq {k : ℕ} {lam : ℕ →₀ ℝ} (hlam_k : lam k ≠ 0) :
    (∑ i ∈ Finset.range (k + 1),
        (lam k) ^ (k - i) * esymmSeq (k - i) (normTail k lam) * esymmSeq i (specHead k lam)) =
      esymmSeq k lam := by
  have hconv := congr_fun (esymmSeq_eq_seqConv_head_tail k lam) k
  rw [hconv, seqConv_apply_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← esymmSeq_smul, smul_normTail hlam_k]

/-- Under `lam k ≠ 0` and `esymmSeq k lam ≠ 0`, the denominator of `tailRatioGamma k lam` is
nonzero. -/
theorem tailRatioGamma_denom_ne_zero {k : ℕ} {lam : ℕ →₀ ℝ} (hlam_k : lam k ≠ 0)
    (hek : esymmSeq k lam ≠ 0) :
    (∑ i ∈ Finset.range (k + 1),
        (lam k) ^ (k - i) * esymmSeq (k - i) (normTail k lam) * esymmSeq i (specHead k lam)) ≠
      0 := by rwa [tailRatioGamma_denom_eq_esymmSeq hlam_k]

/-- When `lam k ≠ 0`, multiplying the numerator of `tailRatioGamma k lam` by `lam k` recovers
`esymmSeq (k + 1) lam`. -/
theorem tailRatioGamma_numer_mul_eq_esymmSeq_succ {k : ℕ} {lam : ℕ →₀ ℝ} (hlam_k : lam k ≠ 0) :
    (∑ i ∈ Finset.range (k + 1),
        (lam k) ^ (k - i) * esymmSeq (k + 1 - i) (normTail k lam) *
          esymmSeq i (specHead k lam)) * lam k =
      esymmSeq (k + 1) lam := by
  have hconv : esymmSeq (k + 1) lam = ∑ i ∈ Finset.range (k + 1),
      esymmSeq (k + 1 - i) (specTail k lam) * esymmSeq i (specHead k lam) := by
    rw [congr_fun (esymmSeq_eq_seqConv_head_tail k lam) (k + 1), seqConv_apply_eq_sum_range,
      Finset.sum_range_succ, esymmSeq_succ_specHead, mul_zero, add_zero]
  rw [hconv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : (lam k) ^ (k - i) * lam k = (lam k) ^ (k + 1 - i) := by
    rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]
  calc (lam k) ^ (k - i) * esymmSeq (k + 1 - i) (normTail k lam) *
        esymmSeq i (specHead k lam) * lam k
      = ((lam k) ^ (k - i) * lam k) * esymmSeq (k + 1 - i) (normTail k lam) *
          esymmSeq i (specHead k lam) := by ring
    _ = esymmSeq (k + 1 - i) (specTail k lam) * esymmSeq i (specHead k lam) := by
        rw [hpow, ← esymmSeq_smul, smul_normTail hlam_k]

/-- Consecutive elementary symmetric ratio formula `e_{k+1}(λ) / e_k(λ) = γ λ_{k+1}` in terms of
`tailRatioGamma k lam` and `lam k`. -/
theorem esymmSeq_succ_div_eq_tailRatioGamma_mul {k : ℕ} {lam : ℕ →₀ ℝ} (hlam_k : lam k ≠ 0)
    (hek : esymmSeq k lam ≠ 0) :
    esymmSeq (k + 1) lam / esymmSeq k lam = tailRatioGamma k lam * lam k := by
  have hden_eq := tailRatioGamma_denom_eq_esymmSeq hlam_k
  have hden_ne := tailRatioGamma_denom_ne_zero hlam_k hek
  rw [div_eq_iff hek, tailRatioGamma_def, div_mul_eq_mul_div, hden_eq,
    div_mul_cancel₀ _ (hden_eq ▸ hden_ne)]
  exact (tailRatioGamma_numer_mul_eq_esymmSeq_succ hlam_k).symm

/-! ### Dyadic piecewise-constant spectrum and iterated convolution -/

/-- All-ones vector `ε_m : Fin m → ℝ`. -/
def constOnesVec (m : ℕ) : Fin m → ℝ := fun _ ↦ 1

theorem constOnesVec_def (m : ℕ) : constOnesVec m = fun _ ↦ 1 := by rfl

@[simp] theorem constOnesVec_apply (m : ℕ) (i : Fin m) : constOnesVec m i = 1 := by rfl

/-- Elementary symmetric polynomial of `constOnesVec m` equals `m.choose i`. -/
@[simp] theorem esymmVec_constOnesVec (m i : ℕ) :
    esymmVec i (constOnesVec m) = (Nat.choose m i : ℝ) := by
  rw [esymmVec_eq_sum_powersetCard]; simp

/-- Constant dyadic block `q^l ε_{2^l}` in `ℕ →₀ ℝ` consisting of `2 ^ l` copies of `q ^ l`. -/
noncomputable def dyadicBlockSpec (q : ℝ) (l : ℕ) : ℕ →₀ ℝ :=
  q ^ l • padZero (constOnesVec (2 ^ l))

theorem dyadicBlockSpec_def (q : ℝ) (l : ℕ) :
    dyadicBlockSpec q l = q ^ l • padZero (constOnesVec (2 ^ l)) := by rfl

@[simp] theorem dyadicBlockSpec_apply_lt (q : ℝ) (l : ℕ) {i : ℕ} (hi : i < 2 ^ l) :
    dyadicBlockSpec q l i = q ^ l := by simp [dyadicBlockSpec_def, hi]

@[simp] theorem dyadicBlockSpec_apply_ge (q : ℝ) (l : ℕ) {i : ℕ} (hi : 2 ^ l ≤ i) :
    dyadicBlockSpec q l i = 0 := by simp [dyadicBlockSpec_def, hi]

/-- Concatenated dyadic piecewise-constant spectrum `[ε_1, q ε_2, …, q^{l_max} ε_{2^{l_max}}]`. -/
noncomputable def dyadicConcatSpec (q : ℝ) : ℕ → ℕ →₀ ℝ
  | 0 => dyadicBlockSpec q 0
  | L + 1 => specConcat (dyadicConcatSpec q L) (dyadicBlockSpec q (L + 1))

@[simp] theorem dyadicConcatSpec_zero (q : ℝ) :
    dyadicConcatSpec q 0 = dyadicBlockSpec q 0 := by rfl

@[simp] theorem dyadicConcatSpec_succ (q : ℝ) (L : ℕ) :
    dyadicConcatSpec q (L + 1) =
      specConcat (dyadicConcatSpec q L) (dyadicBlockSpec q (L + 1)) := by rfl

/-- Iterated truncated Cauchy convolution `u^{l_max} * ⋯ * u^0`. -/
def iterTruncConv {m : ℕ} (u : ℕ → Fin m → ℝ) : ℕ → Fin m → ℝ
  | 0 => u 0
  | L + 1 => truncConv (u (L + 1)) (iterTruncConv u L)

@[simp] theorem iterTruncConv_zero {m : ℕ} (u : ℕ → Fin m → ℝ) : iterTruncConv u 0 = u 0 := by rfl

@[simp] theorem iterTruncConv_succ {m : ℕ} (u : ℕ → Fin m → ℝ) (L : ℕ) :
    iterTruncConv u (L + 1) = truncConv (u (L + 1)) (iterTruncConv u L) := by rfl

/-- Repaired component formula for `e_i(q^l ε_{2^l})`: the binomial upper index is `2 ^ l` and
all `2 ^ l + 1` components `0 ≤ i ≤ 2 ^ l` are given by `q ^ (l * i) * ((2 ^ l).choose i)`. -/
theorem esymmSeq_dyadicBlockSpec (q : ℝ) (l i : ℕ) :
    esymmSeq i (dyadicBlockSpec q l) = q ^ (l * i) * (Nat.choose (2 ^ l) i : ℝ) := by
  rw [dyadicBlockSpec_def, esymmSeq_smul, ← pow_mul, esymmSeq_padZero, esymmVec_constOnesVec]

/-- Repaired component formula for `u^l = esymmTrunc k (dyadicBlockSpec q l)`. -/
theorem esymmTrunc_dyadicBlockSpec (k : ℕ) (q : ℝ) (l : ℕ) (i : Fin (k + 2)) :
    esymmTrunc k (dyadicBlockSpec q l) i =
      q ^ (l * (i : ℕ)) * (Nat.choose (2 ^ l) (i : ℕ) : ℝ) :=
  esymmSeq_dyadicBlockSpec q l i

/-- Components of `esymmSeq i (dyadicBlockSpec q l)` vanish for `2 ^ l < i`. -/
theorem esymmSeq_dyadicBlockSpec_eq_zero_of_gt (q : ℝ) {l i : ℕ} (hi : 2 ^ l < i) :
    esymmSeq i (dyadicBlockSpec q l) = 0 := by
  rw [esymmSeq_dyadicBlockSpec, Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, mul_zero]

/-- For `q ≠ 0`, `esymmSeq i (dyadicBlockSpec q l)` is nonzero on all `2 ^ l + 1` indices
`0 ≤ i ≤ 2 ^ l`. -/
theorem esymmSeq_dyadicBlockSpec_ne_zero_of_le {q : ℝ} (hq : q ≠ 0) {l i : ℕ} (hi : i ≤ 2 ^ l) :
    esymmSeq i (dyadicBlockSpec q l) ≠ 0 := by
  rw [esymmSeq_dyadicBlockSpec]
  exact mul_ne_zero (pow_ne_zero _ hq) (Nat.cast_ne_zero.mpr (Nat.choose_pos hi).ne')

/-- Iterated convolution representation `f(dyadicConcatSpec q lmax) = u^{lmax} * ⋯ * u^0` where
`u^l = f(q^l ε_{2^l})`. -/
theorem esymmTrunc_dyadicConcatSpec (k : ℕ) (q : ℝ) (lmax : ℕ) :
    esymmTrunc k (dyadicConcatSpec q lmax) =
      iterTruncConv (fun l ↦ esymmTrunc k (dyadicBlockSpec q l)) lmax := by
  induction lmax with
  | zero => simp
  | succ L ih =>
    rw [dyadicConcatSpec_succ, esymmTrunc_specConcat, truncConv_comm, ih, iterTruncConv_succ]

/-- For `q ≠ 0`, `dyadicConcatSpec q lmax` coincides with `padZero` of the length
`2 ^ (lmax + 1) - 1` piecewise-constant spectrum `i ↦ q ^ Nat.log 2 (i + 1)`. -/
theorem dyadicConcatSpec_eq_padZero {q : ℝ} (hq : q ≠ 0) (lmax : ℕ) :
    dyadicConcatSpec q lmax =
      padZero (fun i : Fin (2 ^ (lmax + 1) - 1) ↦ q ^ Nat.log 2 ((i : ℕ) + 1)) := by
  induction lmax with
  | zero =>
    ext r
    by_cases hr : r < 1
    · obtain rfl : r = 0 := by omega
      simp
    · simp [show 1 ≤ r by omega]
  | succ L ih =>
    rw [dyadicConcatSpec_succ, ih]
    let m := 2 ^ (L + 1) - 1
    let m' := 2 ^ (L + 2) - 1
    let vL : Fin m → ℝ := fun i ↦ q ^ Nat.log 2 ((i : ℕ) + 1)
    have hpow : 2 ≤ 2 ^ (L + 1) := by
      simpa using (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ 1 ≤ 2 ^ (L + 1))
    have hp2 : 2 ^ (L + 2) = 2 ^ (L + 1) * 2 := pow_succ 2 (L + 1)
    have hm' : m + 2 ^ (L + 1) = m' := by dsimp [m, m']; omega
    have hlen : specEffLen (padZero vL) = m := by
      refine specEffLen_eq_of_last (fun r hr ↦ padZero_apply_ge vL hr) (Or.inr ?_)
      rw [padZero_apply_lt vL (by dsimp [m]; omega)]
      exact pow_ne_zero _ hq
    ext r
    change specConcat (padZero vL) (dyadicBlockSpec q (L + 1)) r =
      padZero (fun i : Fin m' ↦ q ^ Nat.log 2 ((i : ℕ) + 1)) r
    rw [specConcat_apply, hlen]
    by_cases hrm : r < m
    · simp [hrm, show r < m' by omega, vL]
    · simp only [hrm, ↓reduceIte]
      by_cases hrm' : r < m'
      · rw [dyadicBlockSpec_apply_lt q (L + 1) (by omega), padZero_apply_lt _ hrm']
        have hlog : Nat.log 2 (r + 1) = L + 1 :=
          Nat.log_eq_of_pow_le_of_lt_pow (by dsimp [m] at hrm; omega) (by dsimp [m'] at hrm'; omega)
        simp [hlog]
      · rw [dyadicBlockSpec_apply_ge q (L + 1) (by omega), padZero_apply_ge _ (by omega)]

/-- At `q = 1 / 4`, `dyadicConcatSpec (1 / 4) lmax` equals `padZero` of the dyadic piecewise
upper-bound vector `i ↦ 1 / 4 ^ Nat.log 2 (i + 1)` of length `2 ^ (lmax + 1) - 1`. -/
theorem dyadicConcatSpec_one_fourth (lmax : ℕ) :
    dyadicConcatSpec (1 / 4) lmax =
      padZero (fun i : Fin (2 ^ (lmax + 1) - 1) ↦ 1 / (4 : ℝ) ^ Nat.log 2 ((i : ℕ) + 1)) := by
  rw [dyadicConcatSpec_eq_padZero (by norm_num : (1 / 4 : ℝ) ≠ 0) lmax]
  congr 1; ext i; simp

/-- Counterexample to the printed binomial upper index `2 ^ k` in the dyadic block formula: at
`l = 0`, `k = 1`, `q = 1 / 4`, and `i = 1`, `u^0_1 = 1` whereas `(1 / 4)^0 * ((2 ^ 1).choose 1)`
equals `2`. -/
theorem counterexample_conv1_binom_2pow_k :
    esymmTrunc 1 (dyadicBlockSpec (1 / 4) 0) 1 = 1 ∧
      (1 / 4 : ℝ) ^ (0 * 1) * (Nat.choose (2 ^ 1) 1 : ℝ) = 2 ∧
      esymmTrunc 1 (dyadicBlockSpec (1 / 4) 0) 1 ≠
        (1 / 4 : ℝ) ^ (0 * 1) * (Nat.choose (2 ^ 1) 1 : ℝ) := by
  have hlhs : esymmTrunc 1 (dyadicBlockSpec (1 / 4) 0) 1 = 1 := by
    rw [esymmTrunc_dyadicBlockSpec]; norm_num
  have hrhs : (1 / 4 : ℝ) ^ (0 * 1) * (Nat.choose (2 ^ 1) 1 : ℝ) = 2 := by norm_num
  exact ⟨hlhs, hrhs, by linarith⟩

/-- Counterexample to truncating each dyadic block vector `u^l` to `2 ^ l` components (`i < 2 ^ l`
rather than `i ≤ 2 ^ l`): at `lmax = 1`, `k = 1`, and `q = 1 / 4`, convolving the `2 ^ l`-truncated
vectors yields `1 / 2` at degree `1`, whereas `esymmTrunc 1 (dyadicConcatSpec (1 / 4) 1) 1 = 3 / 2`
because `u^0` drops `e_1(ε_1) = 1`. -/
theorem counterexample_conv1_trunc_2pow_l :
    iterTruncConv
        (fun l ↦ fun i : Fin 3 ↦
          if (i : ℕ) < 2 ^ l then esymmTrunc 1 (dyadicBlockSpec (1 / 4) l) i else 0) 1 1 =
      1 / 2 ∧
      esymmTrunc 1 (dyadicConcatSpec (1 / 4) 1) 1 = 3 / 2 ∧
      iterTruncConv
          (fun l ↦ fun i : Fin 3 ↦
            if (i : ℕ) < 2 ^ l then esymmTrunc 1 (dyadicBlockSpec (1 / 4) l) i else 0) 1 1 ≠
        esymmTrunc 1 (dyadicConcatSpec (1 / 4) 1) 1 := by
  have hant : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  have htrunc : iterTruncConv
      (fun l ↦ fun i : Fin 3 ↦
        if (i : ℕ) < 2 ^ l then esymmTrunc 1 (dyadicBlockSpec (1 / 4) l) i else 0) 1 1 =
      1 / 2 := by
    rw [iterTruncConv_succ, iterTruncConv_zero, truncConv_apply]
    simp only [Fin.val_one]
    rw [hant, Finset.sum_pair (by decide)]
    simp [esymmSeq_dyadicBlockSpec]; norm_num
  have hexact : esymmTrunc 1 (dyadicConcatSpec (1 / 4) 1) 1 = 3 / 2 := by
    rw [esymmTrunc_dyadicConcatSpec, iterTruncConv_succ, iterTruncConv_zero, truncConv_apply]
    simp only [Fin.val_one]
    rw [hant, Finset.sum_pair (by decide)]
    simp [esymmSeq_dyadicBlockSpec]; norm_num
  exact ⟨htrunc, hexact, by linarith⟩

end Papers.arxiv_2011_14626
