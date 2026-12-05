module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "A Generalization of the
   Hausdorff Dimension Theorem for Fractals", arXiv:2007.07991v1 (submitted 2020-07-15, updated
   2021-06-05), https://arxiv.org/abs/2007.07991, DOI: https://doi.org/10.3390/math9131546.
   Original paper copyright (c) 2020-2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Uniform Cantor Sets and Removing Sequences

Formalization of Section 2.1 of Mohsen Soltanifar, *A Generalization of the Hausdorff Dimension
Theorem for Fractals* (`arXiv:2007.07991v1`).

## Main declarations

- `IsRemovingSeq`: predicate characterizing a removing sequence $\{\beta_n\}_{n \ge 1}$ of positive
  reals summing to $1 - l \in (0, 1]$ with $0 \le l < 1$.
- `removingRem`, `cantorStepLen`, `cantorGapLen`, `cantorBranchLeft`, `cantorInterval`,
  `uniformCantorStage`, `uniformCantorSet`: recursive construction of the Uniform Cantor set
  $C_{\{\beta_n\}_n}(s, l) = \bigcap_{n=0}^\infty I_{s,n}$ of order $s \ge 1$ and Lebesgue
  measure $l$.
- `cantorBranchLimit`, `cantorBranchHomeomorph`: homeomorphism from `ℕ → Fin (s + 1)` onto
  `uniformCantorSet β s`, yielding compactness, nowhere-denseness, zero-dimensionality, and
  continuum cardinality $\mathfrak{c}$.
- `volume_uniformCantorStage`, `volume_uniformCantorSet`: Lebesgue measure formula
  $\lambda_1(C_{\{\beta_n\}_n}(s, l)) = l$.
- `geometricRemovingSeq`, `isRemovingSeq_geometricRemovingSeq`: the geometric removing sequence
  $\beta_n(s, \beta, l) = ((s + 1)\beta)^{n-1}(1 - (s + 1)\beta)(1 - l)$ and its specialization
  to the middle-third Cantor set ($s = 1$, $\beta = 1/3$, $l = 0$).

## Source correspondence

- `Definition 2.1`, eq. `(1)` (`main.tex:65-72`):
  `IsRemovingSeq`, `uniformCantorStage`, `uniformCantorSet`.
- Eq. `(2)` (`main.tex:73-78`):
  `volume_uniformCantorStage`, `volume_uniformCantorSet`.
- Eq. `(3)` (`main.tex:79-85`):
  `geometricRemovingSeq`, `isRemovingSeq_geometricRemovingSeq`.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Cardinal ENNReal

namespace Papers.arxiv_2007_07991

/-- A sequence $\{\beta_n\}_{n \ge 1}$ (represented by `n ↦ β (n + 1)`) is a removing sequence
for target Lebesgue measure $l \in [0, 1)$ if $\beta_n > 0$ for all $n \ge 1$ and
$\sum_{n=1}^\infty \beta_n = 1 - l \in (0, 1]$. -/
def IsRemovingSeq (β : ℕ → ℝ) (l : ℝ) : Prop :=
  (∀ n : ℕ, 0 < β (n + 1)) ∧
    Summable (fun n : ℕ ↦ β (n + 1)) ∧
    (∑' n : ℕ, β (n + 1)) = 1 - l ∧
    0 ≤ l ∧ l < 1

/-- Definitional unfolding of `IsRemovingSeq`. -/
theorem isRemovingSeq_def (β : ℕ → ℝ) (l : ℝ) :
    IsRemovingSeq β l =
      ((∀ n : ℕ, 0 < β (n + 1)) ∧
        Summable (fun n : ℕ ↦ β (n + 1)) ∧
        (∑' n : ℕ, β (n + 1)) = 1 - l ∧
        0 ≤ l ∧ l < 1) := by rfl

/-- Equivalence characterization of `IsRemovingSeq`. -/
@[simp, grind =] theorem isRemovingSeq_iff {β : ℕ → ℝ} {l : ℝ} :
    IsRemovingSeq β l ↔
      (∀ n : ℕ, 0 < β (n + 1)) ∧
        Summable (fun n : ℕ ↦ β (n + 1)) ∧
        (∑' n : ℕ, β (n + 1)) = 1 - l ∧
        0 ≤ l ∧ l < 1 := by rfl

/-- Remaining measure $r_n = 1 - \sum_{k=1}^n \beta_k$ after $n$ removal stages. -/
noncomputable def removingRem (β : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 - ∑ k ∈ Finset.range n, β (k + 1)

/-- Definitional formula for `removingRem`. -/
theorem removingRem_def (β : ℕ → ℝ) (n : ℕ) :
    removingRem β n = 1 - ∑ k ∈ Finset.range n, β (k + 1) := by rfl

/-- At stage $0$, the remaining measure is $1$. -/
@[simp] theorem removingRem_zero (β : ℕ → ℝ) : removingRem β 0 = 1 := by
  simp [removingRem]

/-- Recurrence $r_{n+1} = r_n - \beta_{n+1}$. -/
@[simp] theorem removingRem_succ (β : ℕ → ℝ) (n : ℕ) :
    removingRem β (n + 1) = removingRem β n - β (n + 1) := by
  simp only [removingRem, Finset.sum_range_succ]
  ring

/-- For a removing sequence with limit measure $l$, every finite remainder strictly exceeds $l$. -/
theorem lt_removingRem {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) (n : ℕ) :
    l < removingRem β n := by
  rcases hβ with ⟨hpos, hsum, htsum, _, _⟩
  have hle : ∑ k ∈ Finset.range (n + 1), β (k + 1) ≤ ∑' k : ℕ, β (k + 1) :=
    hsum.sum_le_tsum (Finset.range (n + 1)) fun k _ ↦ le_of_lt (hpos k)
  rw [Finset.sum_range_succ, htsum] at hle
  have hn : 0 < β (n + 1) := hpos n
  simp only [removingRem]
  linarith

/-- For a removing sequence, every finite remainder is strictly positive. -/
theorem removingRem_pos {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) (n : ℕ) :
    0 < removingRem β n :=
  lt_of_le_of_lt hβ.2.2.2.1 (lt_removingRem hβ n)

/-- For a removing sequence, every finite remainder is at most $1$. -/
theorem removingRem_le_one {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) (n : ℕ) :
    removingRem β n ≤ 1 := by
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range n, β (k + 1) :=
    Finset.sum_nonneg fun k _ ↦ le_of_lt (hβ.1 k)
  simp only [removingRem]
  linarith

/-- The remaining measures `removingRem β n` converge to $l$ as $n \to \infty$. -/
theorem tendsto_removingRem {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) :
    Tendsto (removingRem β) atTop (𝓝 l) := by
  rcases hβ with ⟨_, hsum, htsum, _, _⟩
  have h1 : Tendsto (fun n : ℕ ↦ 1 - ∑ k ∈ Finset.range n, β (k + 1)) atTop
      (𝓝 (1 - ∑' k : ℕ, β (k + 1))) :=
    tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
  rw [htsum, sub_sub_cancel] at h1
  exact h1

/-- Common length $\delta_n = \frac{1 - \sum_{k=1}^n \beta_k}{(s + 1)^n}$ of the $(s + 1)^n$ closed
intervals at stage $n$. -/
noncomputable def cantorStepLen (β : ℕ → ℝ) (s n : ℕ) : ℝ :=
  removingRem β n / ((s + 1 : ℝ) ^ n)

/-- Definitional formula for `cantorStepLen`. -/
theorem cantorStepLen_def (β : ℕ → ℝ) (s n : ℕ) :
    cantorStepLen β s n = removingRem β n / ((s + 1 : ℝ) ^ n) := by rfl

/-- At stage $0$, the interval length is $1$. -/
@[simp] theorem cantorStepLen_zero (β : ℕ → ℝ) (s : ℕ) : cantorStepLen β s 0 = 1 := by
  simp [cantorStepLen]

/-- Positivity of stage-$n$ interval length. -/
theorem cantorStepLen_pos {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) (s n : ℕ) :
    0 < cantorStepLen β s n :=
  div_pos (removingRem_pos hβ n) (pow_pos (by positivity) n)

/-- Upper bound $\delta_n \le (s + 1)^{-n}$. -/
theorem cantorStepLen_le_inv_pow {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) (s n : ℕ) :
    cantorStepLen β s n ≤ ((s + 1 : ℝ) ^ n)⁻¹ := by
  rw [cantorStepLen, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (removingRem_le_one hβ n)

/-- Common length $g_{n+1} = \frac{\beta_{n+1}}{s (s + 1)^n}$ of each of the $s$ open gaps
removed from every stage-$n$ interval at stage $n + 1$. -/
noncomputable def cantorGapLen (β : ℕ → ℝ) (s n : ℕ) : ℝ :=
  β (n + 1) / ((s : ℝ) * (s + 1 : ℝ) ^ n)

/-- Definitional formula for `cantorGapLen`. -/
theorem cantorGapLen_def (β : ℕ → ℝ) (s n : ℕ) :
    cantorGapLen β s n = β (n + 1) / ((s : ℝ) * (s + 1 : ℝ) ^ n) := by rfl

/-- Positivity of stage-$(n+1)$ gap length for $s \ge 1$. -/
theorem cantorGapLen_pos {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ} (hs : 1 ≤ s)
    (n : ℕ) : 0 < cantorGapLen β s n := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  exact div_pos (hβ.1 n) (mul_pos hs_pos (pow_pos (by positivity) n))

/-- Partition identity $(s + 1)\delta_{n+1} + s g_{n+1} = \delta_n$ for $s \ge 1$. -/
theorem cantorStepLen_succ_add_gap (β : ℕ → ℝ) {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    (s + 1 : ℝ) * cantorStepLen β s (n + 1) + (s : ℝ) * cantorGapLen β s n =
      cantorStepLen β s n := by
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs1_ne : (s + 1 : ℝ) ≠ 0 := by positivity
  simp only [cantorStepLen, cantorGapLen, removingRem_succ, pow_succ']
  field_simp [hs_ne, hs1_ne]
  ring

/-- Left endpoint $a_n(w)$ of the closed stage-$n$ subinterval indexed by $w : \mathrm{Fin}\,n \to
\mathrm{Fin}(s + 1)$. -/
noncomputable def cantorBranchLeft (β : ℕ → ℝ) (s : ℕ) :
    (n : ℕ) → (Fin n → Fin (s + 1)) → ℝ
  | 0, _ => 0
  | n + 1, w =>
      cantorBranchLeft β s n (Fin.init w) +
        (w (Fin.last n) : ℝ) * (cantorStepLen β s (n + 1) + cantorGapLen β s n)

/-- Base case `cantorBranchLeft β s 0 w = 0`. -/
@[simp] theorem cantorBranchLeft_zero (β : ℕ → ℝ) (s : ℕ) (w : Fin 0 → Fin (s + 1)) :
    cantorBranchLeft β s 0 w = 0 := by rfl

/-- Recursive step for `cantorBranchLeft`. -/
@[simp] theorem cantorBranchLeft_succ (β : ℕ → ℝ) (s n : ℕ) (w : Fin (n + 1) → Fin (s + 1)) :
    cantorBranchLeft β s (n + 1) w =
      cantorBranchLeft β s n (Fin.init w) +
        (w (Fin.last n) : ℝ) * (cantorStepLen β s (n + 1) + cantorGapLen β s n) := by rfl

/-- Closed stage-$n$ subinterval $[a_n(w), a_n(w) + \delta_n]$ indexed by $w$. -/
noncomputable def cantorInterval (β : ℕ → ℝ) (s n : ℕ) (w : Fin n → Fin (s + 1)) : Set ℝ :=
  Icc (cantorBranchLeft β s n w) (cantorBranchLeft β s n w + cantorStepLen β s n)

/-- Definitional formula for `cantorInterval`. -/
theorem cantorInterval_def (β : ℕ → ℝ) (s n : ℕ) (w : Fin n → Fin (s + 1)) :
    cantorInterval β s n w =
      Icc (cantorBranchLeft β s n w) (cantorBranchLeft β s n w + cantorStepLen β s n) := by rfl

/-- Membership equivalence for `cantorInterval`. -/
@[simp, grind =] theorem mem_cantorInterval_iff {β : ℕ → ℝ} {s n : ℕ}
    {w : Fin n → Fin (s + 1)} {x : ℝ} :
    x ∈ cantorInterval β s n w ↔
      cantorBranchLeft β s n w ≤ x ∧ x ≤ cantorBranchLeft β s n w + cantorStepLen β s n := by
  rfl

/-- Each stage-$n$ interval is compact. -/
theorem isCompact_cantorInterval (β : ℕ → ℝ) (s n : ℕ) (w : Fin n → Fin (s + 1)) :
    IsCompact (cantorInterval β s n w) := by
  rw [cantorInterval_def]
  exact isCompact_Icc

/-- Each stage-$n$ interval is closed. -/
theorem isClosed_cantorInterval (β : ℕ → ℝ) (s n : ℕ) (w : Fin n → Fin (s + 1)) :
    IsClosed (cantorInterval β s n w) :=
  (isCompact_cantorInterval β s n w).isClosed

/-- Each stage-$n$ interval is nonempty for a removing sequence. -/
theorem nonempty_cantorInterval {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) (s n : ℕ)
    (w : Fin n → Fin (s + 1)) : (cantorInterval β s n w).Nonempty := by
  rw [cantorInterval_def]
  exact nonempty_Icc.mpr (le_add_of_nonneg_right (le_of_lt (cantorStepLen_pos hβ s n)))

/-- Lebesgue measure of each stage-$n$ interval is $\delta_n$. -/
theorem volume_cantorInterval {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) (s n : ℕ)
    (w : Fin n → Fin (s + 1)) :
    volume (cantorInterval β s n w) = ENNReal.ofReal (cantorStepLen β s n) := by
  have _ := hβ
  rw [cantorInterval_def, Real.volume_Icc, add_sub_cancel_left]

/-- Left endpoints increase down the branch tree. -/
theorem cantorBranchLeft_init_le {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) (n : ℕ) (w : Fin (n + 1) → Fin (s + 1)) :
    cantorBranchLeft β s n (Fin.init w) ≤ cantorBranchLeft β s (n + 1) w := by
  simp only [cantorBranchLeft_succ]
  have h1 : (0 : ℝ) ≤ (w (Fin.last n) : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ cantorStepLen β s (n + 1) + cantorGapLen β s n :=
    add_nonneg (le_of_lt (cantorStepLen_pos hβ s (n + 1)))
      (le_of_lt (cantorGapLen_pos hβ hs n))
  linarith [mul_nonneg h1 h2]

/-- Right endpoints decrease down the branch tree. -/
theorem cantorBranchRight_le_init {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) (n : ℕ) (w : Fin (n + 1) → Fin (s + 1)) :
    cantorBranchLeft β s (n + 1) w + cantorStepLen β s (n + 1) ≤
      cantorBranchLeft β s n (Fin.init w) + cantorStepLen β s n := by
  simp only [cantorBranchLeft_succ]
  have hw_le : ((w (Fin.last n) : ℕ) : ℝ) ≤ (s : ℝ) :=
    Nat.cast_le.mpr (Nat.lt_succ_iff.mp (w (Fin.last n)).isLt)
  have hstep_gap : 0 ≤ cantorStepLen β s (n + 1) + cantorGapLen β s n :=
    add_nonneg (le_of_lt (cantorStepLen_pos hβ s (n + 1)))
      (le_of_lt (cantorGapLen_pos hβ hs n))
  have hmul : ((w (Fin.last n) : ℕ) : ℝ) * (cantorStepLen β s (n + 1) + cantorGapLen β s n) ≤
      (s : ℝ) * (cantorStepLen β s (n + 1) + cantorGapLen β s n) :=
    mul_le_mul_of_nonneg_right hw_le hstep_gap
  have hpart := cantorStepLen_succ_add_gap β hs n
  linarith

/-- Child intervals lie inside their parent intervals. -/
theorem cantorInterval_subset_init {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) (n : ℕ) (w : Fin (n + 1) → Fin (s + 1)) :
    cantorInterval β s (n + 1) w ⊆ cantorInterval β s n (Fin.init w) := by
  intro x hx
  rw [mem_cantorInterval_iff] at hx ⊢
  exact ⟨(cantorBranchLeft_init_le hβ hs n w).trans hx.1,
    hx.2.trans (cantorBranchRight_le_init hβ hs n w)⟩

/-- Monotonicity along an infinite branch $\omega : \mathbb{N} \to \mathrm{Fin}(s + 1)$. -/
theorem cantorInterval_anti_branch {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) (ω : ℕ → Fin (s + 1)) {m n : ℕ} (hmn : m ≤ n) :
    cantorInterval β s n (fun k : Fin n ↦ ω k.1) ⊆
      cantorInterval β s m (fun k : Fin m ↦ ω k.1) := by
  induction hmn with
  | refl => exact Subset.rfl
  | @step k _ ih =>
      have hinit : Fin.init (fun j : Fin (k + 1) ↦ ω j.1) = fun j : Fin k ↦ ω j.1 := by
        ext j; rfl
      exact (hinit ▸ cantorInterval_subset_init hβ hs k _).trans ih

/-- Every stage-$n$ interval is contained in $[0, 1]$. -/
theorem cantorInterval_subset_unit {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) (n : ℕ) (w : Fin n → Fin (s + 1)) :
    cantorInterval β s n w ⊆ Icc (0 : ℝ) 1 := by
  induction n with
  | zero =>
      intro x hx
      simpa [cantorInterval_def] using hx
  | succ k ih =>
      exact (cantorInterval_subset_init hβ hs k w).trans (ih (Fin.init w))

/-- Gap separation between sibling branches with the same prefix and strictly smaller last digit. -/
theorem cantorBranch_sibling_sep {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) (k : ℕ) {w₁ w₂ : Fin (k + 1) → Fin (s + 1)}
    (hinit : Fin.init w₁ = Fin.init w₂) (hlt : (w₁ (Fin.last k)).1 < (w₂ (Fin.last k)).1) :
    cantorBranchLeft β s (k + 1) w₁ + cantorStepLen β s (k + 1) + cantorGapLen β s k ≤
      cantorBranchLeft β s (k + 1) w₂ := by
  simp only [cantorBranchLeft_succ, hinit]
  have hdiff : ((w₁ (Fin.last k)).1 : ℝ) + 1 ≤ ((w₂ (Fin.last k)).1 : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  have hpos : 0 ≤ cantorStepLen β s (k + 1) + cantorGapLen β s k :=
    add_nonneg (le_of_lt (cantorStepLen_pos hβ s (k + 1)))
      (le_of_lt (cantorGapLen_pos hβ hs k))
  nlinarith

/-- Pairwise disjointness of distinct stage-$n$ subintervals. -/
theorem pairwiseDisjoint_cantorInterval {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) (n : ℕ) :
    Pairwise (Disjoint on cantorInterval β s n) := by
  induction n with
  | zero =>
      intro w₁ w₂ hne
      exact False.elim (hne (Subsingleton.elim w₁ w₂))
  | succ k ih =>
      intro w₁ w₂ hne
      by_cases hinit : Fin.init w₁ = Fin.init w₂
      · have hlast : w₁ (Fin.last k) ≠ w₂ (Fin.last k) := by
          intro heq
          apply hne
          ext j
          exact Fin.val_eq_of_eq (Fin.lastCases
            (motive := fun j : Fin (k + 1) ↦ w₁ j = w₂ j)
            heq (fun i ↦ congr_fun hinit i) j)
        have hlt_or : (w₁ (Fin.last k)).1 < (w₂ (Fin.last k)).1 ∨
            (w₂ (Fin.last k)).1 < (w₁ (Fin.last k)).1 :=
          Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hlast)
        have hgap := cantorGapLen_pos hβ hs k
        rcases hlt_or with hlt | hgt
        · have hsep := cantorBranch_sibling_sep hβ hs k hinit hlt
          rw [Function.onFun, Set.disjoint_left]
          intro x hx₁ hx₂
          rw [mem_cantorInterval_iff] at hx₁ hx₂
          linarith
        · have hsep := cantorBranch_sibling_sep hβ hs k hinit.symm hgt
          rw [Function.onFun, Set.disjoint_left]
          intro x hx₁ hx₂
          rw [mem_cantorInterval_iff] at hx₁ hx₂
          linarith
      · exact (ih hinit).mono (cantorInterval_subset_init hβ hs k w₁)
          (cantorInterval_subset_init hβ hs k w₂)

/-- Stage-$n$ union $I_{s,n} = \bigcup_{w : \mathrm{Fin}\,n \to \mathrm{Fin}(s+1)} I_{s,n}^{(w)}$
in the recursive construction of the Uniform Cantor set. -/
noncomputable def uniformCantorStage (β : ℕ → ℝ) (s n : ℕ) : Set ℝ :=
  ⋃ w : Fin n → Fin (s + 1), cantorInterval β s n w

/-- Definitional formula for `uniformCantorStage`. -/
theorem uniformCantorStage_def (β : ℕ → ℝ) (s n : ℕ) :
    uniformCantorStage β s n = ⋃ w : Fin n → Fin (s + 1), cantorInterval β s n w := by rfl

/-- Membership equivalence for `uniformCantorStage`. -/
@[simp, grind =] theorem mem_uniformCantorStage_iff {β : ℕ → ℝ} {s n : ℕ} {x : ℝ} :
    x ∈ uniformCantorStage β s n ↔ ∃ w : Fin n → Fin (s + 1), x ∈ cantorInterval β s n w := by
  rw [uniformCantorStage_def]
  exact mem_iUnion

/-- At stage $0$, $I_{s,0} = [0, 1]$. -/
@[simp] theorem uniformCantorStage_zero (β : ℕ → ℝ) (s : ℕ) :
    uniformCantorStage β s 0 = Icc (0 : ℝ) 1 := by
  ext x
  simp [uniformCantorStage_def, cantorInterval_def]

/-- Each stage $I_{s,n}$ is compact. -/
theorem isCompact_uniformCantorStage (β : ℕ → ℝ) (s n : ℕ) :
    IsCompact (uniformCantorStage β s n) := by
  rw [uniformCantorStage_def]
  exact isCompact_iUnion fun w ↦ isCompact_cantorInterval β s n w

/-- Each stage $I_{s,n}$ is closed. -/
theorem isClosed_uniformCantorStage (β : ℕ → ℝ) (s n : ℕ) :
    IsClosed (uniformCantorStage β s n) :=
  (isCompact_uniformCantorStage β s n).isClosed

/-- Each stage $I_{s,n}$ is measurable. -/
theorem measurableSet_uniformCantorStage (β : ℕ → ℝ) (s n : ℕ) :
    MeasurableSet (uniformCantorStage β s n) :=
  (isClosed_uniformCantorStage β s n).measurableSet

/-- Each stage $I_{s,n}$ is contained in $[0, 1]$. -/
theorem uniformCantorStage_subset_unit {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) (n : ℕ) : uniformCantorStage β s n ⊆ Icc (0 : ℝ) 1 := by
  rw [uniformCantorStage_def]
  exact iUnion_subset fun w ↦ cantorInterval_subset_unit hβ hs n w

/-- Nested decreasing property $I_{s, n+1} \subseteq I_{s, n}$. -/
theorem uniformCantorStage_succ_subset {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) (n : ℕ) : uniformCantorStage β s (n + 1) ⊆ uniformCantorStage β s n := by
  intro x hx
  rcases mem_uniformCantorStage_iff.mp hx with ⟨w, hw⟩
  exact mem_uniformCantorStage_iff.mpr ⟨Fin.init w, cantorInterval_subset_init hβ hs n w hw⟩

/-- Antitone property $m \le n \implies I_{s, n} \subseteq I_{s, m}$. -/
theorem uniformCantorStage_anti {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) : Antitone (uniformCantorStage β s) :=
  antitone_nat_of_succ_le (uniformCantorStage_succ_subset hβ hs)

/-- Lebesgue measure of stage $n$: $\lambda_1(I_{s,n}) = 1 - \sum_{k=1}^n \beta_k$. -/
theorem volume_uniformCantorStage {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) (n : ℕ) :
    volume (uniformCantorStage β s n) = ENNReal.ofReal (removingRem β n) := by
  rw [uniformCantorStage_def, measure_iUnion (pairwiseDisjoint_cantorInterval hβ hs n)
    (fun w ↦ (isClosed_cantorInterval β s n w).measurableSet), tsum_fintype]
  simp only [volume_cantorInterval hβ s n, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow,
    Nat.cast_add, Nat.cast_one, cantorStepLen_def,
    mul_div_cancel₀ _ (pow_ne_zero n (by positivity))]

/-- Definition 2.1 (`main.tex:65-72`, eq. `(1)`): the Uniform Cantor set
$C_{\{\beta_n\}_n}(s, l) = \bigcap_{n=0}^\infty I_{s,n}$ of order $s$ associated with the
removing sequence $\{\beta_n\}_n$. -/
noncomputable def uniformCantorSet (β : ℕ → ℝ) (s : ℕ) : Set ℝ :=
  ⋂ n : ℕ, uniformCantorStage β s n

/-- Definitional formula for `uniformCantorSet`. -/
theorem uniformCantorSet_def (β : ℕ → ℝ) (s : ℕ) :
    uniformCantorSet β s = ⋂ n : ℕ, uniformCantorStage β s n := by rfl

/-- Membership equivalence for `uniformCantorSet`. -/
@[simp, grind =] theorem mem_uniformCantorSet_iff {β : ℕ → ℝ} {s : ℕ} {x : ℝ} :
    x ∈ uniformCantorSet β s ↔ ∀ n : ℕ, x ∈ uniformCantorStage β s n := by
  rw [uniformCantorSet_def]
  exact mem_iInter

/-- `uniformCantorSet β s` is closed. -/
theorem isClosed_uniformCantorSet (β : ℕ → ℝ) (s : ℕ) :
    IsClosed (uniformCantorSet β s) := by
  rw [uniformCantorSet_def]
  exact isClosed_iInter fun n ↦ isClosed_uniformCantorStage β s n

/-- `uniformCantorSet β s` is contained in $[0, 1]$. -/
theorem uniformCantorSet_subset_unit {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) : uniformCantorSet β s ⊆ Icc (0 : ℝ) 1 := by
  rw [uniformCantorSet_def]
  exact (iInter_subset _ 0).trans (uniformCantorStage_subset_unit hβ hs 0)

/-- `uniformCantorSet β s` is compact. -/
theorem isCompact_uniformCantorSet {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) : IsCompact (uniformCantorSet β s) :=
  isCompact_Icc.of_isClosed_subset (isClosed_uniformCantorSet β s)
    (uniformCantorSet_subset_unit hβ hs)

/-- `uniformCantorSet β s` is Borel measurable. -/
theorem measurableSet_uniformCantorSet (β : ℕ → ℝ) (s : ℕ) :
    MeasurableSet (uniformCantorSet β s) :=
  (isClosed_uniformCantorSet β s).measurableSet

/-- Equation (`two`): the Lebesgue measure of the Uniform Cantor set $C_{\{\beta_n\}_n}(s, l)$ is
$\lambda_1(C_{\{\beta_n\}_n}(s, l)) = l$. -/
theorem volume_uniformCantorSet {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) : volume (uniformCantorSet β s) = ENNReal.ofReal l := by
  have hmeas : ∀ n : ℕ, NullMeasurableSet (uniformCantorStage β s n) volume := fun n ↦
    (measurableSet_uniformCantorStage β s n).nullMeasurableSet
  have hfin : ∃ n : ℕ, volume (uniformCantorStage β s n) ≠ ⊤ :=
    ⟨0, by rw [volume_uniformCantorStage hβ hs 0]; exact ENNReal.ofReal_ne_top⟩
  have hlim : Tendsto (fun n : ℕ ↦ volume (uniformCantorStage β s n)) atTop
      (𝓝 (volume (uniformCantorSet β s))) := by
    rw [uniformCantorSet_def]
    exact tendsto_measure_iInter_atTop hmeas (uniformCantorStage_anti hβ hs) hfin
  have ht : Tendsto (fun n : ℕ ↦ volume (uniformCantorStage β s n)) atTop
      (𝓝 (ENNReal.ofReal l)) := by
    simp only [volume_uniformCantorStage hβ hs]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_removingRem hβ)
  exact tendsto_nhds_unique hlim ht

/-- Canonical point in `uniformCantorSet β s` corresponding to an infinite address
$\omega : \mathbb{N} \to \mathrm{Fin}(s + 1)$. -/
noncomputable def cantorBranchLimit (β : ℕ → ℝ) (s : ℕ) (ω : ℕ → Fin (s + 1)) : ℝ :=
  ⨆ n : ℕ, cantorBranchLeft β s n (fun k : Fin n ↦ ω k.1)

/-- Definitional formula for `cantorBranchLimit`. -/
theorem cantorBranchLimit_def (β : ℕ → ℝ) (s : ℕ) (ω : ℕ → Fin (s + 1)) :
    cantorBranchLimit β s ω =
      ⨆ n : ℕ, cantorBranchLeft β s n (fun k : Fin n ↦ ω k.1) := by rfl

private theorem cantorBranchLeft_mono_branch {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l)
    {s : ℕ} (hs : 1 ≤ s) (ω : ℕ → Fin (s + 1)) :
    Monotone (fun n : ℕ ↦ cantorBranchLeft β s n (fun k : Fin n ↦ ω k.1)) :=
  monotone_nat_of_le_succ fun n ↦ by
    have hinit : Fin.init (fun k : Fin (n + 1) ↦ ω k.1) = fun k : Fin n ↦ ω k.1 := by ext k; rfl
    simpa [hinit] using cantorBranchLeft_init_le hβ hs n (fun k : Fin (n + 1) ↦ ω k.1)

private theorem cantorBranchRight_anti_branch {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l)
    {s : ℕ} (hs : 1 ≤ s) (ω : ℕ → Fin (s + 1)) :
    Antitone (fun n : ℕ ↦
      cantorBranchLeft β s n (fun k : Fin n ↦ ω k.1) + cantorStepLen β s n) :=
  antitone_nat_of_succ_le fun n ↦ by
    have hinit : Fin.init (fun k : Fin (n + 1) ↦ ω k.1) = fun k : Fin n ↦ ω k.1 := by ext k; rfl
    simpa [hinit] using cantorBranchRight_le_init hβ hs n (fun k : Fin (n + 1) ↦ ω k.1)

/-- The branch limit lies in every stage-$n$ interval along $\omega$. -/
theorem cantorBranchLimit_mem_cantorInterval {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l)
    {s : ℕ} (hs : 1 ≤ s) (ω : ℕ → Fin (s + 1)) (n : ℕ) :
    cantorBranchLimit β s ω ∈ cantorInterval β s n (fun k : Fin n ↦ ω k.1) := by
  rw [mem_cantorInterval_iff, cantorBranchLimit_def]
  have hmono := cantorBranchLeft_mono_branch hβ hs ω
  have hanti := cantorBranchRight_anti_branch hβ hs ω
  have hbdd : BddAbove (range fun m : ℕ ↦ cantorBranchLeft β s m (fun k : Fin m ↦ ω k.1)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨m, rfl⟩
    have hmem := (nonempty_cantorInterval hβ s m (fun k : Fin m ↦ ω k.1)).some_mem
    have hsub := cantorInterval_subset_unit hβ hs m (fun k : Fin m ↦ ω k.1) hmem
    rw [mem_cantorInterval_iff] at hmem
    linarith [hsub.2]
  refine ⟨le_ciSup hbdd n, ciSup_le fun m ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · calc cantorBranchLeft β s m (fun k : Fin m ↦ ω k.1)
        ≤ cantorBranchLeft β s n (fun k : Fin n ↦ ω k.1) := hmono hmn
      _ ≤ cantorBranchLeft β s n (fun k : Fin n ↦ ω k.1) + cantorStepLen β s n :=
        le_add_of_nonneg_right (le_of_lt (cantorStepLen_pos hβ s n))
  · calc cantorBranchLeft β s m (fun k : Fin m ↦ ω k.1)
        ≤ cantorBranchLeft β s m (fun k : Fin m ↦ ω k.1) + cantorStepLen β s m :=
        le_add_of_nonneg_right (le_of_lt (cantorStepLen_pos hβ s m))
      _ ≤ cantorBranchLeft β s n (fun k : Fin n ↦ ω k.1) + cantorStepLen β s n := hanti hnm

/-- Every branch limit lies in `uniformCantorSet β s`. -/
theorem cantorBranchLimit_mem {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) (ω : ℕ → Fin (s + 1)) :
    cantorBranchLimit β s ω ∈ uniformCantorSet β s :=
  mem_uniformCantorSet_iff.mpr fun n ↦
    mem_uniformCantorStage_iff.mpr ⟨_, cantorBranchLimit_mem_cantorInterval hβ hs ω n⟩

/-- `0` is the leftmost point of `uniformCantorSet β s`. -/
theorem zero_mem_uniformCantorSet {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) : (0 : ℝ) ∈ uniformCantorSet β s := by
  have h0 : ∀ n : ℕ, cantorBranchLeft β s n (fun _ : Fin n ↦ (0 : Fin (s + 1))) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
        simp only [cantorBranchLeft_succ]
        have hinit : Fin.init (fun _ : Fin (k + 1) ↦ (0 : Fin (s + 1))) =
            fun _ : Fin k ↦ (0 : Fin (s + 1)) := by ext j; rfl
        rw [hinit, ih]
        simp
  have hlim : cantorBranchLimit β s (fun _ ↦ (0 : Fin (s + 1))) = 0 := by
    simp [cantorBranchLimit_def, h0]
  rw [← hlim]
  exact cantorBranchLimit_mem hβ hs _

/-- `1` is the rightmost point of `uniformCantorSet β s`. -/
theorem one_mem_uniformCantorSet {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) : (1 : ℝ) ∈ uniformCantorSet β s := by
  have h1 : ∀ n : ℕ,
      cantorBranchLeft β s n (fun _ : Fin n ↦ Fin.last s) + cantorStepLen β s n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        simp only [cantorBranchLeft_succ, Fin.val_last]
        have hinit : Fin.init (fun _ : Fin (k + 1) ↦ Fin.last s) =
            fun _ : Fin k ↦ Fin.last s := by ext j; rfl
        rw [hinit]
        linarith [cantorStepLen_succ_add_gap β hs k]
  refine mem_uniformCantorSet_iff.mpr fun n ↦ mem_uniformCantorStage_iff.mpr ?_
  refine ⟨fun _ : Fin n ↦ Fin.last s, ?_⟩
  rw [mem_cantorInterval_iff, h1 n]
  exact ⟨by linarith [h1 n, cantorStepLen_pos hβ s n], le_rfl⟩

/-- `uniformCantorSet β s` is nonempty. -/
theorem nonempty_uniformCantorSet {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) : (uniformCantorSet β s).Nonempty :=
  ⟨0, zero_mem_uniformCantorSet hβ hs⟩

/-- Injectivity of `cantorBranchLimit`. -/
theorem cantorBranchLimit_injective {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) : Function.Injective (cantorBranchLimit β s) := by
  intro ω₁ ω₂ heq
  ext n
  by_contra hne
  have hdisj := pairwiseDisjoint_cantorInterval hβ hs (n + 1)
    (i := fun k : Fin (n + 1) ↦ ω₁ k.1) (j := fun k : Fin (n + 1) ↦ ω₂ k.1) fun hcon ↦ by
    have h : ω₁ n = ω₂ n := congr_fun hcon (Fin.last n)
    exact hne (congr_arg Fin.val h)
  have h1 := cantorBranchLimit_mem_cantorInterval hβ hs ω₁ (n + 1)
  have h2 := cantorBranchLimit_mem_cantorInterval hβ hs ω₂ (n + 1)
  rw [heq] at h1
  exact Set.disjoint_left.mp hdisj h1 h2

private theorem tendsto_inv_pow_succ_zero {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun n : ℕ ↦ ((s + 1 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by
    have : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
    linarith))

/-- Continuity of `cantorBranchLimit` on the product Cantor space `ℕ → Fin (s + 1)`. -/
theorem continuous_cantorBranchLimit {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) : Continuous (cantorBranchLimit β s) := by
  rw [continuous_iff_continuousAt]
  intro ω
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp (tendsto_inv_pow_succ_zero hs)).2 ε hε)
  have hN' := hN N le_rfl
  refine Filter.mem_of_superset
    ((isOpen_set_pi (Set.finite_Iio N) fun _ _ ↦ isOpen_discrete _).mem_nhds
      fun k _ ↦ mem_singleton _) ?_
  intro ω' hω'
  have hagree : (fun k : Fin N ↦ ω' k.1) = (fun k : Fin N ↦ ω k.1) := by
    ext k
    have hk : ω' k.1 ∈ ({ω k.1} : Set (Fin (s + 1))) := hω' k.1 k.2
    exact congr_arg Fin.val (mem_singleton_iff.mp hk)
  have h1 := cantorBranchLimit_mem_cantorInterval hβ hs ω N
  have h2 := cantorBranchLimit_mem_cantorInterval hβ hs ω' N
  rw [hagree] at h2
  rw [mem_cantorInterval_iff] at h1 h2
  change dist (cantorBranchLimit β s ω') (cantorBranchLimit β s ω) < ε
  rw [Real.dist_eq, abs_lt]
  have hstep := cantorStepLen_le_inv_pow hβ s N
  constructor <;> linarith

/-- Every point of `uniformCantorSet β s` is the branch limit of a unique infinite address. -/
theorem range_cantorBranchLimit {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) : range (cantorBranchLimit β s) = uniformCantorSet β s := by
  apply Subset.antisymm
  · rintro _ ⟨ω, rfl⟩
    exact cantorBranchLimit_mem hβ hs ω
  · intro x hx
    have hw : ∀ n : ℕ, ∃ w : Fin n → Fin (s + 1), x ∈ cantorInterval β s n w := fun n ↦
      mem_uniformCantorStage_iff.mp (mem_uniformCantorSet_iff.mp hx n)
    choose w hw_mem using hw
    have hcompat : ∀ n : ℕ, Fin.init (w (n + 1)) = w n := by
      intro n
      by_contra hne
      have hdisj := pairwiseDisjoint_cantorInterval hβ hs n hne
      exact Set.disjoint_left.mp hdisj (cantorInterval_subset_init hβ hs n _ (hw_mem (n + 1)))
        (hw_mem n)
    let ω : ℕ → Fin (s + 1) := fun n ↦ w (n + 1) (Fin.last n)
    have hprefix : ∀ n : ℕ, (fun k : Fin n ↦ ω k.1) = w n := by
      intro n
      induction n with
      | zero => ext k; exact Fin.elim0 k
      | succ m ih =>
          ext k
          exact Fin.val_eq_of_eq (Fin.lastCases
            (motive := fun k : Fin (m + 1) ↦ (fun i : Fin (m + 1) ↦ ω i.1) k = w (m + 1) k)
            rfl (fun j ↦ (congr_fun ih j).trans (congr_fun (hcompat m) j).symm) k)
    refine ⟨ω, ?_⟩
    have h1 := cantorBranchLimit_mem_cantorInterval hβ hs ω
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp (tendsto_inv_pow_succ_zero hs)).2 ε hε)
    have hN' := hN N le_rfl
    have hm1 := h1 N
    have hm2 := hprefix N ▸ hw_mem N
    rw [mem_cantorInterval_iff] at hm1 hm2
    rw [Real.dist_eq, abs_le]
    have hstep := cantorStepLen_le_inv_pow hβ s N
    constructor <;> linarith

/-- Homeomorphism `(ℕ → Fin (s + 1)) ≃ₜ uniformCantorSet β s`. -/
noncomputable def cantorBranchHomeomorph {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) : (ℕ → Fin (s + 1)) ≃ₜ uniformCantorSet β s :=
  let e : (ℕ → Fin (s + 1)) ≃ uniformCantorSet β s :=
    Equiv.ofBijective (fun ω ↦ ⟨cantorBranchLimit β s ω, cantorBranchLimit_mem hβ hs ω⟩)
      ⟨fun _ _ h ↦ cantorBranchLimit_injective hβ hs (congr_arg Subtype.val h),
        fun ⟨x, hx⟩ ↦ by
          rcases (range_cantorBranchLimit hβ hs ▸ hx) with ⟨ω, rfl⟩
          exact ⟨ω, rfl⟩⟩
  (Continuous.homeoOfEquivCompactToT2
    (f := e) ((continuous_cantorBranchLimit hβ hs).subtype_mk _))

private theorem isClopen_preimage_cantorInterval {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l)
    {s : ℕ} (hs : 1 ≤ s) (n : ℕ) (w : Fin n → Fin (s + 1)) :
    IsClopen ((Subtype.val : uniformCantorSet β s → ℝ) ⁻¹' cantorInterval β s n w) := by
  have hcompl : ((Subtype.val : uniformCantorSet β s → ℝ) ⁻¹' cantorInterval β s n w)ᶜ =
      (Subtype.val : uniformCantorSet β s → ℝ) ⁻¹'
        (⋃ (w' : Fin n → Fin (s + 1)) (_ : w' ≠ w), cantorInterval β s n w') := by
    ext ⟨x, hx⟩
    simp only [mem_compl_iff, mem_preimage, mem_iUnion]
    refine ⟨fun hnot ↦ ?_, fun ⟨w', hne, hw'⟩ hw ↦
      Set.disjoint_left.mp (pairwiseDisjoint_cantorInterval hβ hs n hne) hw' hw⟩
    rcases mem_uniformCantorStage_iff.mp (mem_uniformCantorSet_iff.mp hx n) with ⟨w', hw'⟩
    exact ⟨w', fun heq ↦ hnot (heq ▸ hw'), hw'⟩
  refine ⟨(isClosed_cantorInterval β s n w).preimage continuous_subtype_val, ?_⟩
  rw [← isClosed_compl_iff, hcompl]
  exact (isClosed_iUnion_of_finite fun w' ↦
    isClosed_iUnion_of_finite fun _ ↦ isClosed_cantorInterval β s n w').preimage
    continuous_subtype_val

/-- Every Uniform Cantor set has zero topological dimension (`ZeroDimensionalSpace`). -/
theorem zeroDimensionalSpace_uniformCantorSet {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l)
    {s : ℕ} (hs : 1 ≤ s) : ZeroDimensionalSpace (uniformCantorSet β s) := by
  refine zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.mpr
    (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hV ↦ hV.isOpen)
      fun ⟨x, hx⟩ U hxU hUo ↦ ?_)
  rcases Metric.isOpen_iff.mp hUo ⟨x, hx⟩ hxU with ⟨ε, hε, hball⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp (tendsto_inv_pow_succ_zero hs)).2 ε hε)
  have hN' := hN N le_rfl
  rcases mem_uniformCantorStage_iff.mp (mem_uniformCantorSet_iff.mp hx N) with ⟨w, hw⟩
  refine ⟨(Subtype.val : uniformCantorSet β s → ℝ) ⁻¹' cantorInterval β s N w,
    isClopen_preimage_cantorInterval hβ hs N w, hw, fun ⟨y, hy⟩ hyw ↦ hball ?_⟩
  change dist y x < ε
  rw [mem_cantorInterval_iff] at hw
  rw [mem_preimage, mem_cantorInterval_iff] at hyw
  rw [Real.dist_eq, abs_lt]
  have hstep := cantorStepLen_le_inv_pow hβ s N
  constructor <;> linarith

/-- Every Uniform Cantor set is totally disconnected. -/
theorem isTotallyDisconnected_uniformCantorSet {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l)
    {s : ℕ} (hs : 1 ≤ s) : IsTotallyDisconnected (uniformCantorSet β s) := by
  have : ZeroDimensionalSpace (uniformCantorSet β s) :=
    zeroDimensionalSpace_uniformCantorSet hβ hs
  intro t ht hconn x hx y hy
  by_contra hne
  have hopen_compl : IsOpen ({(⟨y, ht hy⟩ : uniformCantorSet β s)}ᶜ) :=
    isClosed_singleton.isOpen_compl
  obtain ⟨U, hUclopen, hxU, hUsub⟩ :=
    exists_isClopen_mem_of_isOpen hopen_compl
      (mem_compl_singleton_iff.mpr
        fun (h : (⟨x, ht hx⟩ : uniformCantorSet β s) = ⟨y, ht hy⟩) ↦ hne (congr_arg Subtype.val h))
  have hyU : (⟨y, ht hy⟩ : uniformCantorSet β s) ∉ U := fun hmem ↦ hUsub hmem rfl
  rcases isOpen_induced_iff.mp hUclopen.isOpen with ⟨V₁, hV₁o, hV₁U⟩
  rcases isOpen_induced_iff.mp hUclopen.compl.isOpen with ⟨V₂, hV₂o, hV₂U⟩
  have hcov : t ⊆ V₁ ∪ V₂ := by
    intro z hz'
    by_cases hzU : (⟨z, ht hz'⟩ : uniformCantorSet β s) ∈ U
    · left
      rw [← hV₁U] at hzU
      exact hzU
    · right
      have hzUc : (⟨z, ht hz'⟩ : uniformCantorSet β s) ∈ Uᶜ := hzU
      rw [← hV₂U] at hzUc
      exact hzUc
  have hne₁ : (t ∩ V₁).Nonempty := ⟨x, hx, by rwa [← hV₁U] at hxU⟩
  have hne₂ : (t ∩ V₂).Nonempty := ⟨y, hy, by
    have hyUc : (⟨y, ht hy⟩ : uniformCantorSet β s) ∈ Uᶜ := hyU
    rwa [← hV₂U] at hyUc⟩
  obtain ⟨z, hzt, hz₁, hz₂⟩ := hconn V₁ V₂ hV₁o hV₂o hcov hne₁ hne₂
  have hz₁' : (⟨z, ht hzt⟩ : uniformCantorSet β s) ∈ U := hV₁U ▸ hz₁
  have hz₂' : (⟨z, ht hzt⟩ : uniformCantorSet β s) ∈ Uᶜ := hV₂U ▸ hz₂
  exact hz₂' hz₁'

/-- Every Uniform Cantor set is nowhere dense in $\mathbb{R}$. -/
theorem isNowhereDense_uniformCantorSet {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) : IsNowhereDense (uniformCantorSet β s) := by
  rw [IsNowhereDense, (isClosed_uniformCantorSet β s).closure_eq]
  ext x
  simp only [mem_empty_iff_false, iff_false]
  intro hx
  rcases Metric.isOpen_iff.mp isOpen_interior x hx with ⟨ε, hε, hball⟩
  have hsub : Metric.ball x ε ⊆ uniformCantorSet β s := hball.trans interior_subset
  have hsubsing := isTotallyDisconnected_uniformCantorSet hβ hs (Metric.ball x ε) hsub
    (convex_ball x ε).isPreconnected
  have hmem1 : x ∈ Metric.ball x ε := Metric.mem_ball_self hε
  have hmem2 : x + ε / 2 ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have heq := hsubsing hmem1 hmem2
  linarith

/-- Every Uniform Cantor set has cardinality of the continuum $\mathfrak{c}$. -/
theorem mk_uniformCantorSet {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ} (hs : 1 ≤ s) :
    #(uniformCantorSet β s) = 𝔠 := by
  rw [← Cardinal.mk_congr (cantorBranchHomeomorph hβ hs).toEquiv, Cardinal.mk_pi,
    Cardinal.prod_const, Cardinal.mk_fintype, Fintype.card_fin, Cardinal.mk_nat]
  simp only [Cardinal.lift_natCast, Cardinal.lift_aleph0]
  exact Cardinal.nat_power_aleph0 (n := s + 1) (by omega)

/-- Every Uniform Cantor set is uncountable. -/
theorem uncountable_uniformCantorSet {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) : ¬ (uniformCantorSet β s).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, mk_uniformCantorSet hβ hs, not_le]
  exact Cardinal.aleph0_lt_continuum

/-- Every Uniform Cantor set contains a point in the open unit interval $(0, 1)$. -/
theorem exists_mem_uniformCantorSet_Ioo {β : ℕ → ℝ} {l : ℝ} (hβ : IsRemovingSeq β l) {s : ℕ}
    (hs : 1 ≤ s) : ∃ x ∈ uniformCantorSet β s, x ∈ Ioo (0 : ℝ) 1 := by
  have hsub : uniformCantorSet β s \ {0, 1} ⊆ Ioo (0 : ℝ) 1 := by
    intro x ⟨hxC, hx01⟩
    have h01 := uniformCantorSet_subset_unit hβ hs hxC
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx01
    exact ⟨lt_of_le_of_ne h01.1 (Ne.symm hx01.1), lt_of_le_of_ne h01.2 hx01.2⟩
  have hne : (uniformCantorSet β s \ {0, 1}).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact uncountable_uniformCantorSet hβ hs ((Set.toFinite _).countable.mono hempty)
  rcases hne with ⟨x, hx⟩
  exact ⟨x, hx.1, hsub hx⟩

/-- Equation (`three`): the geometric removing sequence
$\beta_n(s, \beta, l) = ((s + 1)\beta)^{n-1} (1 - (s + 1)\beta)(1 - l)$ for $n \ge 1$. -/
noncomputable def geometricRemovingSeq (s : ℕ) (β l : ℝ) (n : ℕ) : ℝ :=
  ((s + 1 : ℝ) * β) ^ (n - 1) * (1 - (s + 1 : ℝ) * β) * (1 - l)

/-- Definitional formula for `geometricRemovingSeq`. -/
theorem geometricRemovingSeq_def (s : ℕ) (β l : ℝ) (n : ℕ) :
    geometricRemovingSeq s β l n =
      ((s + 1 : ℝ) * β) ^ (n - 1) * (1 - (s + 1 : ℝ) * β) * (1 - l) := by rfl

/-- Evaluation of `geometricRemovingSeq` at `n + 1`. -/
@[simp] theorem geometricRemovingSeq_succ (s : ℕ) (β l : ℝ) (n : ℕ) :
    geometricRemovingSeq s β l (n + 1) =
      ((s + 1 : ℝ) * β) ^ n * (1 - (s + 1 : ℝ) * β) * (1 - l) := by rfl

/-- For $s \ge 1$, $0 < \beta < \frac{1}{s+1}$, and $0 \le l < 1$, `geometricRemovingSeq s β l` is a
valid removing sequence with limit measure $l$. -/
theorem isRemovingSeq_geometricRemovingSeq {s : ℕ} {β l : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1 / (s + 1 : ℝ)) (hl0 : 0 ≤ l) (hl1 : l < 1) :
    IsRemovingSeq (geometricRemovingSeq s β l) l := by
  have hs1 : (0 : ℝ) < s + 1 := by positivity
  have hr0 : 0 ≤ (s + 1 : ℝ) * β := mul_nonneg (le_of_lt hs1) (le_of_lt hβ0)
  have hr_pos : 0 < (s + 1 : ℝ) * β := mul_pos hs1 hβ0
  have hr1 : (s + 1 : ℝ) * β < 1 := by
    have := (mul_lt_mul_iff_of_pos_left hs1).mpr hβ1
    rwa [mul_one_div_cancel (ne_of_gt hs1)] at this
  have hgeom : Summable (fun n : ℕ ↦ ((s + 1 : ℝ) * β) ^ n) :=
    summable_geometric_of_lt_one hr0 hr1
  refine ⟨fun n ↦ ?_, ?_, ?_, hl0, hl1⟩
  · simp only [geometricRemovingSeq_succ]
    exact mul_pos (mul_pos (pow_pos hr_pos n) (sub_pos.mpr hr1)) (sub_pos.mpr hl1)
  · simpa [geometricRemovingSeq_succ, mul_assoc] using
      hgeom.mul_right ((1 - (s + 1 : ℝ) * β) * (1 - l))
  · simp only [geometricRemovingSeq_succ, mul_assoc]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1, ← mul_assoc,
      inv_mul_cancel₀ (sub_ne_zero.mpr (ne_of_gt hr1)), one_mul]

/-- Closed-form remaining measure $r_n = l + (1 - l)((s + 1)\beta)^n$ for the geometric removing
sequence. -/
theorem removingRem_geometricRemovingSeq (s : ℕ) {β : ℝ} (hβ1 : β < 1 / (s + 1 : ℝ))
    (l : ℝ) (n : ℕ) :
    removingRem (geometricRemovingSeq s β l) n =
      l + (1 - l) * ((s + 1 : ℝ) * β) ^ n := by
  have hs1 : (0 : ℝ) < s + 1 := by positivity
  have hr1 : (s + 1 : ℝ) * β < 1 := by
    have := (mul_lt_mul_iff_of_pos_left hs1).mpr hβ1
    rwa [mul_one_div_cancel (ne_of_gt hs1)] at this
  have hne : (s + 1 : ℝ) * β ≠ 1 := ne_of_lt hr1
  simp only [removingRem, geometricRemovingSeq_succ]
  have hsum : ∑ k ∈ Finset.range n,
      ((s + 1 : ℝ) * β) ^ k * (1 - (s + 1 : ℝ) * β) * (1 - l) =
      (1 - ((s + 1 : ℝ) * β) ^ n) * (1 - l) := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, geom_sum_eq hne]
    field_simp [sub_ne_zero.mpr hne]
    ring
  rw [hsum]
  ring

/-- When $l = 0$, the stage-$n$ interval length of the geometric Uniform Cantor set simplifies to
$\delta_n = \beta^n$. -/
theorem cantorStepLen_geometricRemovingSeq_zero (s : ℕ) {β : ℝ} (hβ1 : β < 1 / (s + 1 : ℝ))
    (n : ℕ) :
    cantorStepLen (geometricRemovingSeq s β 0) s n = β ^ n := by
  have hs1 : (s + 1 : ℝ) ≠ 0 := by positivity
  rw [cantorStepLen, removingRem_geometricRemovingSeq s hβ1 0 n]
  simp [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero n hs1)]

/-- Specialization to the classical middle-third Cantor set ($s = 1$, $\beta = 1/3$, $l = 0$):
$\beta_n = \frac{2^n}{2 \cdot 3^n}$. -/
theorem geometricRemovingSeq_middleThird (n : ℕ) :
    geometricRemovingSeq 1 (1 / 3 : ℝ) 0 (n + 1) = (2 : ℝ) ^ (n + 1) / (2 * (3 : ℝ) ^ (n + 1)) := by
  simp only [geometricRemovingSeq_succ, Nat.cast_one]
  norm_num [div_pow, pow_succ]
  ring

end Papers.arxiv_2007_07991
