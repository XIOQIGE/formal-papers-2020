module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Hayes, "Quadratic Dynamics Over
   Hyperbolic Numbers", arXiv:2012.03156, https://arxiv.org/abs/2012.03156. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.CantorEngelking
public import Papers.arxiv_2012_03156.Hyperbolic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Real Filled Julia Sets for Quadratic Maps

Formalization of the real filled Julia set
$\mathbf{K}_{\mathbf{R}}(f_c) = \mathbf{K}(f_c) \cap \mathbf{R}$, fixed points
$p_\pm = \frac{1 \pm \sqrt{1 - 4c}}{2}$, and Lemma 2 from Sandra Hayes, *Quadratic Dynamics Over
Hyperbolic Numbers* (`arXiv:2012.03156`), characterizing $\mathbf{K}_{\mathbf{R}}(f_c)$ for
$c < -2$ (a Cantor set inside $[-p_+, p_+]$), $c \in [-2, 1/4]$ (the interval $[-p_+, p_+]$), and
$c > 1/4$ (empty).

## Main declarations

- `Papers.arxiv_2012_03156.realFilledJuliaSet`: the real filled Julia set
  $\mathbf{K}_{\mathbf{R}}(f_c)$ of $f_c(x) = x^2 + c$.
- `Papers.arxiv_2012_03156.realFilledJuliaSet_eq_preimage_complex`:
  $\mathbf{K}_{\mathbf{R}}(f_c) = \mathbf{K}(f_c) \cap \mathbb{R}$.
- `Papers.arxiv_2012_03156.quadFixedPtPlus`,
  `Papers.arxiv_2012_03156.quadFixedPtMinus`,
  `Papers.arxiv_2012_03156.realQuadMap_fixedPt_iff`: fixed points $p_\pm$ of $f_c(x) = x^2 + c$.
- `Papers.arxiv_2012_03156.realFilledJuliaSet_eq_empty_of_gt_quarter`,
  `Papers.arxiv_2012_03156.realFilledJuliaSet_eq_Icc_of_mem_Icc`,
  `Papers.arxiv_2012_03156.isCantorSet_realFilledJuliaSet_of_lt_neg_two`,
  `Papers.arxiv_2012_03156.realFilledJuliaSet_subset_Icc_of_lt_neg_two`: Lemma 2 across all
  three parameter regimes $c > 1/4$, $c \in [-2, 1/4]$, and $c < -2$.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2012_03156

/-! ### 1. Real filled Julia set and fixed points -/

/-- The real filled Julia set $\mathbf{K}_{\mathbf{R}}(f_c)$ of $f_c(x) = x^2 + c$: the set of
real numbers $x$ whose forward orbit $(f_c^n(x))_{n \in \mathbb{N}}$ is bounded in $\mathbb{R}$. -/
def realFilledJuliaSet (c : ℝ) : Set ℝ :=
  {x : ℝ | Bornology.IsBounded (Set.range fun n : ℕ ↦ (realQuadMap c)^[n] x)}

/-- Definitional unfolding of `realFilledJuliaSet`. -/
lemma realFilledJuliaSet_def (c : ℝ) :
    realFilledJuliaSet c =
      {x : ℝ | Bornology.IsBounded (Set.range fun n : ℕ ↦ (realQuadMap c)^[n] x)} := rfl

@[simp, grind =]
lemma mem_realFilledJuliaSet_iff {c x : ℝ} :
    x ∈ realFilledJuliaSet c ↔
      Bornology.IsBounded (Set.range fun n : ℕ ↦ (realQuadMap c)^[n] x) := Iff.rfl

private lemma iterate_quadraticMap_ofReal_realJulia (c x : ℝ) (n : ℕ) :
    (Complex.quadraticMap (c : ℂ))^[n] (x : ℂ) = (((realQuadMap c)^[n] x : ℝ) : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      Complex.quadraticMap_def, realQuadMap_def]
    push_cast; rfl

/-- Characterization $\mathbf{K}_{\mathbf{R}}(f_c) = \mathbf{K}(f_c) \cap \mathbb{R}$. -/
theorem realFilledJuliaSet_eq_preimage_complex (c : ℝ) :
    realFilledJuliaSet c = ((↑) : ℝ → ℂ) ⁻¹' (Complex.quadraticPoly (c : ℂ)).filledJuliaSet := by
  ext x
  rw [mem_realFilledJuliaSet_iff, Set.mem_preimage, Polynomial.mem_filledJuliaSet_iff,
    Complex.eval_quadraticPoly_eq_quadraticMap]
  have hnorm : ∀ n : ℕ, ‖(Complex.quadraticMap (c : ℂ))^[n] (x : ℂ)‖ =
      |(realQuadMap c)^[n] x| := fun n ↦ by
    rw [iterate_quadraticMap_ofReal_realJulia, Complex.norm_real, Real.norm_eq_abs]
  simp only [isBounded_iff_forall_norm_le, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, hnorm, Real.norm_eq_abs]

/-- Forward invariance: `realFilledJuliaSet c` is mapped into itself by `realQuadMap c` and is
equal to its preimage under `realQuadMap c`. -/
lemma mem_realFilledJuliaSet_map_iff {c x : ℝ} :
    realQuadMap c x ∈ realFilledJuliaSet c ↔ x ∈ realFilledJuliaSet c := by
  rw [mem_realFilledJuliaSet_iff, mem_realFilledJuliaSet_iff, isBounded_iff_forall_norm_le,
    isBounded_iff_forall_norm_le]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, Real.norm_eq_abs]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨max C |x|, fun n ↦ ?_⟩
    cases n with
    | zero => simp
    | succ k =>
      rw [Function.iterate_succ_apply]
      exact (hC k).trans (le_max_left C |x|)
  · rintro ⟨C, hC⟩
    exact ⟨C, fun n ↦ by rw [← Function.iterate_succ_apply (realQuadMap c) n x]; exact hC (n + 1)⟩

/-- The positive fixed point $p_+ = \frac{1 + \sqrt{1 - 4c}}{2}$ (real for $c \le 1/4$). -/
noncomputable def quadFixedPtPlus (c : ℝ) : ℝ := (1 + Real.sqrt (1 - 4 * c)) / 2

/-- Definitional unfolding of `quadFixedPtPlus`. -/
lemma quadFixedPtPlus_def (c : ℝ) :
    quadFixedPtPlus c = (1 + Real.sqrt (1 - 4 * c)) / 2 := rfl

/-- The second real fixed point $p_- = \frac{1 - \sqrt{1 - 4c}}{2}$ (real for $c \le 1/4$). -/
noncomputable def quadFixedPtMinus (c : ℝ) : ℝ := (1 - Real.sqrt (1 - 4 * c)) / 2

/-- Definitional unfolding of `quadFixedPtMinus`. -/
lemma quadFixedPtMinus_def (c : ℝ) :
    quadFixedPtMinus c = (1 - Real.sqrt (1 - 4 * c)) / 2 := rfl

/-- Defining fixed-point equations $(p_\pm)^2 + c = p_\pm$ when $c \le 1/4$. -/
lemma quadFixedPt_eq {c : ℝ} (hc : c ≤ 1 / 4) :
    realQuadMap c (quadFixedPtPlus c) = quadFixedPtPlus c ∧
      realQuadMap c (quadFixedPtMinus c) = quadFixedPtMinus c := by
  have hsq : Real.sqrt (1 - 4 * c) ^ 2 = 1 - 4 * c := Real.sq_sqrt (by linarith)
  constructor
  · rw [realQuadMap_def, quadFixedPtPlus_def]
    linear_combination hsq / 4
  · rw [realQuadMap_def, quadFixedPtMinus_def]
    linear_combination hsq / 4

/-- Characterization of real fixed points of $f_c(x) = x^2 + c$:
for $c \le 1/4$, the fixed points are precisely $p_+$ and $p_-$ (coinciding at $1/2$ when
$c = 1/4$); for $c > 1/4$, $f_c$ has no real fixed points. -/
theorem realQuadMap_fixedPt_iff (c x : ℝ) :
    (c ≤ 1 / 4 → (realQuadMap c x = x ↔ x = quadFixedPtPlus c ∨ x = quadFixedPtMinus c)) ∧
      (c = 1 / 4 → quadFixedPtPlus c = 1 / 2 ∧ quadFixedPtMinus c = 1 / 2) ∧
      (1 / 4 < c → realQuadMap c x ≠ x) := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_, fun hc h ↦ ?_⟩
  · have hsq : Real.sqrt (1 - 4 * c) ^ 2 = 1 - 4 * c := Real.sq_sqrt (by linarith)
    have hfac : realQuadMap c x - x = (x - quadFixedPtPlus c) * (x - quadFixedPtMinus c) := by
      rw [realQuadMap_def, quadFixedPtPlus_def, quadFixedPtMinus_def]
      linear_combination hsq / 4
    rw [← sub_eq_zero, hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · subst hc
    simp [quadFixedPtPlus_def, quadFixedPtMinus_def]
  · rw [realQuadMap_def] at h
    nlinarith [sq_nonneg (x - 1 / 2)]

/-- For $c \le 1/4$, the positive fixed point $p_+$ belongs to $\mathbf{K}_{\mathbf{R}}(f_c)$. -/
lemma quadFixedPtPlus_mem_realFilledJuliaSet {c : ℝ} (hc : c ≤ 1 / 4) :
    quadFixedPtPlus c ∈ realFilledJuliaSet c := by
  rw [mem_realFilledJuliaSet_iff, isBounded_iff_forall_norm_le]
  refine ⟨|quadFixedPtPlus c|, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hfix : (realQuadMap c)^[n] (quadFixedPtPlus c) = quadFixedPtPlus c := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, (quadFixedPt_eq hc).1]
  change |(realQuadMap c)^[n] (quadFixedPtPlus c)| ≤ |quadFixedPtPlus c|
  rw [hfix]

/-- Symmetry of $\mathbf{K}_{\mathbf{R}}(f_c)$ under negation $x \mapsto -x$. -/
lemma neg_mem_realFilledJuliaSet_iff {c x : ℝ} :
    -x ∈ realFilledJuliaSet c ↔ x ∈ realFilledJuliaSet c := by
  have heven : realQuadMap c (-x) = realQuadMap c x := by
    rw [realQuadMap_def, realQuadMap_def, neg_sq]
  rw [← mem_realFilledJuliaSet_map_iff, heven, mem_realFilledJuliaSet_map_iff]

/-- For $c \le 1/4$, $-p_+$ also belongs to $\mathbf{K}_{\mathbf{R}}(f_c)$. -/
lemma neg_quadFixedPtPlus_mem_realFilledJuliaSet {c : ℝ} (hc : c ≤ 1 / 4) :
    -quadFixedPtPlus c ∈ realFilledJuliaSet c :=
  neg_mem_realFilledJuliaSet_iff.mpr (quadFixedPtPlus_mem_realFilledJuliaSet hc)

/-- Lower bound $1/2 \le p_+$ for any parameter $c \in \mathbb{R}$ (with real interpretation when
$c \le 1/4$). -/
lemma quadFixedPtPlus_ge_half (c : ℝ) : 1 / 2 ≤ quadFixedPtPlus c := by
  rw [quadFixedPtPlus_def]
  linarith [Real.sqrt_nonneg (1 - 4 * c)]

/-- Strict bound $2 < p_+$ whenever $c < -2$. -/
lemma two_lt_quadFixedPtPlus {c : ℝ} (hc : c < -2) : 2 < quadFixedPtPlus c := by
  rw [quadFixedPtPlus_def]
  have hlt : (3 : ℝ) < Real.sqrt (1 - 4 * c) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  linarith

/-! ### 2. Escape outside `[-p_+, p_+]` and when `c > 1/4` -/

/-- Whenever $|x| > p_+$ and $c \le 1/4$, the forward orbit of $x$ under $f_c$ diverges to
$+\infty$, so $x \notin \mathbf{K}_{\mathbf{R}}(f_c)$. -/
private lemma realQuadMap_escape_of_gt_quadFixedPtPlus {c x : ℝ} (hc : c ≤ 1 / 4)
    (hx : quadFixedPtPlus c < |x|) :
    Filter.Tendsto (fun n : ℕ ↦ (realQuadMap c)^[n] x) Filter.atTop Filter.atTop := by
  set p := quadFixedPtPlus c
  have hp_pos : 1 / 2 ≤ p := quadFixedPtPlus_ge_half c
  have hp_fix : p ^ 2 + c = p := (quadFixedPt_eq hc).1
  set x₁ : ℝ := realQuadMap c x
  have hx₁_gt : p < x₁ := by
    change p < realQuadMap c x
    rw [realQuadMap_def]
    nlinarith [sq_abs x]
  set δ : ℝ := x₁ - p
  have hδ : 0 < δ := sub_pos.mpr hx₁_gt
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hgrow : ∀ n : ℕ, p + δ + (n : ℝ) * δ ^ 2 ≤ (realQuadMap c)^[n + 1] x := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
      change p + (x₁ - p) ≤ x₁
      linarith
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set y := (realQuadMap c)^[n + 1] x
      have hy_sub : δ ≤ y - p := by
        have hnn : (0 : ℝ) ≤ (n : ℝ) * δ ^ 2 := by positivity
        linarith
      have hy_ge : p ≤ y := by linarith
      have hstep : δ ^ 2 ≤ realQuadMap c y - y := by
        have hid : realQuadMap c y - y = (y - p) ^ 2 + (2 * p - 1) * (y - p) := by
          rw [realQuadMap_def]; linarith
        rw [hid]
        have hsq : δ ^ 2 ≤ (y - p) ^ 2 := pow_le_pow_left₀ hδ.le hy_sub 2
        have hnonneg2 : 0 ≤ (2 * p - 1) * (y - p) := mul_nonneg (by linarith) (by linarith)
        linarith
      push_cast
      linarith
  have htend : Filter.Tendsto (fun n : ℕ ↦ p + δ + (n : ℝ) * δ ^ 2) Filter.atTop Filter.atTop :=
    tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hδ2)
  have htend_shift : Filter.Tendsto (fun n : ℕ ↦ (realQuadMap c)^[n + 1] x)
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hgrow htend
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp htend_shift

/-- For $c \le 1/4$, every point in $\mathbf{K}_{\mathbf{R}}(f_c)$ lies in $[-p_+, p_+]$. -/
lemma realFilledJuliaSet_subset_Icc {c : ℝ} (hc : c ≤ 1 / 4) :
    realFilledJuliaSet c ⊆ Set.Icc (-quadFixedPtPlus c) (quadFixedPtPlus c) := by
  intro x hx
  rw [Set.mem_Icc, ← abs_le]
  by_contra hgt
  push Not at hgt
  have htend := realQuadMap_escape_of_gt_quadFixedPtPlus hc hgt
  rw [mem_realFilledJuliaSet_iff, isBounded_iff_forall_norm_le] at hx
  obtain ⟨M, hM⟩ := hx
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop M)
  have hMN := hM ((realQuadMap c)^[N] x) ⟨N, rfl⟩
  rw [Real.norm_eq_abs] at hMN
  linarith [le_abs_self ((realQuadMap c)^[N] x), hN N le_rfl]

/-- **Lemma 2 (case $c > 1/4$)**: If $c > 1/4$, then $\mathbf{K}_{\mathbf{R}}(f_c) = \emptyset$. -/
theorem realFilledJuliaSet_eq_empty_of_gt_quarter {c : ℝ} (hc : 1 / 4 < c) :
    realFilledJuliaSet c = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  set δ : ℝ := c - 1 / 4
  have hδ : 0 < δ := sub_pos.mpr hc
  have hgrow : ∀ n : ℕ, x + (n : ℝ) * δ ≤ (realQuadMap c)^[n] x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', realQuadMap_def, Nat.cast_succ]
      have hsq : 0 ≤ ((realQuadMap c)^[n] x - 1 / 2) ^ 2 := sq_nonneg _
      have hstep : δ ≤ (realQuadMap c)^[n] x ^ 2 + c - (realQuadMap c)^[n] x := by
        dsimp [δ]; linarith
      linarith
  rw [mem_realFilledJuliaSet_iff, isBounded_iff_forall_norm_le] at hx
  obtain ⟨M, hM⟩ := hx
  obtain ⟨N, hN⟩ := exists_nat_gt ((M - x) / δ)
  have hMN := hM ((realQuadMap c)^[N] x) ⟨N, rfl⟩
  rw [Real.norm_eq_abs] at hMN
  have hmul : M - x < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  linarith [le_abs_self ((realQuadMap c)^[N] x), hgrow N]

/-! ### 3. Parameter regime `c ∈ [-2, 1/4]` -/

/-- **Lemma 2 (case $c \in [-2, 1/4]$)**: If $c \in [-2, 1/4]$, then
$\mathbf{K}_{\mathbf{R}}(f_c) = [-p_+, p_+]$. -/
theorem realFilledJuliaSet_eq_Icc_of_mem_Icc {c : ℝ} (hc : c ∈ Set.Icc (-2 : ℝ) (1 / 4)) :
    realFilledJuliaSet c = Set.Icc (-quadFixedPtPlus c) (quadFixedPtPlus c) := by
  refine Set.Subset.antisymm (realFilledJuliaSet_subset_Icc hc.2) fun x hx ↦ ?_
  set p := quadFixedPtPlus c
  have hp_pos : 1 / 2 ≤ p := quadFixedPtPlus_ge_half c
  have hp_fix : p ^ 2 + c = p := (quadFixedPt_eq hc.2).1
  have hc_ge_neg_p : -p ≤ c := by
    have h4p2 : (2 * p - 1) ^ 2 = 1 - 4 * c := by
      have : p ^ 2 = p - c := by linarith
      nlinarith
    rcases le_or_gt c (-1 / 2) with hc12 | hc12
    · have h4c : 0 ≤ (2 * p - 1) ^ 2 - (-(2 * c + 1)) ^ 2 := by
        rw [h4p2]
        nlinarith [hc.1]
      have hnonneg1 : 0 ≤ 2 * p - 1 := by linarith
      have hnonneg2 : 0 ≤ -(2 * c + 1) := by linarith
      have hle : -(2 * c + 1) ≤ 2 * p - 1 := by nlinarith
      linarith
    · linarith
  have hmaps : ∀ y ∈ Set.Icc (-p) p, realQuadMap c y ∈ Set.Icc (-p) p := fun y hy ↦ by
    rw [Set.mem_Icc] at hy ⊢
    rw [realQuadMap_def]
    constructor
    · nlinarith [sq_nonneg y]
    · nlinarith [sq_nonneg (p - y)]
  have hinv : ∀ n : ℕ, (realQuadMap c)^[n] x ∈ Set.Icc (-p) p := fun n ↦ by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact hmaps _ ih
  rw [mem_realFilledJuliaSet_iff, isBounded_iff_forall_norm_le]
  refine ⟨p, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Real.norm_eq_abs, abs_le]
  exact hinv n

/-! ### 4. Parameter regime `c < -2`: Cantor set inside `[-p_+, p_+]` -/

/-- When $c < -2$, the real filled Julia set is contained in $[-p_+, p_+]$. -/
theorem realFilledJuliaSet_subset_Icc_of_lt_neg_two {c : ℝ} (hc : c < -2) :
    realFilledJuliaSet c ⊆ Set.Icc (-quadFixedPtPlus c) (quadFixedPtPlus c) :=
  realFilledJuliaSet_subset_Icc (by linarith)

/-- When $c < -2$, `realFilledJuliaSet c` is compact (closed subset of $[-p_+, p_+]$). -/
private lemma isCompact_realFilledJuliaSet_of_lt_neg_two {c : ℝ} (hc : c < -2) :
    IsCompact (realFilledJuliaSet c) := by
  have hsub := realFilledJuliaSet_subset_Icc_of_lt_neg_two hc
  set p := quadFixedPtPlus c
  have heq : realFilledJuliaSet c = ⋂ n : ℕ,
      (fun x : ℝ ↦ (realQuadMap c)^[n] x) ⁻¹' Set.Icc (-p) p := by
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro hx n
      have hiter : (realQuadMap c)^[n] x ∈ realFilledJuliaSet c := by
        induction n with
        | zero => simpa using hx
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact mem_realFilledJuliaSet_map_iff.mpr ih
      exact hsub hiter
    · intro hx
      rw [mem_realFilledJuliaSet_iff, isBounded_iff_forall_norm_le]
      refine ⟨p, ?_⟩
      rintro _ ⟨n, rfl⟩
      rw [Real.norm_eq_abs, abs_le]
      exact hx n
  have hcont : ∀ n : ℕ, Continuous (fun x : ℝ ↦ (realQuadMap c)^[n] x) := fun n ↦ by
    induction n with
    | zero => exact continuous_id
    | succ n ih =>
      simp only [Function.iterate_succ_apply', realQuadMap_def]
      exact (ih.pow 2).add continuous_const
  have hclosed : IsClosed (realFilledJuliaSet c) := by
    rw [heq]
    exact isClosed_iInter fun n ↦ isClosed_Icc.preimage (hcont n)
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

/-- Metric expansion in arcsin coordinates `φ(x) = arcsin (x / p_+)` for `c < -2` on
`[q, p_+]` and `[-p_+, -q]`, where `q = √(-c - p_+) ∈ (0, p_+)`. -/
private lemma arcsin_expansion_of_lt_neg_two {c : ℝ} (hc : c < -2) :
    let p := quadFixedPtPlus c
    let q := Real.sqrt (-c - p)
    0 < q ∧ q < p ∧
      (∀ x ∈ realFilledJuliaSet c, q ≤ |x| ∧ |x| ≤ p) ∧
      (∀ ⦃u v : ℝ⦄, q ≤ u → u ≤ v → v ≤ p →
        2 * |Real.arcsin (v / p) - Real.arcsin (u / p)| ≤
          |Real.arcsin (realQuadMap c v / p) - Real.arcsin (realQuadMap c u / p)|) ∧
      (∀ ⦃u v : ℝ⦄, -p ≤ u → u ≤ v → v ≤ -q →
        2 * |Real.arcsin (v / p) - Real.arcsin (u / p)| ≤
          |Real.arcsin (realQuadMap c v / p) - Real.arcsin (realQuadMap c u / p)|) := by
  intro p q
  have hc_le : c ≤ 1 / 4 := by linarith
  have hp_gt2 : 2 < p := two_lt_quadFixedPtPlus hc
  have hp_pos : 0 < p := by linarith
  have hp_fix : p ^ 2 + c = p := (quadFixedPt_eq hc_le).1
  have hq2_pos : 0 < -c - p := by
    have : p ^ 2 - 2 * p = -c - p := by linarith
    nlinarith
  have hq2_lt_p2 : -c - p < p ^ 2 := by
    have : p ^ 2 - (-c - p) = 2 * p := by linarith
    linarith
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hq2_pos
  have hq_sq : q ^ 2 = -c - p := Real.sq_sqrt hq2_pos.le
  have hq_lt_p : q < p := by
    by_contra hle; push Not at hle
    have hsq : p ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hp_pos.le hle 2
    linarith
  have hmem_abs : ∀ x ∈ realFilledJuliaSet c, q ≤ |x| ∧ |x| ≤ p := fun x hx ↦ by
    refine ⟨?_, abs_le.mpr (realFilledJuliaSet_subset_Icc_of_lt_neg_two hc hx)⟩
    have hx1 : realQuadMap c x ∈ realFilledJuliaSet c := mem_realFilledJuliaSet_map_iff.mpr hx
    have h1 := (realFilledJuliaSet_subset_Icc_of_lt_neg_two hc hx1).1
    rw [realQuadMap_def] at h1
    have hsq : q ^ 2 ≤ |x| ^ 2 := by rw [sq_abs]; linarith
    nlinarith [sq_nonneg (|x| - q), abs_nonneg x]
  have hpos_branch : ∀ ⦃u v : ℝ⦄, q ≤ u → u ≤ v → v ≤ p →
      2 * |Real.arcsin (v / p) - Real.arcsin (u / p)| ≤
        |Real.arcsin (realQuadMap c v / p) - Real.arcsin (realQuadMap c u / p)| := by
    intro u v hu huv hv
    rcases eq_or_lt_of_le huv with rfl | huv_lt
    · simp
    let φ : ℝ → ℝ := fun x ↦ Real.arcsin (x / p)
    let ψ : ℝ → ℝ := fun x ↦ Real.arcsin (realQuadMap c x / p)
    have hmaps_quad : ∀ x ∈ Set.Icc u v, realQuadMap c x ∈ Set.Icc (-p) p := fun x hx ↦ by
      rw [Set.mem_Icc] at hx ⊢
      have hx_lo : q ≤ x := hu.trans hx.1
      have hx_hi : x ≤ p := hx.2.trans hv
      rw [realQuadMap_def]
      constructor
      · have hq2 : q ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hq_pos.le hx_lo 2
        linarith
      · have hx2 : x ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (hq_pos.le.trans hx_lo) hx_hi 2
        linarith
    have hstep_open : ∀ a b : ℝ, q < a → a < b → b < p →
        2 * (φ b - φ a) ≤ ψ b - ψ a := fun a b ha hab hb ↦ by
      have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
        (Real.continuous_arcsin.comp (continuous_id.div_const p)).continuousOn
      have hψ_cont : ContinuousOn ψ (Set.Icc a b) :=
        (Real.continuous_arcsin.comp
          (((continuous_id.pow 2).add continuous_const).div_const p)).continuousOn
      let φ' : ℝ → ℝ := fun x ↦ (1 / Real.sqrt (1 - (x / p) ^ 2)) * (1 / p)
      let ψ' : ℝ → ℝ := fun x ↦ (1 / Real.sqrt (1 - (realQuadMap c x / p) ^ 2)) * (2 * x / p)
      have hφ_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt φ (φ' x) x := fun x hx ↦ by
        have hx_pos : 0 < x := lt_trans (lt_trans hq_pos ha) hx.1
        have hx_lt : x < p := lt_trans hx.2 hb
        have h1 : x / p ≠ -1 := by
          intro h
          have : x = -p := by
            have := congrArg (· * p) h
            field_simp [hp_pos.ne'] at this; linarith
          linarith
        have h2 : x / p ≠ 1 := by
          intro h
          have : x = p := by
            have := congrArg (· * p) h
            field_simp [hp_pos.ne'] at this; linarith
          linarith
        have hd_in : HasDerivAt (fun t : ℝ ↦ t / p) (1 / p) x :=
          (hasDerivAt_id x).div_const p
        exact (Real.hasDerivAt_arcsin h1 h2).comp x hd_in
      have hψ_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt ψ (ψ' x) x := fun x hx ↦ by
        have hx_gt_q : q < x := lt_trans ha hx.1
        have hx_lt_p : x < p := lt_trans hx.2 hb
        have hfx_gt : -p < realQuadMap c x := by
          rw [realQuadMap_def]
          have hq2_lt : q ^ 2 < x ^ 2 := by nlinarith
          linarith
        have hfx_lt : realQuadMap c x < p := by
          rw [realQuadMap_def]
          have hx2_lt : x ^ 2 < p ^ 2 := by nlinarith
          linarith
        have h1 : realQuadMap c x / p ≠ -1 := by
          intro h
          have : realQuadMap c x = -p := by
            have := congrArg (· * p) h
            field_simp [hp_pos.ne'] at this; linarith
          linarith
        have h2 : realQuadMap c x / p ≠ 1 := by
          intro h
          have : realQuadMap c x = p := by
            have := congrArg (· * p) h
            field_simp [hp_pos.ne'] at this; linarith
          linarith
        have hd_in : HasDerivAt (fun t : ℝ ↦ realQuadMap c t / p) (2 * x / p) x := by
          have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + c) (2 * x) x := by
            simpa using ((hasDerivAt_pow 2 x).add_const c)
          simpa [realQuadMap_def] using hd_sq.div_const p
        exact (Real.hasDerivAt_arcsin h1 h2).comp x hd_in
      obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope ψ ψ' hab hψ_cont hψ_deriv
        φ φ' hφ_cont hφ_deriv
      have hξ_gt_q : q < ξ := ha.trans hξ.1
      have hξ_lt_p : ξ < p := hξ.2.trans hb
      have hξ_pos : 0 < ξ := hq_pos.trans hξ_gt_q
      have hA_pos : 0 < 1 - (ξ / p) ^ 2 := by
        have : (ξ / p) ^ 2 < 1 := by
          rw [div_pow, div_lt_one (pow_pos hp_pos 2)]
          nlinarith
        linarith
      have hB_pos : 0 < ξ ^ 2 - q ^ 2 := by nlinarith
      have hid : 1 - (realQuadMap c ξ / p) ^ 2 = (1 - (ξ / p) ^ 2) * (ξ ^ 2 - q ^ 2) := by
        rw [realQuadMap_def]
        have hc_eq : c = p - p ^ 2 := by linarith
        have hq_eq : q ^ 2 = p ^ 2 - 2 * p := by linarith
        rw [hc_eq, hq_eq]
        field_simp [hp_pos.ne']
        ring
      have hsqrt_id : Real.sqrt (1 - (realQuadMap c ξ / p) ^ 2) =
          Real.sqrt (1 - (ξ / p) ^ 2) * Real.sqrt (ξ ^ 2 - q ^ 2) := by
        rw [hid, Real.sqrt_mul hA_pos.le]
      have hB_lt_ξ2 : Real.sqrt (ξ ^ 2 - q ^ 2) < ξ := by
        rw [Real.sqrt_lt' hξ_pos]
        nlinarith [pow_pos hq_pos 2]
      have hsqrt_B_pos : 0 < Real.sqrt (ξ ^ 2 - q ^ 2) := Real.sqrt_pos.mpr hB_pos
      have hsqrt_A_pos : 0 < Real.sqrt (1 - (ξ / p) ^ 2) := Real.sqrt_pos.mpr hA_pos
      have hder_cmp : 2 * φ' ξ < ψ' ξ := by
        dsimp [φ', ψ']
        rw [← realQuadMap_def, hsqrt_id]
        have hpos_den : 0 < Real.sqrt (1 - (ξ / p) ^ 2) * p := mul_pos hsqrt_A_pos hp_pos
        have hmul_pos : 2 * Real.sqrt (ξ ^ 2 - q ^ 2) < 2 * ξ := by linarith
        have h1 : 2 * ((1 / Real.sqrt (1 - (ξ / p) ^ 2)) * (1 / p)) =
            2 * (1 / (Real.sqrt (1 - (ξ / p) ^ 2) * p)) := by ring
        have h2 : (1 / (Real.sqrt (1 - (ξ / p) ^ 2) * Real.sqrt (ξ ^ 2 - q ^ 2))) *
            (2 * ξ / p) =
            (2 * ξ / Real.sqrt (ξ ^ 2 - q ^ 2)) *
              (1 / (Real.sqrt (1 - (ξ / p) ^ 2) * p)) := by ring
        rw [h1, h2]
        have h2_lt_ratio : 2 < 2 * ξ / Real.sqrt (ξ ^ 2 - q ^ 2) := by
          rw [lt_div_iff₀ hsqrt_B_pos]
          linarith
        exact mul_lt_mul_of_pos_right h2_lt_ratio (one_div_pos.mpr hpos_den)
      have hφ_pos : 0 < φ' ξ := by
        dsimp [φ']
        positivity
      have hφ_diff_pos : 0 < φ b - φ a := by
        dsimp [φ]
        have hlt := Real.arcsin_lt_arcsin (by rw [le_div_iff₀ hp_pos]; linarith)
          (div_lt_div_of_pos_right hab hp_pos) (by rw [div_le_one hp_pos]; linarith)
        linarith
      have hmul_eq : (φ b - φ a) * ψ' ξ = (ψ b - ψ a) * φ' ξ := hratio
      have hlt_mul : 2 * (φ b - φ a) * φ' ξ < (ψ b - ψ a) * φ' ξ := by
        nlinarith
      exact (lt_of_mul_lt_mul_right hlt_mul hφ_pos.le).le
    let d : ℝ := (v - u) / 4
    have hd_pos : 0 < d := by dsimp [d]; linarith
    let aseq : ℕ → ℝ := fun n ↦ u + (v - u) / (n + 4)
    let bseq : ℕ → ℝ := fun n ↦ v - (v - u) / (n + 4)
    have hstep_n : ∀ n : ℕ, 2 * (φ (bseq n) - φ (aseq n)) ≤ ψ (bseq n) - ψ (aseq n) := fun n ↦ by
      have hn4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_pos : 0 < (v - u) / ((n : ℝ) + 4) := by positivity
      have hdiv_lt : (v - u) / ((n : ℝ) + 4) ≤ d := by
        dsimp [d]
        exact div_le_div_of_nonneg_left (by linarith) (by norm_num) hn4
      have ha_gt : q < aseq n := by dsimp [aseq]; linarith
      have hb_lt : bseq n < p := by dsimp [bseq]; linarith
      have hab_lt : aseq n < bseq n := by dsimp [aseq, bseq]; dsimp [d] at hdiv_lt; linarith
      exact hstep_open (aseq n) (bseq n) ha_gt hab_lt hb_lt
    have htend_zero : Filter.Tendsto (fun n : ℕ ↦ (v - u) / ((n : ℝ) + 4))
        Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ha_tend : Filter.Tendsto aseq Filter.atTop (𝓝 u) := by
      simpa [aseq] using tendsto_const_nhds.add htend_zero
    have hb_tend : Filter.Tendsto bseq Filter.atTop (𝓝 v) := by
      simpa [bseq] using tendsto_const_nhds.sub htend_zero
    have hφ_cont_all : Continuous φ := Real.continuous_arcsin.comp (continuous_id.div_const p)
    have hψ_cont_all : Continuous ψ :=
      Real.continuous_arcsin.comp (((continuous_id.pow 2).add continuous_const).div_const p)
    have hlhs_tend : Filter.Tendsto (fun n : ℕ ↦ 2 * (φ (bseq n) - φ (aseq n)))
        Filter.atTop (𝓝 (2 * (φ v - φ u))) :=
      tendsto_const_nhds.mul ((hφ_cont_all.continuousAt.tendsto.comp hb_tend).sub
        (hφ_cont_all.continuousAt.tendsto.comp ha_tend))
    have hrhs_tend : Filter.Tendsto (fun n : ℕ ↦ ψ (bseq n) - ψ (aseq n))
        Filter.atTop (𝓝 (ψ v - ψ u)) :=
      (hψ_cont_all.continuousAt.tendsto.comp hb_tend).sub
        (hψ_cont_all.continuousAt.tendsto.comp ha_tend)
    have hle_diff : 2 * (φ v - φ u) ≤ ψ v - ψ u :=
      le_of_tendsto_of_tendsto' hlhs_tend hrhs_tend hstep_n
    have hφ_nonneg : 0 ≤ φ v - φ u :=
      sub_nonneg.mpr (Real.arcsin_le_arcsin (div_le_div_of_nonneg_right huv hp_pos.le))
    have hψ_nonneg : 0 ≤ ψ v - ψ u := by linarith
    change 2 * |φ v - φ u| ≤ |ψ v - ψ u|
    rw [abs_of_nonneg hφ_nonneg, abs_of_nonneg hψ_nonneg]
    exact hle_diff
  have hneg_branch : ∀ ⦃u v : ℝ⦄, -p ≤ u → u ≤ v → v ≤ -q →
      2 * |Real.arcsin (v / p) - Real.arcsin (u / p)| ≤
        |Real.arcsin (realQuadMap c v / p) - Real.arcsin (realQuadMap c u / p)| := by
    intro u v hu huv hv
    have h := hpos_branch (u := -v) (v := -u) (by linarith) (by linarith) (by linarith)
    have heven : ∀ x : ℝ, realQuadMap c (-x) = realQuadMap c x := fun x ↦ by
      rw [realQuadMap_def, realQuadMap_def, neg_sq]
    rw [heven, heven] at h
    have h1 : |Real.arcsin (-u / p) - Real.arcsin (-v / p)| =
        |Real.arcsin (v / p) - Real.arcsin (u / p)| := by
      rw [neg_div, neg_div, Real.arcsin_neg, Real.arcsin_neg]
      have : -Real.arcsin (u / p) - -Real.arcsin (v / p) =
          Real.arcsin (v / p) - Real.arcsin (u / p) := by ring
      rw [this]
    rw [h1, abs_sub_comm (Real.arcsin (realQuadMap c u / p))] at h
    exact h
  exact ⟨hq_pos, hq_lt_p, hmem_abs, hpos_branch, hneg_branch⟩

/-- **Lemma 2 (case $c < -2$)**: If $c < -2$, then $\mathbf{K}_{\mathbf{R}}(f_c)$ is a Cantor set
contained in $[-p_+, p_+]$. -/
theorem isCantorSet_realFilledJuliaSet_of_lt_neg_two {c : ℝ} (hc : c < -2) :
    Descriptive.IsCantorSet (realFilledJuliaSet c) := by
  have hc_le : c ≤ 1 / 4 := by linarith
  set p := quadFixedPtPlus c
  set q := Real.sqrt (-c - p)
  have harc := arcsin_expansion_of_lt_neg_two hc
  have hq_pos : 0 < q := harc.1
  have hq_lt_p : q < p := harc.2.1
  have hp_pos : 0 < p := hq_pos.trans hq_lt_p
  have hmem_abs := harc.2.2.1
  have hpos_branch := harc.2.2.2.1
  have hneg_branch := harc.2.2.2.2
  have hne : (realFilledJuliaSet c).Nonempty := ⟨p, quadFixedPtPlus_mem_realFilledJuliaSet hc_le⟩
  have hcomp : IsCompact (realFilledJuliaSet c) := isCompact_realFilledJuliaSet_of_lt_neg_two hc
  have hiter_mem : ∀ x ∈ realFilledJuliaSet c, ∀ n : ℕ,
      (realQuadMap c)^[n] x ∈ realFilledJuliaSet c := fun x hx n ↦ by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact mem_realFilledJuliaSet_map_iff.mpr ih
  have hIcc_branch : ∀ ⦃a b : ℝ⦄, Set.Icc a b ⊆ realFilledJuliaSet c → a ≤ b →
      (q ≤ a ∧ b ≤ p) ∨ (-p ≤ a ∧ b ≤ -q) := fun {a b} hab hle ↦ by
    have ha := hmem_abs a (hab ⟨le_rfl, hle⟩)
    have hb := hmem_abs b (hab ⟨hle, le_rfl⟩)
    rcases le_or_gt 0 a with ha0 | ha0
    · left
      have ha_abs : |a| = a := abs_of_nonneg ha0
      have hb_abs : |b| = b := abs_of_nonneg (ha0.trans hle)
      exact ⟨ha_abs ▸ ha.1, hb_abs ▸ hb.2⟩
    · rcases le_or_gt 0 b with hb0 | hb0
      · exfalso
        have h0mem : (0 : ℝ) ∈ Set.Icc a b := ⟨ha0.le, hb0⟩
        have h0abs := hmem_abs 0 (hab h0mem)
        simp only [abs_zero] at h0abs
        linarith
      · right
        have ha_abs : |a| = -a := abs_of_neg ha0
        have hb_abs : |b| = -b := abs_of_neg hb0
        exact ⟨by linarith [ha.2], by linarith [hb.1]⟩
  have htot : IsTotallyDisconnected (realFilledJuliaSet c) := by
    intro S hSK hSconn
    by_cases hSne : S.Nonempty
    · intro x hxS y hyS
      wlog hxy : x ≤ y generalizing x y
      · exact (this hyS hxS (le_of_not_ge hxy)).symm
      have hIcc_S : Set.Icc x y ⊆ S := hSconn.Icc_subset hxS hyS
      have hIcc_K : Set.Icc x y ⊆ realFilledJuliaSet c := hIcc_S.trans hSK
      have hiter_Icc : ∀ n : ℕ, ∃ a b : ℝ, a ≤ b ∧
          (realQuadMap c)^[n] '' Set.Icc x y = Set.Icc a b ∧
          Set.Icc a b ⊆ realFilledJuliaSet c ∧
          (2 : ℝ) ^ n * |Real.arcsin (y / p) - Real.arcsin (x / p)| ≤
            |Real.arcsin (b / p) - Real.arcsin (a / p)| := by
        intro n
        induction n with
        | zero =>
          exact ⟨x, y, hxy, by simp, hIcc_K, by simp⟩
        | succ n ih =>
          obtain ⟨a, b, hab, himg, hsub_K, hlen⟩ := ih
          have hbr := hIcc_branch hsub_K hab
          have hcont_f : Continuous (realQuadMap c) :=
            (continuous_id.pow 2).add continuous_const
          have hsub_img : ((realQuadMap c) '' Set.Icc a b) ⊆ realFilledJuliaSet c := by
            rintro _ ⟨z, hz, rfl⟩
            exact mem_realFilledJuliaSet_map_iff.mpr (hsub_K hz)
          rcases hbr with ⟨ha_q, hb_p⟩ | ⟨ha_np, hb_nq⟩
          · refine ⟨realQuadMap c a, realQuadMap c b, ?_, ?_, ?_, ?_⟩
            · rw [realQuadMap_def, realQuadMap_def]
              have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (hq_pos.le.trans ha_q) hab 2
              linarith
            · rw [Function.iterate_succ', Set.image_comp, himg]
              refine Set.Subset.antisymm ?_ ?_
              · rintro _ ⟨z, hz, rfl⟩
                rw [Set.mem_Icc] at hz ⊢
                rw [realQuadMap_def, realQuadMap_def, realQuadMap_def]
                have h1 : a ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (hq_pos.le.trans ha_q) hz.1 2
                have h2 : z ^ 2 ≤ b ^ 2 :=
                  pow_le_pow_left₀ (hq_pos.le.trans (ha_q.trans hz.1)) hz.2 2
                exact ⟨by linarith, by linarith⟩
              · intro w hw
                have hconn : IsConnected ((realQuadMap c) '' Set.Icc a b) :=
                  (isConnected_Icc hab).image _ hcont_f.continuousOn
                exact hconn.isPreconnected.Icc_subset
                  ⟨a, ⟨le_rfl, hab⟩, rfl⟩ ⟨b, ⟨hab, le_rfl⟩, rfl⟩ hw
            · intro w hw
              have hconn : IsConnected ((realQuadMap c) '' Set.Icc a b) :=
                (isConnected_Icc hab).image _ hcont_f.continuousOn
              exact hsub_img (hconn.isPreconnected.Icc_subset
                ⟨a, ⟨le_rfl, hab⟩, rfl⟩ ⟨b, ⟨hab, le_rfl⟩, rfl⟩ hw)
            · have hstep := hpos_branch ha_q hab hb_p
              rw [pow_succ', mul_assoc]
              linarith
          · refine ⟨realQuadMap c b, realQuadMap c a, ?_, ?_, ?_, ?_⟩
            · rw [realQuadMap_def, realQuadMap_def]
              have : b ^ 2 ≤ a ^ 2 := by nlinarith
              linarith
            · rw [Function.iterate_succ', Set.image_comp, himg]
              refine Set.Subset.antisymm ?_ ?_
              · rintro _ ⟨z, hz, rfl⟩
                rw [Set.mem_Icc] at hz ⊢
                rw [realQuadMap_def, realQuadMap_def, realQuadMap_def]
                have h1 : b ^ 2 ≤ z ^ 2 := by nlinarith
                have h2 : z ^ 2 ≤ a ^ 2 := by nlinarith
                exact ⟨by linarith, by linarith⟩
              · intro w hw
                have hconn : IsConnected ((realQuadMap c) '' Set.Icc a b) :=
                  (isConnected_Icc hab).image _ hcont_f.continuousOn
                exact hconn.isPreconnected.Icc_subset
                  ⟨b, ⟨hab, le_rfl⟩, rfl⟩ ⟨a, ⟨le_rfl, hab⟩, rfl⟩ hw
            · intro w hw
              have hconn : IsConnected ((realQuadMap c) '' Set.Icc a b) :=
                (isConnected_Icc hab).image _ hcont_f.continuousOn
              exact hsub_img (hconn.isPreconnected.Icc_subset
                ⟨b, ⟨hab, le_rfl⟩, rfl⟩ ⟨a, ⟨le_rfl, hab⟩, rfl⟩ hw)
            · have hstep := hneg_branch ha_np hab hb_nq
              rw [abs_sub_comm (Real.arcsin (realQuadMap c a / p)), pow_succ', mul_assoc]
              linarith
      have hbound : ∀ n : ℕ, (2 : ℝ) ^ n * |Real.arcsin (y / p) - Real.arcsin (x / p)| ≤
          Real.pi := fun n ↦ by
        obtain ⟨a, b, _, _, _, hlen⟩ := hiter_Icc n
        have ha_mem := Real.arcsin_mem_Icc (a / p)
        have hb_mem := Real.arcsin_mem_Icc (b / p)
        have hdiff_le : |Real.arcsin (b / p) - Real.arcsin (a / p)| ≤ Real.pi := by
          rw [abs_le]
          constructor <;> linarith [ha_mem.1, ha_mem.2, hb_mem.1, hb_mem.2]
        exact hlen.trans hdiff_le
      have hdiff0 : |Real.arcsin (y / p) - Real.arcsin (x / p)| = 0 := by
        by_contra hne0
        have hpos_d : 0 < |Real.arcsin (y / p) - Real.arcsin (x / p)| :=
          lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne0)
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.pi /
          |Real.arcsin (y / p) - Real.arcsin (x / p)|) (by norm_num : (1 : ℝ) < 2)
        have hmul : Real.pi < (2 : ℝ) ^ n * |Real.arcsin (y / p) - Real.arcsin (x / p)| :=
          (div_lt_iff₀ hpos_d).mp hn
        linarith [hbound n]
      have harc_eq : Real.arcsin (x / p) = Real.arcsin (y / p) := by
        linarith [abs_eq_zero.mp hdiff0]
      have hx_bounds := hmem_abs x (hSK hxS)
      have hy_bounds := hmem_abs y (hSK hyS)
      have hxp_mem : x / p ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hp_pos, div_le_one hp_pos]
        exact hx_bounds.2
      have hyp_mem : y / p ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hp_pos, div_le_one hp_pos]
        exact hy_bounds.2
      have hdiv_eq : x / p = y / p :=
        Real.strictMonoOn_arcsin.injOn hxp_mem hyp_mem harc_eq
      calc x = (x / p) * p := by field_simp [hp_pos.ne']
        _ = (y / p) * p := by rw [hdiv_eq]
        _ = y := by field_simp [hp_pos.ne']
    · intro x hx; exact False.elim (hSne ⟨x, hx⟩)
  have hpreperfect : Preperfect (realFilledJuliaSet c) := by
    rw [preperfect_iff_nhds]
    intro x hx U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (p * Real.pi / ε) (by norm_num : (1 : ℝ) < 2)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    have hsmall : p * Real.pi / (2 : ℝ) ^ n < ε := by
      rw [div_lt_iff₀ hpow_pos]
      have := (div_lt_iff₀ hε).mp hn
      linarith
    have hpreimg_step : ∀ {w z' : ℝ}, w ∈ realFilledJuliaSet c → z' ∈ realFilledJuliaSet c →
        realQuadMap c w = z' → ∀ u' ∈ realFilledJuliaSet c,
        u' ≠ z' →
        ∃ u ∈ realFilledJuliaSet c, realQuadMap c u = u' ∧ u ≠ w ∧
          0 < u * w ∧
          2 * |Real.arcsin (u / p) - Real.arcsin (w / p)| ≤
            |Real.arcsin (u' / p) - Real.arcsin (z' / p)| := by
      intro w z' hw hz' hwz u' hu' hne'
      have hu'abs := hmem_abs u' hu'
      have hwabs := hmem_abs w hw
      have hw_ne0 : w ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hwabs; linarith
      have hp_fix : p ^ 2 + c = p := (quadFixedPt_eq hc_le).1
      have hq2 : q ^ 2 = -c - p := Real.sq_sqrt (by
        have : 2 < p := two_lt_quadFixedPtPlus hc
        nlinarith)
      have hu'_ge_neg_p : -p ≤ u' := (abs_le.mp hu'abs.2).1
      have hr_sq_pos : 0 < u' - c := by
        nlinarith [pow_pos hq_pos 2]
      have hr_pos : 0 < Real.sqrt (u' - c) := Real.sqrt_pos.mpr hr_sq_pos
      set r : ℝ := Real.sqrt (u' - c)
      have hr_sq : r ^ 2 = u' - c := Real.sq_sqrt hr_sq_pos.le
      let u : ℝ := if 0 < w then r else -r
      have hu_map : realQuadMap c u = u' := by
        rw [realQuadMap_def]
        dsimp [u]
        split_ifs <;> linarith [neg_sq r]
      have hu_mem : u ∈ realFilledJuliaSet c := mem_realFilledJuliaSet_map_iff.mp (hu_map ▸ hu')
      have hu_abs := hmem_abs u hu_mem
      have huw_pos : 0 < u * w := by
        dsimp [u]
        split_ifs with hwp
        · exact mul_pos hr_pos hwp
        · have hwn : w < 0 := lt_of_le_of_ne (le_of_not_gt hwp) hw_ne0
          exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hr_pos) hwn
      have hu_ne_w : u ≠ w := fun heq ↦ hne' (by rw [← hu_map, heq, hwz])
      have hexp : 2 * |Real.arcsin (u / p) - Real.arcsin (w / p)| ≤
          |Real.arcsin (u' / p) - Real.arcsin (z' / p)| := by
        rw [← hu_map, ← hwz]
        by_cases hwp : 0 < w
        · have hu_eq : u = r := by simp [u, hwp]
          have hw_ge : q ≤ w := by
            have := hwabs.1; rwa [abs_of_pos hwp] at this
          have hu_pos : 0 < u := hu_eq ▸ hr_pos
          have hu_ge : q ≤ u := by
            have := hu_abs.1; rwa [abs_of_pos hu_pos] at this
          have hw_le : w ≤ p := by
            have := hwabs.2; rwa [abs_of_pos hwp] at this
          have hu_le : u ≤ p := by
            have := hu_abs.2; rwa [abs_of_pos hu_pos] at this
          rcases le_total u w with huw | hwu
          · simpa [abs_sub_comm] using hpos_branch hu_ge huw hw_le
          · exact hpos_branch hw_ge hwu hu_le
        · have hwn : w < 0 := lt_of_le_of_ne (le_of_not_gt hwp) hw_ne0
          have hu_eq : u = -r := by simp [u, hwp]
          have hu_neg : u < 0 := hu_eq ▸ neg_lt_zero.mpr hr_pos
          have hw_le : w ≤ -q := by
            have := hwabs.1; rw [abs_of_neg hwn] at this; linarith
          have hu_le : u ≤ -q := by
            have := hu_abs.1; rw [abs_of_neg hu_neg] at this; linarith
          have hw_ge : -p ≤ w := by
            have := hwabs.2; rw [abs_of_neg hwn] at this; linarith
          have hu_ge : -p ≤ u := by
            have := hu_abs.2; rw [abs_of_neg hu_neg] at this; linarith
          rcases le_total u w with huw | hwu
          · simpa [abs_sub_comm] using hneg_branch hu_ge huw hw_le
          · exact hneg_branch hw_ge hwu hu_le
      exact ⟨u, hu_mem, hu_map, hu_ne_w, huw_pos, hexp⟩
    have hpull : ∀ (k : ℕ) (w : ℝ), w ∈ realFilledJuliaSet c →
        ∃ y ∈ realFilledJuliaSet c, y ≠ w ∧
          (2 : ℝ) ^ k * |Real.arcsin (y / p) - Real.arcsin (w / p)| ≤ Real.pi := by
      intro k
      induction k with
      | zero =>
        intro w hw
        have hwabs := hmem_abs w hw
        have hw_pos_abs : 0 < |w| := lt_of_lt_of_le hq_pos hwabs.1
        have hw_ne0 : w ≠ 0 := abs_pos.mp hw_pos_abs
        refine ⟨-w, ?_, ?_, ?_⟩
        · have heven : realQuadMap c (-w) = realQuadMap c w := by
            rw [realQuadMap_def, realQuadMap_def, neg_sq]
          exact mem_realFilledJuliaSet_map_iff.mp (heven ▸ mem_realFilledJuliaSet_map_iff.mpr hw)
        · intro heq
          exact hw_ne0 (by linarith)
        · have h1 := Real.arcsin_mem_Icc (-w / p)
          have h2 := Real.arcsin_mem_Icc (w / p)
          simp only [pow_zero, one_mul]
          rw [abs_le]
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      | succ k ih =>
        intro w hw
        obtain ⟨u', hu', hne', hbound'⟩ := ih (realQuadMap c w)
          (mem_realFilledJuliaSet_map_iff.mpr hw)
        obtain ⟨u, hu_mem, hu_map, hu_ne_w, _, hexp⟩ :=
          hpreimg_step hw (mem_realFilledJuliaSet_map_iff.mpr hw) rfl u' hu' hne'
        refine ⟨u, hu_mem, hu_ne_w, ?_⟩
        have hpos2k : (0 : ℝ) ≤ (2 : ℝ) ^ k := pow_nonneg (by norm_num) k
        have h1 : (2 : ℝ) ^ k * (2 * |Real.arcsin (u / p) - Real.arcsin (w / p)|) ≤
            (2 : ℝ) ^ k * |Real.arcsin (u' / p) - Real.arcsin (realQuadMap c w / p)| :=
          mul_le_mul_of_nonneg_left hexp hpos2k
        have h2 := h1.trans hbound'
        rw [pow_succ']
        linarith
    obtain ⟨y, hy_mem, hy_ne, hy_arc⟩ := hpull n x hx
    have hxy_arc : |Real.arcsin (y / p) - Real.arcsin (x / p)| ≤ Real.pi / (2 : ℝ) ^ n :=
      (le_div_iff₀ hpow_pos).mpr (by linarith)
    have hx_abs := hmem_abs x hx
    have hy_abs := hmem_abs y hy_mem
    have hsin_x : Real.sin (Real.arcsin (x / p)) = x / p := by
      apply Real.sin_arcsin
      · rw [le_div_iff₀ hp_pos]; linarith [(abs_le.mp hx_abs.2).1]
      · rw [div_le_one hp_pos]; exact (abs_le.mp hx_abs.2).2
    have hsin_y : Real.sin (Real.arcsin (y / p)) = y / p := by
      apply Real.sin_arcsin
      · rw [le_div_iff₀ hp_pos]; linarith [(abs_le.mp hy_abs.2).1]
      · rw [div_le_one hp_pos]; exact (abs_le.mp hy_abs.2).2
    have hdist_xy : dist y x < ε := by
      rw [Real.dist_eq]
      have hdiv_eq : (y - x) / p =
          Real.sin (Real.arcsin (y / p)) - Real.sin (Real.arcsin (x / p)) := by
        rw [hsin_y, hsin_x]; ring
      have hsin_le := Real.abs_sin_sub_sin_le (Real.arcsin (y / p)) (Real.arcsin (x / p))
      rw [← hdiv_eq, abs_div, abs_of_pos hp_pos] at hsin_le
      have hyx_le : |y - x| ≤ p * |Real.arcsin (y / p) - Real.arcsin (x / p)| := by
        rw [div_le_iff₀ hp_pos] at hsin_le
        linarith
      have hmul_le : p * |Real.arcsin (y / p) - Real.arcsin (x / p)| ≤
          p * (Real.pi / (2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left hxy_arc hp_pos.le
      have hring : p * (Real.pi / (2 : ℝ) ^ n) = p * Real.pi / (2 : ℝ) ^ n := by ring
      linarith
    exact ⟨y, ⟨hball hdist_xy, hy_mem⟩, hy_ne⟩
  exact ⟨hne, hcomp, ⟨hcomp.isClosed, hpreperfect⟩, htot⟩

end Papers.arxiv_2012_03156
