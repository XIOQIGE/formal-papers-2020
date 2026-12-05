module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Uniqueness of a meromorphic
   function and its linear difference polynomial sharing two sets with finite weight",
   arXiv:2009.12854, https://arxiv.org/abs/2009.12854. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.Counting
public import Papers.arxiv_2009_12854.Defs

import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.Milloux
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.Order
import Papers.arxiv_2009_12854.PolyClaims
import Papers.arxiv_2009_12854.Theorem11Case1
import Papers.arxiv_2009_12854.Theorem11Case2
import Papers.arxiv_2009_12854.Theorem11Mobius
import Papers.arxiv_2009_12854.Theorem11RatW

/-!
# Repaired Theorem 1.1 and Corollary 1.1

Combines the `H ≢ 0` elimination (`Theorem11Case1`) and the `H ≡ 0` Möbius subcase analysis
(`Theorem11Case2`) with the set-to-value sharing reduction and transcendence transfer to prove the
repaired uniqueness results `Theorem 1.1` and `Corollary 1.1` from
`main.tex` (`arXiv:2009.12854v1`), together with unconditional
non-degenerate joint-hypothesis witnesses, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2009_12854.sharesSet_polyP_implies_sharesValue_ratW_one`: translates weighted
  set sharing of the zero set of `polyP` into weighted `1`-sharing of `ratW ∘ f` and `ratW ∘ L`.
* `Papers.arxiv_2009_12854.isTranscendental_of_sharesSet_polyP`: deduces transcendence of a
  meromorphic function `L` sharing the zero set of `polyP` (weight `0`) with a transcendental `f`.
* `Papers.arxiv_2009_12854.theorem_1_1_repaired`: repaired `Theorem 1.1` for meromorphic
  transcendental functions when `2 * m + 6 ≤ n`.
* `Papers.arxiv_2009_12854.theorem_1_1_repaired_entire`: sharper entire-function form of
  repaired `Theorem 1.1` when `2 * m + 5 ≤ n`.
* `Papers.arxiv_2009_12854.corollary_1_1_repaired`: repaired `Corollary 1.1` for meromorphic
  transcendental functions and `k`-th forward differences when `2 * m + 6 ≤ n`.
* `Papers.arxiv_2009_12854.corollary_1_1_repaired_entire`: sharper entire-function form of
  repaired `Corollary 1.1` when `2 * m + 5 ≤ n`.
* `Papers.arxiv_2009_12854.theorem_1_1_repaired_nonvacuous`,
  `Papers.arxiv_2009_12854.corollary_1_1_repaired_nonvacuous`: unconditional non-degenerate
  joint-hypothesis witnesses.

## Source correspondence

* `main.tex` (`arXiv:2009.12854v1`):
  - Lines 135--141: repaired `Theorem 1.1` (meromorphic and entire forms).
  - Lines 142--144: repaired `Corollary 1.1` (meromorphic and entire forms).
  - Section 3: assembly of Case 1 (`H ≢ 0`) and Case 2 (`H ≡ 0`).
-/

public section

open Filter Function MeasureTheory MeromorphicOn Metric Polynomial Real Set Topology
open ValueDistribution
open scoped fwdDiff

namespace Papers.arxiv_2009_12854

section SetSharingAndTranscendence

private lemma polyP_natDegree_and_card {a b c d : ℂ} {n m : ℕ}
    (hp : IsPolyParamsCorrected a b c d n m) :
    (polyP a b c d n m).natDegree = n ∧ polyP a b c d n m ≠ 0 ∧
      (polyP a b c d n m).roots.toFinset.card = n := by
  classical
  rcases (isPolyParamsCorrected_def a b c d n m).mp hp with ⟨hm1, h2mn, _, ha0, hb0, _, _, _, _, _⟩
  have hP_eq : polyP a b c d n m = C a * X ^ n + denPoly b c d m :=
    Polynomial.funext fun z ↦ by
      rw [polyP_eval, eval_add, eval_mul, eval_C, eval_pow, eval_X, denPoly_eval]; ring
  have hlead : (C a * X ^ n : ℂ[X]).natDegree = n := natDegree_C_mul_X_pow n a ha0
  have hden_deg := (denPoly_natDegree (c := c) (d := d) hb0 hm1).1
  have hdeg : (polyP a b c d n m).natDegree = n := by
    rw [hP_eq, natDegree_add_eq_left_of_natDegree_lt (by rw [hlead, hden_deg]; exact h2mn), hlead]
  have hne : polyP a b c d n m ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  have hsum := Multiset.toFinset_sum_count_eq (polyP a b c d n m).roots
  rw [← (IsAlgClosed.splits (polyP a b c d n m)).natDegree_eq_card_roots, hdeg] at hsum
  have hcard : (polyP a b c d n m).roots.toFinset.card = n := by
    calc (polyP a b c d n m).roots.toFinset.card
        = ∑ _ζ ∈ (polyP a b c d n m).roots.toFinset, 1 := Finset.card_eq_sum_ones _
      _ = ∑ ζ ∈ (polyP a b c d n m).roots.toFinset, (polyP a b c d n m).roots.count ζ := by
          refine Finset.sum_congr rfl fun ζ hζ ↦ ?_
          have hroot : (polyP a b c d n m).eval ζ = 0 := by
            simpa [Multiset.mem_toFinset, mem_roots hne, IsRoot] using hζ
          rw [Polynomial.count_roots, (polyP_simple_zeros_of_isPolyParamsCorrected hp hroot).2]
      _ = n := hsum
  exact ⟨hdeg, hne, hcard⟩

private lemma polyP_denPoly_disjoint_roots {a b c d : ℂ} {n m : ℕ}
    (hp : IsPolyParamsCorrected a b c d n m) {ζ : ℂ}
    (hPζ : (polyP a b c d n m).eval ζ = 0) : (denPoly b c d m).eval ζ ≠ 0 := fun hDζ ↦ by
  rcases (isPolyParamsCorrected_def a b c d n m).mp hp with ⟨hm1, h2mn, _, ha0, _, _, hd0, _, _, _⟩
  rw [polyP_eval] at hPζ; rw [denPoly_eval] at hDζ
  have haz : a * ζ ^ n = 0 := by linear_combination hPζ - hDζ
  have hζ0 : ζ = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp haz).resolve_left ha0)
  rw [hζ0, zero_pow (by omega), zero_pow (by omega)] at hDζ
  simp [hd0] at hDζ

private lemma ratW_one_multiplicity {a b c d : ℂ} {n m : ℕ}
    (hp : IsPolyParamsCorrected a b c d n m) {g : ℂ → ℂ} (hg : IsTranscendental g) (z : ℂ) :
    let G : ℂ → ℂ := fun w ↦ ratW a b c d n m (g w)
    let S_P : Finset ℂ := (polyP a b c d n m).roots.toFinset
    (∀ ζ ∈ S_P, 0 < valueMultiplicity g (ζ : WithTop ℂ) z →
      valueMultiplicity G 1 z = valueMultiplicity g (ζ : WithTop ℂ) z) ∧
    ((∀ ζ ∈ S_P, valueMultiplicity g (ζ : WithTop ℂ) z = 0) → valueMultiplicity G 1 z = 0) := by
  classical
  rcases (isPolyParamsCorrected_def a b c d n m).mp hp with ⟨hm1, h2mn, _, _, hb0, _, _, _, _, _⟩
  obtain ⟨hP_deg, hP_ne, _⟩ := polyP_natDegree_and_card hp
  obtain ⟨hD_deg, hD_ne⟩ := denPoly_natDegree (c := c) (d := d) hb0 hm1
  intro G S_P
  have hGm : Meromorphic G := (ratW_characteristic_and_transcendental hp hg).1
  have hsub_cod : (fun w ↦ G w - 1) =ᶠ[codiscrete ℂ]
      fun w ↦ -((polyP a b c d n m).eval (g w)) / (denPoly b c d m).eval (g w) := by
    filter_upwards [codiscrete_polynomial_comp_ne_zero hD_ne hg.meromorphic
      hg.not_eventuallyEq_codiscrete_const] with w hw
    have hw' : b * g w ^ (2 * m) + c * g w ^ m + d ≠ 0 := by simpa [denPoly_eval] using hw
    simpa [G, denPoly_eval] using ratW_sub_one_eq a b c d n m hw'
  have hord_G1 : meromorphicOrderAt (fun w ↦ G w - 1) z =
      meromorphicOrderAt (fun w ↦ (polyP a b c d n m).eval (g w)) z -
        meromorphicOrderAt (fun w ↦ (denPoly b c d m).eval (g w)) z := by
    rw [meromorphicOrderAt_congr (hsub_cod.filter_mono (nhdsNE_le_codiscrete z)),
      show (fun w ↦ -((polyP a b c d n m).eval (g w)) / (denPoly b c d m).eval (g w)) =
        (-(fun w ↦ (polyP a b c d n m).eval (g w))) / (fun w ↦ (denPoly b c d m).eval (g w))
        from rfl,
      meromorphicOrderAt_div (meromorphic_polynomial_comp _ hg.meromorphic z).neg
        (meromorphic_polynomial_comp _ hg.meromorphic z),
      ← meromorphicOrderAt_neg]
  have hvm_G1 : valueMultiplicity G 1 z =
    (meromorphicOrderAt (fun w ↦ G w - 1) z).untop₀.toNat := by
    rw [← WithTop.coe_one, valueMultiplicity_coe_eq_zeroMultiplicity, zeroMultiplicity_def,
      divisor_apply (hGm.fun_sub (Meromorphic.const 1)).meromorphicOn (mem_univ z)]
  refine ⟨fun ζ hζ hpos ↦ ?_, fun hall ↦ ?_⟩
  · have hPζ : (polyP a b c d n m).eval ζ = 0 := by
      simpa [S_P, Multiset.mem_toFinset, mem_roots hP_ne, IsRoot] using hζ
    have hDζ : (denPoly b c d m).eval ζ ≠ 0 := polyP_denPoly_disjoint_roots hp hPζ
    have hnp : poleMultiplicity g z = 0 := by
      rw [← valueMultiplicity_top_eq_poleMultiplicity]
      exact valueMultiplicity_eq_zero_of_ne_of_pos hg.meromorphic WithTop.coe_ne_top hpos
    have hP_ord := meromorphicOrderAt_polynomial_comp_of_nonpole hP_ne hg.meromorphic
      hg.not_eventuallyEq_codiscrete_const hnp
    have hD_ord := meromorphicOrderAt_polynomial_comp_of_nonpole hD_ne hg.meromorphic
      hg.not_eventuallyEq_codiscrete_const hnp
    have hsumP : ∑ r ∈ S_P, (polyP a b c d n m).rootMultiplicity r *
        valueMultiplicity g (r : WithTop ℂ) z = valueMultiplicity g (ζ : WithTop ℂ) z := by
      rw [Finset.sum_eq_single ζ (fun r _ hne ↦ by
        rw [valueMultiplicity_eq_zero_of_ne_of_pos hg.meromorphic
          (WithTop.coe_eq_coe.not.mpr hne.symm) hpos, mul_zero])
        (fun h ↦ absurd hζ h),
        (polyP_simple_zeros_of_isPolyParamsCorrected hp hPζ).2, one_mul]
    have hsumD : ∑ δ ∈ (denPoly b c d m).roots.toFinset,
        (denPoly b c d m).rootMultiplicity δ * valueMultiplicity g (δ : WithTop ℂ) z = 0 :=
      Finset.sum_eq_zero fun δ hδ ↦ by
        have hδ_ne : δ ≠ ζ := fun h ↦ by
          have hroot : (denPoly b c d m).eval δ = 0 := by
            simpa [Multiset.mem_toFinset, mem_roots hD_ne, IsRoot] using hδ
          exact hDζ (h ▸ hroot)
        rw [valueMultiplicity_eq_zero_of_ne_of_pos hg.meromorphic
          (WithTop.coe_eq_coe.not.mpr hδ_ne.symm) hpos, mul_zero]
    rw [hvm_G1, hord_G1, hP_ord, hD_ord, hsumP, hsumD, Nat.cast_zero, sub_zero,
      ← WithTop.coe_natCast, WithTop.untop₀_coe, Int.toNat_natCast]
  · by_cases hpg : 0 < poleMultiplicity g z
    · rw [hvm_G1, hord_G1, meromorphicOrderAt_polynomial_comp_at_pole hP_ne hg.meromorphic hpg,
        meromorphicOrderAt_polynomial_comp_at_pole hD_ne hg.meromorphic hpg, hP_deg, hD_deg]
      change (((-((n * poleMultiplicity g z : ℕ) : ℤ) : ℤ) : WithTop ℤ) -
        ((-(2 * m * poleMultiplicity g z : ℕ) : ℤ) : WithTop ℤ)).untop₀.toNat = 0
      rw [← WithTop.LinearOrderedAddCommGroup.coe_sub, WithTop.untop₀_coe]
      have : (2 * m * poleMultiplicity g z : ℕ) ≤ n * poleMultiplicity g z :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have hnp : poleMultiplicity g z = 0 := by omega
      have hsumP : ∑ r ∈ S_P, (polyP a b c d n m).rootMultiplicity r *
          valueMultiplicity g (r : WithTop ℂ) z = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by rw [hall r hr, mul_zero]
      rw [hvm_G1, hord_G1, meromorphicOrderAt_polynomial_comp_of_nonpole hP_ne hg.meromorphic
          hg.not_eventuallyEq_codiscrete_const hnp,
        meromorphicOrderAt_polynomial_comp_of_nonpole hD_ne hg.meromorphic
          hg.not_eventuallyEq_codiscrete_const hnp,
        hsumP, Nat.cast_zero, zero_sub, ← WithTop.coe_natCast]
      change (((-(∑ δ ∈ (denPoly b c d m).roots.toFinset,
        (denPoly b c d m).rootMultiplicity δ * valueMultiplicity g (δ : WithTop ℂ) z : ℕ) : ℤ)
        : WithTop ℤ)).untop₀.toNat = 0
      rw [WithTop.untop₀_coe]
      simp only [Int.toNat_eq_zero, Left.neg_nonpos_iff, Nat.cast_nonneg]

private lemma weightedValuePoints_ratW_one_eq_weightedSetPoints {a b c d : ℂ} {n m : ℕ}
    (hp : IsPolyParamsCorrected a b c d n m) {g : ℂ → ℂ} (hg : IsTranscendental g)
    (k : WithTop ℕ) :
    weightedValuePoints k 1 (fun z ↦ ratW a b c d n m (g z)) =
      weightedSetPoints g
        {w | ∃ ζ : ℂ, w = (ζ : WithTop ℂ) ∧ (polyP a b c d n m).eval ζ = 0} k := by
  classical
  have hP_ne := (polyP_natDegree_and_card hp).2.1
  ext ⟨z, i⟩
  simp only [mem_weightedValuePoints, mem_weightedSetPoints]
  obtain ⟨hpos_eq, hzero_eq⟩ := ratW_one_multiplicity hp hg z
  constructor
  · intro hi
    have hG_pos : 0 < valueMultiplicity (fun w ↦ ratW a b c d n m (g w)) 1 z :=
      (truncatedMult_pos_iff k _).mp ((Nat.zero_le i).trans_lt hi)
    have hex : ∃ ζ ∈ (polyP a b c d n m).roots.toFinset,
        0 < valueMultiplicity g (ζ : WithTop ℂ) z := by
      by_contra! h0
      exact absurd (hzero_eq fun ζ hζ ↦ Nat.eq_zero_of_le_zero (h0 ζ hζ)) hG_pos.ne'
    obtain ⟨ζ, hζ, hζ_pos⟩ := hex
    have hPζ : (polyP a b c d n m).eval ζ = 0 := by
      simpa [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot] using hζ
    refine ⟨(ζ : WithTop ℂ), ⟨ζ, rfl, hPζ⟩, ?_⟩
    rwa [← hpos_eq ζ hζ hζ_pos]
  · rintro ⟨w, ⟨ζ, rfl, hPζ⟩, hi⟩
    have hζ : ζ ∈ (polyP a b c d n m).roots.toFinset := by
      simpa [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot] using hPζ
    have hζ_pos : 0 < valueMultiplicity g (ζ : WithTop ℂ) z :=
      (truncatedMult_pos_iff k _).mp ((Nat.zero_le i).trans_lt hi)
    rwa [hpos_eq ζ hζ hζ_pos]

/-- Weighted set-sharing to value-sharing reduction: if transcendental meromorphic functions
`f` and `L` share the zero set of `polyP a b c d n m` with weight `k` under
`IsPolyParamsCorrected a b c d n m`, then `ratW ∘ f` and `ratW ∘ L` share `(1, k)`. -/
theorem sharesSet_polyP_implies_sharesValue_ratW_one
    {a b c d : ℂ} {n m : ℕ} {f L : ℂ → ℂ} {k : WithTop ℕ}
    (hp : IsPolyParamsCorrected a b c d n m)
    (hf : IsTranscendental f) (hL : IsTranscendental L)
    (hS : SharesSet f L
      {w | ∃ z : ℂ, w = (z : WithTop ℂ) ∧ (polyP a b c d n m).eval z = 0} k) :
    SharesValue (fun z ↦ ratW a b c d n m (f z)) (fun z ↦ ratW a b c d n m (L z)) 1 k := by
  rw [sharesValue_def, weightedValuePoints_ratW_one_eq_weightedSetPoints hp hf k,
    weightedValuePoints_ratW_one_eq_weightedSetPoints hp hL k, ← sharesSet_def]
  exact hS

private lemma exists_notMem_Icc_half_of_hasZeroUpperDensity {E : Set ℝ}
    (hE : HasZeroUpperDensity E) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r → ∃ s ∈ Icc (r / 2) r, s ∉ E := by
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp hE) (1 / 4) (by norm_num)
  refine ⟨max R₁ 2, le_max_right R₁ 2, fun r hr ↦ ?_⟩
  have hr2 : 2 ≤ r := (le_max_right R₁ 2).trans hr
  have hr_pos : 0 < r := by linarith
  have hvol_lt : volume (E ∩ Icc 0 r) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hdist : (volume (E ∩ Icc 0 r)).toReal / r < 1 / 4 := by
    have hd := hR₁ r ((le_max_left R₁ 2).trans hr)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hr_pos.le)] at hd
  by_contra! hall
  have hmeas : ENNReal.ofReal (r / 2) ≤ volume (E ∩ Icc 0 r) := by
    have h1 : volume (Icc (r / 2) r) ≤ volume (E ∩ Icc 0 r) :=
      measure_mono fun x hx ↦ ⟨hall x hx, ⟨by linarith [hx.1], hx.2⟩⟩
    rwa [Real.volume_Icc, show r - r / 2 = r / 2 by ring] at h1
  have hto := ENNReal.toReal_mono hvol_lt hmeas
  rw [ENNReal.toReal_ofReal (by linarith)] at hto
  linarith [(le_div_iff₀ hr_pos).mpr (by linarith : (1 / 2) * r ≤ (volume (E ∩ Icc 0 r)).toReal)]

/-- Transcendence transfer under zero-set sharing: if `f` is transcendental meromorphic, `L` is
meromorphic, and `f, L` share the zero set of `polyP a b c d n m` with weight `0` under
`IsPolyParamsCorrected a b c d n m`, then `L` is also transcendental. -/
theorem isTranscendental_of_sharesSet_polyP
    {a b c d : ℂ} {n m : ℕ} {f L : ℂ → ℂ}
    (hp : IsPolyParamsCorrected a b c d n m)
    (hf : IsTranscendental f) (hL : Meromorphic L)
    (hS : SharesSet f L
      {w | ∃ z : ℂ, w = (z : WithTop ℂ) ∧ (polyP a b c d n m).eval z = 0} 0) :
    IsTranscendental L := by
  classical
  rcases (isPolyParamsCorrected_def a b c d n m).mp hp with ⟨hm1, h2mn, _, _, _, _, _, _, _, _⟩
  obtain ⟨_, hP_ne, hSP_card⟩ := polyP_natDegree_and_card hp
  set S_fin : Finset ℂ := (polyP a b c d n m).roots.toFinset
  have hn3 : 3 ≤ n := by omega
  have hDf_eq_DL : ∑ ζ ∈ S_fin, (targetDivisor f (ζ : WithTop ℂ)).truncate₁ =
      ∑ ζ ∈ S_fin, (targetDivisor L (ζ : WithTop ℂ)).truncate₁ := by
    ext z
    simp only [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    have heval : ∀ {g : ℂ → ℂ}, Meromorphic g →
        (∑ ζ ∈ S_fin, ((targetDivisor g (ζ : WithTop ℂ)).truncate₁) z =
          if ∃ ζ ∈ S_fin, 0 < valueMultiplicity g (ζ : WithTop ℂ) z then (1 : ℤ) else 0) := by
      intro g hg
      split_ifs with hex
      · obtain ⟨ζ₀, hζ₀, hpos⟩ := hex
        rw [Finset.sum_eq_single ζ₀ (fun ζ _ hne ↦ by
          have h0 := valueMultiplicity_eq_zero_of_ne_of_pos hg
            (WithTop.coe_eq_coe.not.mpr hne.symm) hpos
          rw [Function.locallyFinsuppWithin.truncate₁, Function.locallyFinsuppWithin.truncate_apply,
            ← int_cast_valueMultiplicity, h0]; simp)
          (fun h ↦ absurd hζ₀ h)]
        rw [Function.locallyFinsuppWithin.truncate₁, Function.locallyFinsuppWithin.truncate_apply,
          ← int_cast_valueMultiplicity]
        omega
      · push Not at hex
        exact Finset.sum_eq_zero fun ζ hζ ↦ by
          have h0 : valueMultiplicity g (ζ : WithTop ℂ) z = 0 := Nat.eq_zero_of_le_zero (hex ζ hζ)
          rw [Function.locallyFinsuppWithin.truncate₁, Function.locallyFinsuppWithin.truncate_apply,
            ← int_cast_valueMultiplicity, h0]; simp
    rw [heval hf.meromorphic, heval hL]
    have hiff : (∃ ζ ∈ S_fin, 0 < valueMultiplicity f (ζ : WithTop ℂ) z) ↔
        (∃ ζ ∈ S_fin, 0 < valueMultiplicity L (ζ : WithTop ℂ) z) := by
      have hz0 := congrArg (fun A : Set (ℂ × ℕ) ↦ (z, 0) ∈ A) ((sharesSet_def _ _ _ _).mp hS)
      simp only [mem_weightedSetPoints, eq_iff_iff] at hz0
      have hconv : ∀ g : ℂ → ℂ,
          (∃ v ∈ {w | ∃ ζ : ℂ, w = (ζ : WithTop ℂ) ∧ (polyP a b c d n m).eval ζ = 0},
            0 < truncatedMult 0 (valueMultiplicity g v z)) ↔
          (∃ ζ ∈ S_fin, 0 < valueMultiplicity g (ζ : WithTop ℂ) z) := fun g ↦ by
        constructor
        · rintro ⟨_, ⟨ζ, rfl, hPζ⟩, hpos⟩
          exact ⟨ζ, by simpa [S_fin, Multiset.mem_toFinset, mem_roots hP_ne, IsRoot] using hPζ,
            (truncatedMult_pos_iff 0 _).mp hpos⟩
        · rintro ⟨ζ, hζ, hpos⟩
          have hPζ : (polyP a b c d n m).eval ζ = 0 := by
            simpa [S_fin, Multiset.mem_toFinset, mem_roots hP_ne, IsRoot] using hζ
          exact ⟨(ζ : WithTop ℂ), ⟨ζ, rfl, hPζ⟩, (truncatedMult_pos_iff 0 _).mpr hpos⟩
      rw [← hconv f, ← hconv L]
      exact hz0
    simp only [hiff]
  set D_L : Function.locallyFinsupp ℂ ℤ := ∑ ζ ∈ S_fin, (targetDivisor L (ζ : WithTop ℂ)).truncate₁
  have hDL_nn : 0 ≤ D_L := fun z ↦ by
    simp only [D_L, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply,
      Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    exact Finset.sum_nonneg fun ζ _ ↦ by
      rw [Function.locallyFinsuppWithin.truncate₁, Function.locallyFinsuppWithin.truncate_apply]
      exact le_min (targetDivisor_nonneg L _ z) zero_le_one
  have hDL_eval : ∀ (g : ℂ → ℂ) (r : ℝ),
      (∑ ζ ∈ S_fin, (targetDivisor g (ζ : WithTop ℂ)).truncate₁).logCounting r =
        ∑ ζ ∈ S_fin, truncatedLogCounting g (ζ : WithTop ℂ) r := fun g r ↦ by
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun ζ _ ↦ by rw [← reducedCountingFn_eq_truncate,
      reducedCountingFn_def]
  obtain ⟨C, hC⟩ := exists_sum_truncatedLogCounting_le (f := L) (g := L) (S := S_fin) (c := 1)
    fun ζ _ ↦ by
      simpa only [one_mul] using
        exists_truncatedLogCounting_le_characteristic_add hL (ζ : WithTop ℂ)
  obtain ⟨R, hR_sm, hSMT⟩ := secondMainTheorem_isSmallError hf S_fin
  obtain ⟨E, hE, hE_bd⟩ := (isSmallError_def f R).mp hR_sm
  set κ : ℝ := ((n : ℝ) - 2) / 2
  have hκ_pos : 0 < κ := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    dsimp only [κ]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlow_f : ∀ᶠ s in atTop, s ∉ E → κ * characteristic f ⊤ s ≤ D_L.logCounting s := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hSMT, hE_bd κ hκ_pos] with s hs1 hsmt hbd hsE
    have htop_le : truncatedLogCounting f ⊤ s ≤ characteristic f ⊤ s :=
      (truncatedLogCounting_le hs1).trans (le_add_of_nonneg_left (proximity_nonneg s))
    have hRr : R s ≤ κ * characteristic f ⊤ s := (le_abs_self (R s)).trans (hbd hsE)
    have hsum_eq : ∑ ζ ∈ S_fin, truncatedLogCounting f (ζ : WithTop ℂ) s = D_L.logCounting s := by
      rw [← hDL_eval f s, hDf_eq_DL]
    rw [hSP_card, hsum_eq] at hsmt
    dsimp only [κ] at hRr ⊢; linarith
  obtain ⟨R_E, hRE2, hE_int⟩ := exists_notMem_Icc_half_of_hasZeroUpperDensity hE
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hlow_f
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
    (hf.tendsto_characteristic_top_atTop.eventually_ge_atTop (2 * (|C| + 1) / κ))
  have hTL_low : ∀ r : ℝ, max R_E (2 * max (max R₁ R₂) 2) ≤ r →
      ∃ s ∈ Icc (r / 2) r, 2 ≤ s ∧ (κ / (2 * (n : ℝ))) * characteristic f ⊤ s ≤
        characteristic L ⊤ r ∧ 0 < characteristic L ⊤ r := fun r hr ↦ by
    obtain ⟨s, hs_mem, hsE⟩ := hE_int r ((le_max_left _ _).trans hr)
    have hs_ge : max (max R₁ R₂) 2 ≤ s := by
      have h1 : 2 * max (max R₁ R₂) 2 ≤ r := (le_max_right _ _).trans hr
      linarith [hs_mem.1]
    have hs2 : 2 ≤ s := (le_max_right _ _).trans hs_ge
    have hsR₁ : R₁ ≤ s := (le_max_left R₁ R₂).trans ((le_max_left _ 2).trans hs_ge)
    have hsR₂ : R₂ ≤ s := (le_max_right R₁ R₂).trans ((le_max_left _ 2).trans hs_ge)
    have hr1 : 1 ≤ r := by linarith [hs_mem.2]
    have hmono : D_L.logCounting s ≤ D_L.logCounting r :=
      Function.locallyFinsuppWithin.logCounting_mono hDL_nn
        (show (0 : ℝ) < s by linarith) (show (0 : ℝ) < r by linarith) hs_mem.2
    have hup : D_L.logCounting r ≤ (n : ℝ) * characteristic L ⊤ r + C := by
      rw [hDL_eval L r]
      have h1 := hC r hr1; rwa [hSP_card, mul_one] at h1
    have hlow_s := hR₁ s hsR₁ hsE
    have hTf_big : 2 * (|C| + 1) ≤ κ * characteristic f ⊤ s := by
      linarith [(div_le_iff₀ hκ_pos).mp (hR₂ s hsR₂)]
    have hC_le : C ≤ |C| := le_abs_self C
    have hnTL : (κ / 2) * characteristic f ⊤ s ≤ (n : ℝ) * characteristic L ⊤ r := by linarith
    have hTL_pos : 0 < characteristic L ⊤ r := by
      have : 0 < (n : ℝ) * characteristic L ⊤ r := by linarith [abs_nonneg C]
      exact pos_of_mul_pos_right this hn_pos.le
    refine ⟨s, hs_mem, hs2, ?_, hTL_pos⟩
    rw [show κ / (2 * (n : ℝ)) * characteristic f ⊤ s =
        ((κ / 2) * characteristic f ⊤ s) / (n : ℝ) by ring, div_le_iff₀ hn_pos]
    linarith
  rw [isTranscendental_def]
  refine ⟨hL, eventually_atTop.mpr ⟨max R_E (2 * max (max R₁ R₂) 2), fun r hr ↦
    (hTL_low r hr).elim fun _ h ↦ h.2.2.2⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨R₃, hR₃⟩ := (Metric.tendsto_atTop.mp hf.2.2) (ε * κ / (4 * (n : ℝ))) (by positivity)
  obtain ⟨R₄, hR₄⟩ := eventually_atTop.mp hf.2.1
  refine ⟨max (max R_E (2 * max (max R₁ R₂) 2)) (2 * max R₃ R₄), fun r hr ↦ ?_⟩
  obtain ⟨s, hs_mem, hs2, hTL_ge, hTL_pos⟩ := hTL_low r ((le_max_left _ _).trans hr)
  have hs_ge34 : max R₃ R₄ ≤ s := by
    have h1 : 2 * max R₃ R₄ ≤ r := (le_max_right _ _).trans hr
    linarith [hs_mem.1]
  have hTf_pos : 0 < characteristic f ⊤ s := hR₄ s ((le_max_right R₃ R₄).trans hs_ge34)
  have hlog_s : Real.log s / characteristic f ⊤ s < ε * κ / (4 * (n : ℝ)) := by
    have hd := hR₃ s ((le_max_left R₃ R₄).trans hs_ge34)
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hTf_pos.le)] at hd
  have hlog_r : Real.log r ≤ 2 * Real.log s := by
    have h1 : Real.log r ≤ Real.log (2 * s) := Real.log_le_log (by linarith [hs_mem.2])
      (by linarith [hs_mem.1])
    rw [Real.log_mul two_ne_zero (by linarith)] at h1
    linarith [Real.log_le_log zero_lt_two hs2]
  have hquot_le : Real.log r / characteristic L ⊤ r ≤
      (4 * (n : ℝ) / κ) * (Real.log s / characteristic f ⊤ s) := by
    have hden_pos : 0 < (κ / (2 * (n : ℝ))) * characteristic f ⊤ s := by positivity
    calc Real.log r / characteristic L ⊤ r
        ≤ (2 * Real.log s) / ((κ / (2 * (n : ℝ))) * characteristic f ⊤ s) :=
          div_le_div₀ (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ s)]) hlog_r
            hden_pos hTL_ge
      _ = (4 * (n : ℝ) / κ) * (Real.log s / characteristic f ⊤ s) := by
          field_simp [hκ_pos.ne', hn_pos.ne', hTf_pos.ne']; ring
  have hlt_eps : (4 * (n : ℝ) / κ) * (Real.log s / characteristic f ⊤ s) < ε := by
    have hmul := mul_lt_mul_of_pos_left hlog_s (by positivity : (0 : ℝ) < 4 * (n : ℝ) / κ)
    have hcancel : (4 * (n : ℝ) / κ) * (ε * κ / (4 * (n : ℝ))) = ε := by
      field_simp [hκ_pos.ne', hn_pos.ne']
    linarith
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith [hs_mem.2])) hTL_pos.le)]
  exact hquot_le.trans_lt hlt_eps

end SetSharingAndTranscendence

/-! ### Repaired Theorem 1.1 and Corollary 1.1 -/

section RepairedMainResults

private lemma poleMultiplicity_fwdDiff_iter_eq_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_ent : ∀ z : ℂ, poleMultiplicity f z = 0) (p : ℂ) (k : ℕ) :
    Meromorphic ((Δ_[p])^[k] f) ∧ ∀ z : ℂ, poleMultiplicity ((Δ_[p])^[k] f) z = 0 := by
  induction k with
  | zero => exact ⟨hf, hf_ent⟩
  | succ k ih =>
    obtain ⟨hm, hnp⟩ := ih
    have hshift_m : Meromorphic (fun w ↦ ((Δ_[p])^[k] f) (w + p)) := fun z ↦
      MeromorphicAt.comp_analyticAt (g := fun w ↦ w + p) (hm (z + p))
        (analyticAt_id.fun_add analyticAt_const)
    have hstep : (Δ_[p])^[k + 1] f = fun w ↦ ((Δ_[p])^[k] f) (w + p) - ((Δ_[p])^[k] f) w := by
      ext w; rw [Function.iterate_succ_apply']; rfl
    rw [hstep]
    refine ⟨hshift_m.fun_sub hm, fun z ↦ ?_⟩
    rw [poleMultiplicity_eq_zero_iff_nonneg (hshift_m.fun_sub hm) z]
    have h1 : 0 ≤ meromorphicOrderAt (fun w ↦ ((Δ_[p])^[k] f) (w + p)) z := by
      rw [← poleMultiplicity_eq_zero_iff_nonneg hshift_m z, poleMultiplicity_shift]
      exact hnp (z + p)
    have h2 : 0 ≤ meromorphicOrderAt (-((Δ_[p])^[k] f)) z := by
      rw [← meromorphicOrderAt_neg, ← poleMultiplicity_eq_zero_iff_nonneg hm z]
      exact hnp z
    rw [show (fun w ↦ ((Δ_[p])^[k] f) (w + p) - ((Δ_[p])^[k] f) w) =
        (fun w ↦ ((Δ_[p])^[k] f) (w + p)) + -((Δ_[p])^[k] f) from
        funext fun _ ↦ sub_eq_add_neg _ _]
    exact (le_min h1 h2).trans (meromorphicOrderAt_add (hshift_m z) (hm z).neg)

/-- **Repaired Theorem 1.1 (meromorphic functions)** (`\label{t1}`, `main.tex:135--141`):
for a transcendental meromorphic function `f`, admissible linear difference polynomial coefficients
`bL` with `IsLinearDiffCoeffs f bL`, and parameter tuple satisfying `IsPolyParamsCorrected` with
`2 * m + 6 ≤ n`, if `f` and `evalLinearDiffPoly bL cL f` share the zero set of `polyP a b c d n m`
with weight `3` and share `(∞, 0)`, then `f =ᶠ[codiscrete ℂ] evalLinearDiffPoly bL cL f`. -/
theorem theorem_1_1_repaired {a b c d : ℂ} {n m k : ℕ}
    {bL : Fin (k + 1) → ℂ → ℂ} {cL : Fin (k + 1) → ℂ} {f : ℂ → ℂ}
    (hp : IsPolyParamsCorrected a b c d n m) (hn : 2 * m + 6 ≤ n)
    (hf : IsTranscendental f) (hbL : IsLinearDiffCoeffs f bL)
    (hS : SharesSet f (evalLinearDiffPoly bL cL f)
      {w | ∃ z : ℂ, w = (z : WithTop ℂ) ∧ (polyP a b c d n m).eval z = 0} 3)
    (hinf : SharesValue f (evalLinearDiffPoly bL cL f) ⊤ 0) :
    f =ᶠ[codiscrete ℂ] evalLinearDiffPoly bL cL f := by
  have hL_mero : Meromorphic (evalLinearDiffPoly bL cL f) :=
    meromorphic_evalLinearDiffPoly
      (fun j ↦ ((isSmallFunction_def f (bL j)).mp (((isLinearDiffCoeffs_def f bL).mp hbL).1 j)).1)
      cL hf.meromorphic
  have hL_tr : IsTranscendental (evalLinearDiffPoly bL cL f) :=
    isTranscendental_of_sharesSet_polyP hp hf hL_mero (hS.mono zero_le)
  have hFG1 := sharesSet_polyP_implies_sharesValue_ratW_one hp hf hL_tr hS
  have hH := theorem_1_1_case1_fnH_eq_zero hp hn hf hL_tr hFG1 hinf
  exact theorem_1_1_case2 hp (by omega) hf hL_tr (hFG1.mono zero_le) hinf hH

/-- **Repaired Theorem 1.1 (entire functions)** (`\label{t1}`, sharper degree bound):
when `f` and `evalLinearDiffPoly bL cL f` have no poles (`poleMultiplicity · z = 0` everywhere),
the degree requirement lowers to `2 * m + 5 ≤ n` and the `(∞, 0)` sharing hypothesis is
automatic. -/
theorem theorem_1_1_repaired_entire {a b c d : ℂ} {n m k : ℕ}
    {bL : Fin (k + 1) → ℂ → ℂ} {cL : Fin (k + 1) → ℂ} {f : ℂ → ℂ}
    (hp : IsPolyParamsCorrected a b c d n m) (hn : 2 * m + 5 ≤ n)
    (hf : IsTranscendental f) (hbL : IsLinearDiffCoeffs f bL)
    (hS : SharesSet f (evalLinearDiffPoly bL cL f)
      {w | ∃ z : ℂ, w = (z : WithTop ℂ) ∧ (polyP a b c d n m).eval z = 0} 3)
    (hf_ent : ∀ z : ℂ, poleMultiplicity f z = 0)
    (hL_ent : ∀ z : ℂ, poleMultiplicity (evalLinearDiffPoly bL cL f) z = 0) :
    f =ᶠ[codiscrete ℂ] evalLinearDiffPoly bL cL f := by
  have hL_mero : Meromorphic (evalLinearDiffPoly bL cL f) :=
    meromorphic_evalLinearDiffPoly
      (fun j ↦ ((isSmallFunction_def f (bL j)).mp (((isLinearDiffCoeffs_def f bL).mp hbL).1 j)).1)
      cL hf.meromorphic
  have hL_tr : IsTranscendental (evalLinearDiffPoly bL cL f) :=
    isTranscendental_of_sharesSet_polyP hp hf hL_mero (hS.mono zero_le)
  have hFG1 := sharesSet_polyP_implies_sharesValue_ratW_one hp hf hL_tr hS
  have hinf : SharesValue f (evalLinearDiffPoly bL cL f) ⊤ 0 :=
    (sharesValue_zero_iff _ _ ⊤).mpr fun z ↦ by
      simp [valueMultiplicity_top_eq_poleMultiplicity, hf_ent z, hL_ent z]
  have hH := theorem_1_1_case1_fnH_eq_zero_entire hp hn hf hL_tr hf_ent hL_ent hFG1
  exact theorem_1_1_case2 hp hn hf hL_tr (hFG1.mono zero_le) hinf hH

/-- **Repaired Corollary 1.1 (meromorphic functions)** (`\label{c1}`, `main.tex:142--144`):
for a transcendental meromorphic function `f` and `k`-th forward difference `(Δ_[p])^[k] f` under
`IsPolyParamsCorrected` with `2 * m + 6 ≤ n`, sharing the zero set of `polyP a b c d n m` with
weight `3` and sharing `(∞, 0)` implies `f =ᶠ[codiscrete ℂ] (Δ_[p])^[k] f`. -/
theorem corollary_1_1_repaired {a b c d p : ℂ} {n m k : ℕ} {f : ℂ → ℂ}
    (hp : IsPolyParamsCorrected a b c d n m) (hn : 2 * m + 6 ≤ n)
    (hf : IsTranscendental f)
    (hS : SharesSet f ((Δ_[p])^[k] f)
      {w | ∃ z : ℂ, w = (z : WithTop ℂ) ∧ (polyP a b c d n m).eval z = 0} 3)
    (hinf : SharesValue f ((Δ_[p])^[k] f) ⊤ 0) :
    f =ᶠ[codiscrete ℂ] (Δ_[p])^[k] f := by
  obtain ⟨heq, hcoeffs⟩ := remark_1_1 p k
  rw [heq f] at hS hinf ⊢
  exact theorem_1_1_repaired hp hn hf (hcoeffs f hf) hS hinf

/-- **Repaired Corollary 1.1 (entire functions)** (`\label{c1}`, sharper degree bound):
when `f` has no poles (`∀ z, poleMultiplicity f z = 0`), `(Δ_[p])^[k] f` also has no poles and
sharing the zero set of `polyP a b c d n m` with weight `3` under `2 * m + 5 ≤ n` implies
`f =ᶠ[codiscrete ℂ] (Δ_[p])^[k] f`. -/
theorem corollary_1_1_repaired_entire {a b c d p : ℂ} {n m k : ℕ} {f : ℂ → ℂ}
    (hp : IsPolyParamsCorrected a b c d n m) (hn : 2 * m + 5 ≤ n)
    (hf : IsTranscendental f)
    (hS : SharesSet f ((Δ_[p])^[k] f)
      {w | ∃ z : ℂ, w = (z : WithTop ℂ) ∧ (polyP a b c d n m).eval z = 0} 3)
    (hf_ent : ∀ z : ℂ, poleMultiplicity f z = 0) :
    f =ᶠ[codiscrete ℂ] (Δ_[p])^[k] f := by
  obtain ⟨heq, hcoeffs⟩ := remark_1_1 p k
  have hL_ent := (poleMultiplicity_fwdDiff_iter_eq_zero hf.meromorphic hf_ent p k).2
  rw [heq f] at hS hL_ent ⊢
  exact theorem_1_1_repaired_entire hp hn hf (hcoeffs f hf) hS hf_ent hL_ent

end RepairedMainResults

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section NonVacuity

private lemma isPolyParamsCorrected_eight_one :
    IsPolyParamsCorrected 1 49 24 3 8 1 := by
  rw [isPolyParamsCorrected_def]
  refine ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, fun ω hω ↦ ?_⟩
  rw [isOmegaRoot_def] at hω
  have hω' : ω = -(2 / 7 : ℂ) := by
    have hcalc : (2 : ℂ) * (8 : ℕ) * 3 / (24 * ((8 : ℕ) - (1 : ℕ))) = 2 / 7 := by norm_num
    rw [pow_one, hcalc] at hω
    exact eq_neg_of_add_eq_zero_left hω
  subst hω'
  rw [gammaValCorrected_def]
  norm_num

private lemma complex_log_two_ne_zero : Complex.log 2 ≠ 0 := fun h0 ↦ by
  have h1 : Complex.exp (Complex.log 2) = 2 := Complex.exp_log (by norm_num)
  rw [h0, Complex.exp_zero] at h1
  norm_num at h1

private lemma fwdDiff_one_log_two_exp :
    (Δ_[Complex.log 2])^[1] Complex.exp = Complex.exp := by
  ext z
  rw [Function.iterate_one]
  change Complex.exp (z + Complex.log 2) - Complex.exp z = Complex.exp z
  rw [Complex.exp_add, Complex.exp_log (by norm_num)]
  ring

private lemma poleMultiplicity_exp_eq_zero (z : ℂ) :
    poleMultiplicity Complex.exp z = 0 :=
  (poleMultiplicity_eq_zero_iff_nonneg isTranscendental_exp.meromorphic z).mpr
    (Complex.differentiable_exp.analyticAt z).meromorphicOrderAt_nonneg

/-- Unconditional non-degenerate joint-hypothesis witness for `theorem_1_1_repaired` (and
`theorem_1_1_repaired_entire`): `a = 1, b = 49, c = 24, d = 3, n = 8, m = 1, k = 1`,
`f = Complex.exp`, and the first forward difference with shift `p = Complex.log 2 ≠ 0` satisfy all
standing, sharing, and entireness hypotheses simultaneously. -/
theorem theorem_1_1_repaired_nonvacuous :
    ∃ (a b c d : ℂ) (n m k : ℕ) (bL : Fin (k + 1) → ℂ → ℂ) (cL : Fin (k + 1) → ℂ) (f : ℂ → ℂ),
      IsPolyParamsCorrected a b c d n m ∧ 2 * m + 6 ≤ n ∧ 1 ≤ k ∧ (∃ i j, cL i ≠ cL j) ∧
        IsTranscendental f ∧ IsLinearDiffCoeffs f bL ∧
        (∀ z : ℂ, poleMultiplicity f z = 0) ∧
        (∀ z : ℂ, poleMultiplicity (evalLinearDiffPoly bL cL f) z = 0) ∧
        SharesSet f (evalLinearDiffPoly bL cL f)
          {w | ∃ z : ℂ, w = (z : WithTop ℂ) ∧ (polyP a b c d n m).eval z = 0} 3 ∧
        SharesValue f (evalLinearDiffPoly bL cL f) ⊤ 0 ∧
        f =ᶠ[codiscrete ℂ] evalLinearDiffPoly bL cL f := by
  let bL : Fin 2 → ℂ → ℂ := fun j _ ↦ (-1 : ℂ) ^ (1 - j.val) * (Nat.choose 1 j.val : ℂ)
  let cL : Fin 2 → ℂ := fun j ↦ (j.val : ℂ) * Complex.log 2
  obtain ⟨heq, hcoeffs⟩ := remark_1_1 (Complex.log 2) 1
  have hL_eq : evalLinearDiffPoly bL cL Complex.exp = Complex.exp := by
    rw [← heq Complex.exp, fwdDiff_one_log_two_exp]
  have hp := isPolyParamsCorrected_eight_one
  have hbL : IsLinearDiffCoeffs Complex.exp bL := hcoeffs Complex.exp isTranscendental_exp
  have hS : SharesSet Complex.exp (evalLinearDiffPoly bL cL Complex.exp)
      {w | ∃ z : ℂ, w = (z : WithTop ℂ) ∧ (polyP 1 49 24 3 8 1).eval z = 0} 3 := by
    rw [hL_eq, sharesSet_def]
  have hinf : SharesValue Complex.exp (evalLinearDiffPoly bL cL Complex.exp) ⊤ 0 := by
    rw [hL_eq, sharesValue_def]
  refine ⟨1, 49, 24, 3, 8, 1, 1, bL, cL, Complex.exp, hp, by norm_num, le_rfl,
    ⟨0, 1, by simp [cL, complex_log_two_ne_zero.symm]⟩, isTranscendental_exp, hbL,
    poleMultiplicity_exp_eq_zero, fun z ↦ by rw [hL_eq]; exact poleMultiplicity_exp_eq_zero z,
    hS, hinf, theorem_1_1_repaired hp (by norm_num) isTranscendental_exp hbL hS hinf⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `corollary_1_1_repaired` (and
`corollary_1_1_repaired_entire`): `a = 1, b = 49, c = 24, d = 3, n = 8, m = 1, k = 1`,
`p = Complex.log 2 ≠ 0`, and `f = Complex.exp`. -/
theorem corollary_1_1_repaired_nonvacuous :
    ∃ (a b c d p : ℂ) (n m k : ℕ) (f : ℂ → ℂ),
      IsPolyParamsCorrected a b c d n m ∧ 2 * m + 6 ≤ n ∧ 1 ≤ k ∧ p ≠ 0 ∧
        IsTranscendental f ∧ (∀ z : ℂ, poleMultiplicity f z = 0) ∧
        SharesSet f ((Δ_[p])^[k] f)
          {w | ∃ z : ℂ, w = (z : WithTop ℂ) ∧ (polyP a b c d n m).eval z = 0} 3 ∧
        SharesValue f ((Δ_[p])^[k] f) ⊤ 0 ∧
        f =ᶠ[codiscrete ℂ] (Δ_[p])^[k] f := by
  have hp := isPolyParamsCorrected_eight_one
  have hS : SharesSet Complex.exp ((Δ_[Complex.log 2])^[1] Complex.exp)
      {w | ∃ z : ℂ, w = (z : WithTop ℂ) ∧ (polyP 1 49 24 3 8 1).eval z = 0} 3 := by
    rw [fwdDiff_one_log_two_exp, sharesSet_def]
  have hinf : SharesValue Complex.exp ((Δ_[Complex.log 2])^[1] Complex.exp) ⊤ 0 := by
    rw [fwdDiff_one_log_two_exp, sharesValue_def]
  refine ⟨1, 49, 24, 3, Complex.log 2, 8, 1, 1, Complex.exp, hp, by norm_num, le_rfl,
    complex_log_two_ne_zero, isTranscendental_exp, poleMultiplicity_exp_eq_zero, hS, hinf,
    corollary_1_1_repaired hp (by norm_num) isTranscendental_exp hS hinf⟩

end NonVacuity

end Papers.arxiv_2009_12854
