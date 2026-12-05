module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Bryc, Jacek Wesołowski,
   Agnieszka Zięba, "Flows in near algebras with applications to harnesses", arXiv:2007.03082,
   https://arxiv.org/abs/2007.03082, DOI: https://doi.org/10.4064/cm8549-1-2022. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Papers.arxiv_2007_03082.QuadraticHarnessScale

import Mathlib.Data.Finset.Sort
import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving
import TauCeti.MeasureTheory.MeasurableSpace.Sup

/-!
# `q = -1` Brownian Markov Process and `χ = 0` Non-Uniqueness Witness

Formalization of Remark 4.8 closing Section 4.3 (`main.tex` lines 1735--1767) of
Bryc--Wesołowski--Zięba (*Flows in near algebras with applications to harnesses*,
`arXiv:2007.03082v3`):

1. **Kolmogorov construction of the `q = -1` Brownian Markov process**:
   `boolSign`, `qMinusOneTrans`, `qMinusOneMarginal`, `isProjectiveMeasureFamily_qMinusOneMarginal`,
   `qMinusOneLaw`, `qMinusOneBrownian`, `isHarness_qMinusOneBrownian`,
   `isStandardQuadraticHarness_qMinusOneBrownian`, `condVar_qMinusOneBrownian_pastFutureSigma`,
   `condVar_qMinusOneBrownian_chi_zero`, and `not_aeLinearIndep_six_qMinusOneBrownian`.

## Main declarations

- `boolSign`, `qMinusOneTrans`, `qMinusOneChain`, `extendFinsetConfig`, `qMinusOneWeight`,
  `qMinusOneMarginal`, `isProjectiveMeasureFamily_qMinusOneMarginal`, `qMinusOneLaw`,
  `qMinusOneBrownian`, `memLp_two_qMinusOneBrownian`, `integral_qMinusOneBrownian`,
  `isHarness_qMinusOneBrownian`, `integral_mul_qMinusOneBrownian`,
  `isStandardQuadraticHarness_qMinusOneBrownian`, `condVar_qMinusOneBrownian_pastFutureSigma`,
  `condVar_qMinusOneBrownian_chi_zero`, `not_aeLinearIndep_six_qMinusOneBrownian`

## Source correspondence

- `main.tex` (Section 4.3, Remark 4.8, lines 1735--1767): `qMinusOneBrownian` provides the base
  `q = -1` Markov process used in `ChiZeroNonUniqueness`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2007_03082

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

/-! ### 1. Kolmogorov construction of the `q = -1` Brownian Markov process -/

section QMinusOneBrownian

private abbrev bRestr (I : Finset ℝ≥0) := Finset.restrict (π := fun _ : ℝ≥0 ↦ Bool) I
private abbrev bRestr₂ {I J : Finset ℝ≥0} (h : I ⊆ J) :=
  Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ Bool) h

/-- Rademacher sign encoding `Bool → {-1, +1} ⊂ ℝ`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- Sign of `true` is `1`. -/
@[simp, grind =] theorem boolSign_true : boolSign true = 1 := rfl

/-- Sign of `false` is `-1`. -/
@[simp, grind =] theorem boolSign_false : boolSign false = -1 := rfl

/-- Unit-square identity `boolSign b ^ 2 = 1`. -/
@[simp, grind =] theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

/-- Unit-modulus identity `|boolSign b| = 1`. -/
@[simp, grind =] theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num [boolSign]

/-- Transition probability kernel `(1 + ε_a ε_b √(a / b)) / 2` of the `(-1)`-Brownian sign chain. -/
def qMinusOneTrans (a b : ℝ≥0) (x y : Bool) : ℝ :=
  (1 + boolSign x * boolSign y * √((a : ℝ) / (b : ℝ))) / 2

private lemma qMinusOneTrans_nonneg {a b : ℝ≥0} (hab : a ≤ b) (x y : Bool) :
    0 ≤ qMinusOneTrans a b x y := by
  have h1 := Real.sqrt_le_one.mpr (div_le_one_of_le₀ (NNReal.coe_le_coe.mpr hab) b.coe_nonneg)
  have h0 := Real.sqrt_nonneg ((a : ℝ) / (b : ℝ))
  cases x <;> cases y <;> simp only [qMinusOneTrans, boolSign_true, boolSign_false] <;> linarith

private lemma sum_qMinusOneTrans_mul {a b c : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) (x z : Bool) :
    ∑ y : Bool, qMinusOneTrans a b x y * qMinusOneTrans b c y z = qMinusOneTrans a c x z := by
  have hsq : √((a : ℝ) / (b : ℝ)) * √((b : ℝ) / (c : ℝ)) = √((a : ℝ) / (c : ℝ)) := by
    by_cases hb : b = 0
    · obtain rfl := nonpos_iff_eq_zero.mp (hab.trans_eq hb); subst hb; simp
    · have hc : c ≠ 0 := fun hc0 ↦ hb (nonpos_iff_eq_zero.mp (hbc.trans_eq hc0))
      rw [← Real.sqrt_mul (div_nonneg a.coe_nonneg b.coe_nonneg)]
      congr 1; field_simp [NNReal.coe_ne_zero.mpr hb, NNReal.coe_ne_zero.mpr hc]
  simp only [Fintype.sum_bool, qMinusOneTrans, ← hsq]
  cases x <;> cases z <;> simp only [boolSign_true, boolSign_false] <;> ring

private lemma sum_qMinusOneTrans_harness {r s u : ℝ≥0} (hrs : r < s) (hsu : s < u) (x z : Bool) :
    ∑ y : Bool, (√(s : ℝ) * boolSign y) * (qMinusOneTrans r s x y * qMinusOneTrans s u y z) =
      ((((u : ℝ) - (s : ℝ)) / ((u : ℝ) - (r : ℝ))) * (√(r : ℝ) * boolSign x) +
        (((s : ℝ) - (r : ℝ)) / ((u : ℝ) - (r : ℝ))) * (√(u : ℝ) * boolSign z)) *
        qMinusOneTrans r u x z := by
  have hs : (0 : ℝ) < s := NNReal.coe_pos.mpr (bot_le.trans_lt hrs)
  have hu : (0 : ℝ) < u := hs.trans (NNReal.coe_lt_coe.mpr hsu)
  have hur : (u : ℝ) - (r : ℝ) ≠ 0 := sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr (hrs.trans hsu)).ne'
  have hr_sq := Real.sq_sqrt r.coe_nonneg; have hs_sq := Real.sq_sqrt hs.le
  have hu_sq := Real.sq_sqrt hu.le
  simp only [Fintype.sum_bool, qMinusOneTrans, Real.sqrt_div r.coe_nonneg, Real.sqrt_div hs.le]
  cases x <;> cases z <;> simp only [boolSign_true, boolSign_false] <;>
    field_simp [(Real.sqrt_pos.mpr hs).ne', (Real.sqrt_pos.mpr hu).ne', hur] <;>
    first
    | linear_combination -2 * ((u : ℝ) - (r : ℝ)) * hs_sq + 2 * ((u : ℝ) - (s : ℝ)) * hr_sq +
        2 * ((s : ℝ) - (r : ℝ)) * hu_sq
    | linear_combination 2 * ((u : ℝ) - (r : ℝ)) * hs_sq - 2 * ((u : ℝ) - (s : ℝ)) * hr_sq -
        2 * ((s : ℝ) - (r : ℝ)) * hu_sq

/-- Product of transition weights along a sorted list of times starting from `(a, x)`. -/
def qMinusOneChain (a : ℝ≥0) (x : Bool) : List ℝ≥0 → (ℝ≥0 → Bool) → ℝ
  | [], _ => 1
  | b :: tl, σ => qMinusOneTrans a b x (σ b) * qMinusOneChain b (σ b) tl σ

private lemma qMinusOneChain_congr (a : ℝ≥0) (x : Bool) {L : List ℝ≥0} {σ₁ σ₂ : ℝ≥0 → Bool}
    (h : ∀ t ∈ L, σ₁ t = σ₂ t) : qMinusOneChain a x L σ₁ = qMinusOneChain a x L σ₂ := by
  induction L generalizing a x with
  | nil => rfl
  | cons b tl ih => simp only [qMinusOneChain, h b List.mem_cons_self,
      ih b (σ₂ b) (fun t ht ↦ h t (List.mem_cons_of_mem b ht))]

private lemma qMinusOneChain_nonneg {a : ℝ≥0} (x : Bool) {L : List ℝ≥0}
    (ha : ∀ b ∈ L, a ≤ b) (hL : L.Pairwise (· < ·)) (σ : ℝ≥0 → Bool) :
    0 ≤ qMinusOneChain a x L σ := by
  induction L generalizing a x with
  | nil => exact zero_le_one
  | cons b tl ih =>
    rcases List.pairwise_cons.mp hL with ⟨hbtl, htl⟩
    exact mul_nonneg (qMinusOneTrans_nonneg (ha b List.mem_cons_self) x (σ b))
      (ih (σ b) (fun q hq ↦ (hbtl q hq).le) htl)

private lemma head_eq_of_pairwise_lt {w q : ℝ≥0} {tl : List ℝ≥0}
    (h : (w :: tl).Pairwise (· < ·)) (hq : q ∈ w :: tl) (hle : ∀ x ∈ w :: tl, q ≤ x) : w = q :=
  (List.mem_cons.mp hq).elim Eq.symm fun hm ↦
    (((List.pairwise_cons.mp h).1 q hm).trans_le (hle w List.mem_cons_self)).false.elim

private lemma sum_qMinusOneChain_erase {a t : ℝ≥0} (x : Bool) {L : List ℝ≥0}
    (ha : ∀ b ∈ L, a ≤ b) (hL : L.Pairwise (· < ·)) (ht : t ∈ L) (σ : ℝ≥0 → Bool) :
    ∑ b : Bool, qMinusOneChain a x L (Function.update σ t b) =
      qMinusOneChain a x (L.erase t) σ := by
  induction L generalizing a x with
  | nil => cases ht
  | cons u tl ih =>
    rcases List.pairwise_cons.mp hL with ⟨hut, htl⟩
    by_cases htu : u = t
    · subst htu; simp only [List.erase_cons_head]
      cases tl with
      | nil =>
        simp only [qMinusOneChain, Function.update_self, mul_one, Fintype.sum_bool, qMinusOneTrans,
          boolSign_true, boolSign_false]; ring
      | cons c tl₂ =>
        have huc : u < c := hut c List.mem_cons_self
        have hstep (b : Bool) : qMinusOneChain a x (u :: c :: tl₂) (Function.update σ u b) =
            (qMinusOneTrans a u x b * qMinusOneTrans u c b (σ c)) *
              qMinusOneChain c (σ c) tl₂ σ := by
          simp only [qMinusOneChain, Function.update_self, Function.update_of_ne huc.ne',
            qMinusOneChain_congr c (σ c) fun q hq ↦
              Function.update_of_ne (hut q (List.mem_cons_of_mem c hq)).ne' b σ, mul_assoc]
        simp_rw [hstep, ← Finset.sum_mul, sum_qMinusOneTrans_mul (ha u List.mem_cons_self) huc.le,
          qMinusOneChain]
    · rw [List.erase_cons_tail (by simp [htu])]
      have hstep (b : Bool) : qMinusOneChain a x (u :: tl) (Function.update σ t b) =
          qMinusOneTrans a u x (σ u) * qMinusOneChain u (σ u) tl (Function.update σ t b) := by
        simp only [qMinusOneChain, Function.update_of_ne htu]
      simp_rw [hstep, ← Finset.mul_sum, ih (σ u) (fun q hq ↦ (hut q hq).le) htl
        (List.mem_of_ne_of_mem (Ne.symm htu) ht), qMinusOneChain]

private lemma sum_qMinusOneChain_harness_erase {qr qs qu : ℝ≥0} (a : ℝ≥0) (x : Bool)
    {L : List ℝ≥0} (hL : L.Pairwise (· < ·)) (hqr : qr ∈ L) (hqs : qs ∈ L) (hqu : qu ∈ L)
    (hgap : ∀ q ∈ L, q ≤ qr ∨ q = qs ∨ qu ≤ q) (hrs : qr < qs) (hsu : qs < qu) (σ : ℝ≥0 → Bool) :
    ∑ b : Bool, (√(qs : ℝ) * boolSign b) * qMinusOneChain a x L (Function.update σ qs b) =
      ((((qu : ℝ) - (qs : ℝ)) / ((qu : ℝ) - (qr : ℝ))) * (√(qr : ℝ) * boolSign (σ qr)) +
        (((qs : ℝ) - (qr : ℝ)) / ((qu : ℝ) - (qr : ℝ))) * (√(qu : ℝ) * boolSign (σ qu))) *
        qMinusOneChain a x (L.erase qs) σ := by
  induction L generalizing a x with
  | nil => cases hqr
  | cons v tl ih =>
    rcases List.pairwise_cons.mp hL with ⟨hvtl, htl⟩
    by_cases hv : v = qr
    · subst v
      rcases tl with _ | ⟨w, tl₁⟩; · cases List.mem_of_ne_of_mem hrs.ne' hqs
      obtain rfl : w = qs := head_eq_of_pairwise_lt htl (List.mem_of_ne_of_mem hrs.ne' hqs)
        fun q hq ↦ (hgap q (List.mem_cons_of_mem qr hq)).elim
          (fun h ↦ ((hvtl q hq).not_ge h).elim)
          (fun h ↦ h.elim (fun heq ↦ heq.symm.le) (le_trans hsu.le))
      rcases List.pairwise_cons.mp htl with ⟨hwtl, htl₁⟩
      have hqu_tl₁ := List.mem_of_ne_of_mem hsu.ne' (List.mem_of_ne_of_mem (hrs.trans hsu).ne' hqu)
      rcases tl₁ with _ | ⟨z, tl₂⟩; · cases hqu_tl₁
      obtain rfl : z = qu := head_eq_of_pairwise_lt htl₁ hqu_tl₁ fun q hq ↦
        (hgap q (List.mem_cons_of_mem qr (List.mem_cons_of_mem w hq))).elim
          (fun h ↦ ((hvtl q (List.mem_cons_of_mem w hq)).not_ge h).elim)
          (fun h ↦ h.elim (fun heq ↦ ((hwtl q hq).ne' heq).elim) id)
      rcases List.pairwise_cons.mp htl₁ with ⟨hztl, _⟩
      have herase : (qr :: w :: z :: tl₂).erase w = qr :: z :: tl₂ := by
        rw [List.erase_cons_tail (by simp [hrs.ne]), List.erase_cons_head]
      have hstep (b : Bool) : (√(w : ℝ) * boolSign b) *
          qMinusOneChain a x (qr :: w :: z :: tl₂) (Function.update σ w b) =
          (qMinusOneTrans a qr x (σ qr) * qMinusOneChain z (σ z) tl₂ σ) *
            ((√(w : ℝ) * boolSign b) *
              (qMinusOneTrans qr w (σ qr) b * qMinusOneTrans w z b (σ z))) := by
        simp only [qMinusOneChain, Function.update_self, Function.update_of_ne hrs.ne,
          Function.update_of_ne hsu.ne', qMinusOneChain_congr z (σ z) fun q hq ↦
            Function.update_of_ne (hsu.trans (hztl q hq)).ne' b σ]; ring
      simp_rw [herase, hstep, ← Finset.mul_sum, sum_qMinusOneTrans_harness hrs hsu,
        qMinusOneChain]; ring
    · have hqr_tl : qr ∈ tl := List.mem_of_ne_of_mem (Ne.symm hv) hqr
      have hv_lt : v < qs := (hvtl qr hqr_tl).trans hrs
      rw [List.erase_cons_tail (by simp [hv_lt.ne])]
      have hstep (b : Bool) :
          (√(qs : ℝ) * boolSign b) * qMinusOneChain a x (v :: tl) (Function.update σ qs b) =
            qMinusOneTrans a v x (σ v) *
              ((√(qs : ℝ) * boolSign b) * qMinusOneChain v (σ v) tl (Function.update σ qs b)) := by
        simp only [qMinusOneChain, Function.update_of_ne hv_lt.ne]; ring
      simp_rw [hstep, ← Finset.mul_sum, ih v (σ v) htl hqr_tl (List.mem_of_ne_of_mem hv_lt.ne' hqs)
        (List.mem_of_ne_of_mem (hv_lt.trans hsu).ne' hqu)
        (fun q hq ↦ hgap q (List.mem_cons_of_mem v hq)), qMinusOneChain]; ring

private lemma sort_erase_eq (I : Finset ℝ≥0) (t : ℝ≥0) :
    (I.erase t).sort (· ≤ ·) = (I.sort (· ≤ ·)).erase t := by
  have hL : (I.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort I).pairwise
  have hsub : ((I.sort (· ≤ ·)).erase t).Pairwise (· < ·) := hL.sublist List.erase_sublist
  rw [← show ((I.sort (· ≤ ·)).erase t).toFinset = I.erase t by
    ext x; simp [hL.nodup.mem_erase_iff, Finset.mem_erase]]
  exact (List.toFinset_sort (· ≤ ·) (hsub.imp ne_of_lt)).mpr (hsub.imp le_of_lt)

/-- Zero-extended total sign configuration associated with `ε : I → Bool`. -/
def extendFinsetConfig {I : Finset ℝ≥0} (ε : I → Bool) (t : ℝ≥0) : Bool :=
  if h : t ∈ I then ε ⟨t, h⟩ else false

/-- Probability mass weight of a finite sign configuration `ε : I → Bool`. -/
def qMinusOneWeight (I : Finset ℝ≥0) (ε : I → Bool) : ℝ :=
  qMinusOneChain 0 true (I.sort (· ≤ ·)) (extendFinsetConfig ε)

private lemma qMinusOneWeight_nonneg (I : Finset ℝ≥0) (ε : I → Bool) :
    0 ≤ qMinusOneWeight I ε :=
  qMinusOneChain_nonneg true (fun _ _ ↦ bot_le) (Finset.sortedLT_sort I).pairwise _

private def erasePiEquiv {I : Finset ℝ≥0} {t : ℝ≥0} (ht : t ∈ I) :
    Bool × (I.erase t → Bool) ≃ (I → Bool) where
  toFun p j := if h : (j : ℝ≥0) = t then p.1 else p.2 ⟨j.1, Finset.mem_erase.mpr ⟨h, j.2⟩⟩
  invFun δ := (δ ⟨t, ht⟩, bRestr₂ (Finset.erase_subset t I) δ)
  left_inv := fun ⟨b, ε⟩ ↦ by
    apply Prod.ext
    · simp
    · ext j; simp [Finset.ne_of_mem_erase j.2]
  right_inv δ := by ext ⟨j, _⟩; dsimp only [bRestr₂, Finset.restrict₂]; split_ifs <;> simp [*]

private lemma qMinusOneWeight_erasePiEquiv {I : Finset ℝ≥0} {t : ℝ≥0} (ht : t ∈ I)
    (b : Bool) (ε : I.erase t → Bool) :
    qMinusOneWeight I (erasePiEquiv ht (b, ε)) =
      qMinusOneChain 0 true (I.sort (· ≤ ·)) (Function.update (extendFinsetConfig ε) t b) := by
  refine qMinusOneChain_congr 0 true fun q hq ↦ ?_
  have hqI : q ∈ I := (Finset.mem_sort (· ≤ ·)).mp hq
  by_cases hqt : q = t
  · subst hqt; simp [extendFinsetConfig, erasePiEquiv, ht]
  · simp [extendFinsetConfig, erasePiEquiv, hqI, hqt, Finset.mem_erase.mpr ⟨hqt, hqI⟩]

private lemma sum_qMinusOneWeight_erase_fiber {I : Finset ℝ≥0} {t : ℝ≥0} (ht : t ∈ I)
    (ε : I.erase t → Bool) :
    ∑ b : Bool, qMinusOneWeight I (erasePiEquiv ht (b, ε)) = qMinusOneWeight (I.erase t) ε := by
  simp_rw [qMinusOneWeight_erasePiEquiv ht]
  rw [sum_qMinusOneChain_erase (a := 0) true (fun _ _ ↦ zero_le) (Finset.sortedLT_sort I).pairwise
    ((Finset.mem_sort (· ≤ ·)).mpr ht), qMinusOneWeight, sort_erase_eq]

/-- Finite-dimensional marginal measure `qMinusOneMarginal I` on `I → Bool` of the
`q = -1` Brownian Markov process. -/
def qMinusOneMarginal (I : Finset ℝ≥0) : Measure (I → Bool) :=
  Measure.sum fun ε : I → Bool ↦ ENNReal.ofReal (qMinusOneWeight I ε) • Measure.dirac ε

private lemma qMinusOneMarginal_apply (I : Finset ℝ≥0) {S : Set (I → Bool)} (hS : MeasurableSet S) :
    qMinusOneMarginal I S =
      ∑ ε : I → Bool, S.indicator (fun δ ↦ ENNReal.ofReal (qMinusOneWeight I δ)) ε := by
  rw [qMinusOneMarginal, Measure.sum_apply _ hS, tsum_fintype]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hS]; by_cases hε : ε ∈ S <;> simp [hε]

/-- Each finite-dimensional marginal `qMinusOneMarginal I` is a probability measure. -/
instance instIsProbabilityMeasureQMinusOneMarginal (I : Finset ℝ≥0) :
    IsProbabilityMeasure (qMinusOneMarginal I) where
  measure_univ := by
    have hsum : ∀ J : Finset ℝ≥0, ∑ ε : J → Bool, qMinusOneWeight J ε = 1 := fun J ↦ by
      induction hc : J.card generalizing J with
      | zero =>
        obtain rfl := Finset.card_eq_zero.mp hc
        rw [Finset.univ_unique]; simp [qMinusOneWeight, Finset.sort_empty, qMinusOneChain]
      | succ n ih =>
        obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
        rw [← (erasePiEquiv ht).sum_comp, Fintype.sum_prod_type_right]
        simp_rw [sum_qMinusOneWeight_erase_fiber ht]
        exact ih (J.erase t) (by rw [Finset.card_erase_of_mem ht, hc]; rfl)
    rw [qMinusOneMarginal_apply I MeasurableSet.univ]; simp only [Set.indicator_univ]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ε _ ↦ qMinusOneWeight_nonneg I ε), hsum I,
      ENNReal.ofReal_one]

private lemma map_restrict₂_erase_qMinusOneMarginal {I : Finset ℝ≥0} {t : ℝ≥0} (ht : t ∈ I) :
    (qMinusOneMarginal I).map (bRestr₂ (Finset.erase_subset t I)) =
      qMinusOneMarginal (I.erase t) := by
  ext S hS
  rw [Measure.map_apply .of_discrete hS, qMinusOneMarginal_apply I (Measurable.of_discrete hS),
    qMinusOneMarginal_apply (I.erase t) hS, ← (erasePiEquiv ht).sum_comp,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  have hres (b : Bool) : bRestr₂ (Finset.erase_subset t I) (erasePiEquiv ht (b, ε)) = ε :=
    congrArg Prod.snd ((erasePiEquiv ht).left_inv (b, ε))
  by_cases hε : ε ∈ S
  · simp only [Set.indicator, Set.mem_preimage, hres, hε, ↓reduceIte]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ qMinusOneWeight_nonneg I _),
      sum_qMinusOneWeight_erase_fiber ht]
  · simp [Set.indicator, hres, hε]

/-- The finite-dimensional marginals `qMinusOneMarginal` form a Kolmogorov projective family. -/
theorem isProjectiveMeasureFamily_qMinusOneMarginal :
    IsProjectiveMeasureFamily (α := fun _ : ℝ≥0 ↦ Bool) qMinusOneMarginal := by
  intro I J hJI
  induction hn : (I \ J).card generalizing I with
  | zero =>
    obtain rfl : I = J :=
      le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hn)) hJI
    have hid : Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ Bool) hJI = id := by ext; rfl
    rw [hid, Measure.map_id]
  | succ n ih =>
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < (I \ J).card)
    obtain ⟨htI, htJ⟩ := Finset.mem_sdiff.mp ht
    have hJK : J ⊆ I.erase t := fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxt ↦ htJ (hxt ▸ hx), hJI hx⟩
    have hcomp : Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ Bool) hJI =
        bRestr₂ hJK ∘ bRestr₂ (Finset.erase_subset t I) := rfl
    rw [hcomp, ← Measure.map_map .of_discrete .of_discrete,
      map_restrict₂_erase_qMinusOneMarginal htI]
    exact ih (I.erase t) hJK (by
      rw [show I.erase t \ J = (I \ J).erase t by ext x; simp; grind,
        Finset.card_erase_of_mem ht, hn]; rfl)

/-- Canonical Kolmogorov law on `ℝ≥0 → Bool` of the `q = -1` Brownian sign process. -/
def qMinusOneLaw : Measure (ℝ≥0 → Bool) :=
  MeasureTheory.projectiveLimitExtension (α := fun _ : ℝ≥0 ↦ Bool) qMinusOneMarginal
    isProjectiveMeasureFamily_qMinusOneMarginal

/-- `qMinusOneLaw` is a probability measure on `ℝ≥0 → Bool`. -/
instance instIsProbabilityMeasureQMinusOneLaw : IsProbabilityMeasure qMinusOneLaw := by
  dsimp [qMinusOneLaw]; infer_instance

/-- The `q = -1` Brownian Markov process `X_t(ω) = √t · boolSign(ω(t))` (`t ≥ 0`), clamped to `0`
for `t < 0`. -/
def qMinusOneBrownian (t : ℝ) (ω : ℝ≥0 → Bool) : ℝ :=
  if 0 ≤ t then √t * boolSign (ω t.toNNReal) else 0

/-- Evaluation of `qMinusOneBrownian` at nonnegative times `t ≥ 0`. -/
theorem qMinusOneBrownian_of_nonneg {t : ℝ} (ht : 0 ≤ t) (ω : ℝ≥0 → Bool) :
    qMinusOneBrownian t ω = √t * boolSign (ω t.toNNReal) := by simp [qMinusOneBrownian, ht]

/-- Pointwise modulus `|X_t| = √t` for `t ≥ 0`. -/
@[simp, grind =] theorem abs_qMinusOneBrownian {t : ℝ} (ht : 0 ≤ t) (ω : ℝ≥0 → Bool) :
    |qMinusOneBrownian t ω| = √t := by
  rw [qMinusOneBrownian_of_nonneg ht, abs_mul, abs_of_nonneg (Real.sqrt_nonneg t), abs_boolSign,
    mul_one]

/-- Pointwise quadratic identity `X_t² = t` for `t ≥ 0`. -/
@[simp, grind =] theorem sq_qMinusOneBrownian {t : ℝ} (ht : 0 ≤ t) (ω : ℝ≥0 → Bool) :
    qMinusOneBrownian t ω ^ 2 = t := by
  rw [qMinusOneBrownian_of_nonneg ht, mul_pow, Real.sq_sqrt ht, boolSign_sq, mul_one]

private lemma measurable_qMinusOneBrownian (t : ℝ) : Measurable (qMinusOneBrownian t) := by
  by_cases ht : 0 ≤ t
  · rw [show qMinusOneBrownian t = fun ω ↦ √t * boolSign (ω t.toNNReal) by
      ext ω; exact qMinusOneBrownian_of_nonneg ht ω]
    exact measurable_const.mul ((Measurable.of_discrete (f := boolSign)).comp
      (measurable_pi_apply t.toNNReal))
  · rw [show qMinusOneBrownian t = fun _ ↦ 0 by ext ω; simp [qMinusOneBrownian, ht]]
    exact measurable_const

/-- Square-integrability `qMinusOneBrownian t ∈ L²(qMinusOneLaw)` for all `t : ℝ`. -/
theorem memLp_two_qMinusOneBrownian (t : ℝ) : MemLp (qMinusOneBrownian t) 2 qMinusOneLaw := by
  rw [memLp_two_iff_integrable_sq (measurable_qMinusOneBrownian t).aestronglyMeasurable]
  by_cases ht : 0 ≤ t
  · simp_rw [sq_qMinusOneBrownian ht]; exact integrable_const t
  · simp [qMinusOneBrownian, ht]

private lemma integral_restrict_qMinusOneLaw (I : Finset ℝ≥0) (F : (I → Bool) → ℝ) :
    ∫ ω, F (bRestr I ω) ∂qMinusOneLaw = ∑ ε : I → Bool, qMinusOneWeight I ε * F ε := by
  rw [← integral_map (Finset.measurable_restrict I).aemeasurable
      (Measurable.of_discrete (f := F)).aestronglyMeasurable, qMinusOneLaw,
    map_restrict_projectiveLimit (α := fun _ : ℝ≥0 ↦ Bool) qMinusOneMarginal
      isProjectiveMeasureFamily_qMinusOneMarginal I, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [measureReal_def, qMinusOneMarginal_apply I (measurableSet_singleton ε)]
  simp [Set.indicator_singleton, ENNReal.toReal_ofReal (qMinusOneWeight_nonneg I ε)]

/-- Centering `E[X_t] = 0` for `qMinusOneBrownian` (`t ≥ 0`). -/
theorem integral_qMinusOneBrownian {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, qMinusOneBrownian t ω ∂qMinusOneLaw = 0 := by
  let q := t.toNNReal
  let F : (({q} : Finset ℝ≥0) → Bool) → ℝ :=
    fun ε ↦ √t * boolSign (ε ⟨q, Finset.mem_singleton_self q⟩)
  let eqv : Bool ≃ (({q} : Finset ℝ≥0) → Bool) := ⟨fun b _ ↦ b,
    fun ε ↦ ε ⟨q, Finset.mem_singleton_self q⟩, fun _ ↦ rfl,
    fun ε ↦ by ext ⟨x, hx⟩; obtain rfl := Finset.mem_singleton.mp hx; rfl⟩
  rw [show qMinusOneBrownian t = fun ω ↦ F (bRestr {q} ω) by
      ext ω; exact qMinusOneBrownian_of_nonneg ht ω,
    integral_restrict_qMinusOneLaw, ← eqv.sum_comp, Fintype.sum_bool]
  simp only [F, eqv, Equiv.coe_fn_mk, qMinusOneWeight, Finset.sort_singleton, qMinusOneChain,
    qMinusOneTrans, NNReal.coe_zero, zero_div, Real.sqrt_zero, mul_zero, add_zero, boolSign_true,
    boolSign_false]; ring

@[instance_reducible]
private def coordPastFutureSigma (qr qu : ℝ≥0) : MeasurableSpace (ℝ≥0 → Bool) :=
  ⨆ q ∈ {q : ℝ≥0 | q ≤ qr ∨ qu ≤ q}, MeasurableSpace.comap (fun ω : ℝ≥0 → Bool ↦ ω q) inferInstance

private def pastFutureCylinders (qr qu : ℝ≥0) : Set (Set (ℝ≥0 → Bool)) :=
  {E | ∃ (A : Finset ℝ≥0) (S : Set (A → Bool)),
    (↑A : Set ℝ≥0) ⊆ {q : ℝ≥0 | q ≤ qr ∨ qu ≤ q} ∧ E = bRestr A ⁻¹' S}

private lemma setIntegral_restrict_qMinusOneLaw (I : Finset ℝ≥0) (T : Set (I → Bool))
    {f : (ℝ≥0 → Bool) → ℝ} {g : (I → Bool) → ℝ} (hfg : ∀ ω, f ω = g (bRestr I ω)) :
    ∫ ω in bRestr I ⁻¹' T, f ω ∂qMinusOneLaw =
      ∑ ε : I → Bool, qMinusOneWeight I ε * T.indicator g ε := by
  rw [← integral_indicator (Finset.measurable_restrict I .of_discrete),
    show (bRestr I ⁻¹' T).indicator f = fun ω ↦ T.indicator g (bRestr I ω) by
      ext ω; by_cases h : bRestr I ω ∈ T <;> simp [h, hfg],
    integral_restrict_qMinusOneLaw]

private lemma setIntegral_qMinusOneBrownian_cylinder {r s u : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hsu : s < u) {A : Finset ℝ≥0}
    (hA : (↑A : Set ℝ≥0) ⊆ {q : ℝ≥0 | q ≤ r.toNNReal ∨ u.toNNReal ≤ q}) (S : Set (A → Bool)) :
    ∫ ω in bRestr A ⁻¹' S, (((u - s) / (u - r)) * qMinusOneBrownian r ω +
        ((s - r) / (u - r)) * qMinusOneBrownian u ω) ∂qMinusOneLaw =
      ∫ ω in bRestr A ⁻¹' S, qMinusOneBrownian s ω ∂qMinusOneLaw := by
  have hs : 0 < s := hr.trans_lt hrs; have hu : 0 < u := hs.trans hsu
  let qr := r.toNNReal; let qs := s.toNNReal; let qu := u.toNNReal
  have hqr_lt : qr < qs := (Real.toNNReal_lt_toNNReal_iff hs).mpr hrs
  have hqs_lt : qs < qu := (Real.toNNReal_lt_toNNReal_iff hu).mpr hsu
  let C : Finset ℝ≥0 := insert qs (insert qr (insert qu A))
  have hqsC : qs ∈ C := Finset.mem_insert_self qs _
  let B : Finset ℝ≥0 := C.erase qs
  have hqrB : qr ∈ B :=
    Finset.mem_erase.mpr ⟨hqr_lt.ne, Finset.mem_insert_of_mem (Finset.mem_insert_self qr _)⟩
  have hquB : qu ∈ B := Finset.mem_erase.mpr
    ⟨hqs_lt.ne', Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self qu A))⟩
  have hAB : A ⊆ B := fun q hq ↦ Finset.mem_erase.mpr
    ⟨fun h ↦ (hA hq).elim (h ▸ hqr_lt.not_ge) (h ▸ hqs_lt.not_ge),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq))⟩
  let S' : Set (B → Bool) := bRestr₂ hAB ⁻¹' S
  let rCB := bRestr₂ (Finset.erase_subset qs C)
  let gm : (B → Bool) → ℝ := fun δ ↦ ((u - s) / (u - r)) * (√r * boolSign (δ ⟨qr, hqrB⟩)) +
    ((s - r) / (u - r)) * (√u * boolSign (δ ⟨qu, hquB⟩))
  let gs : (C → Bool) → ℝ := fun δ ↦ √s * boolSign (δ ⟨qs, hqsC⟩)
  rw [show bRestr A ⁻¹' S = bRestr B ⁻¹' S' from rfl,
    setIntegral_restrict_qMinusOneLaw B S' (g := gm) (fun ω ↦ by
      simp [gm, qMinusOneBrownian_of_nonneg hr, qMinusOneBrownian_of_nonneg hu.le, qr, qu]),
    show bRestr B ⁻¹' S' = bRestr C ⁻¹' (rCB ⁻¹' S') from rfl,
    setIntegral_restrict_qMinusOneLaw C (rCB ⁻¹' S') (g := gs)
      (fun ω ↦ qMinusOneBrownian_of_nonneg hs.le ω),
    ← (erasePiEquiv hqsC).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  have hres (b : Bool) : rCB (erasePiEquiv hqsC (b, ε)) = ε :=
    congrArg Prod.snd ((erasePiEquiv hqsC).left_inv (b, ε))
  by_cases hε : ε ∈ S'
  · have hmem (b : Bool) : erasePiEquiv hqsC (b, ε) ∈ rCB ⁻¹' S' := by simp [hres b, hε]
    have hgap : ∀ q ∈ C.sort (· ≤ ·), q ≤ qr ∨ q = qs ∨ qu ≤ q := fun q hq ↦ by
      simp only [C, Finset.mem_sort, Finset.mem_insert] at hq
      rcases hq with rfl | rfl | rfl | hqA
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl le_rfl
      · exact Or.inr (Or.inr le_rfl)
      · exact (hA hqA).elim Or.inl (Or.inr ∘ Or.inr)
    have hsum := sum_qMinusOneChain_harness_erase 0 true (Finset.sortedLT_sort C).pairwise
      ((Finset.mem_sort (· ≤ ·)).mpr (Finset.erase_subset qs C hqrB))
      ((Finset.mem_sort (· ≤ ·)).mpr hqsC)
      ((Finset.mem_sort (· ≤ ·)).mpr (Finset.erase_subset qs C hquB))
      hgap hqr_lt hqs_lt (extendFinsetConfig ε)
    rw [Real.coe_toNNReal r hr, Real.coe_toNNReal s hs.le, Real.coe_toNNReal u hu.le,
      ← sort_erase_eq C qs] at hsum
    have hterm (b : Bool) : qMinusOneWeight C (erasePiEquiv hqsC (b, ε)) *
        (rCB ⁻¹' S').indicator gs (erasePiEquiv hqsC (b, ε)) =
        (√s * boolSign b) * qMinusOneChain 0 true (C.sort (· ≤ ·))
          (Function.update (extendFinsetConfig ε) qs b) := by
      rw [Set.indicator_of_mem (hmem b), qMinusOneWeight_erasePiEquiv hqsC]
      simp only [gs, erasePiEquiv, Equiv.coe_fn_mk, ↓reduceDIte]; ring
    simp_rw [hterm]; rw [hsum, Set.indicator_of_mem hε]
    simp only [gm, qMinusOneWeight, B, extendFinsetConfig, hqrB, hquB, ↓reduceDIte]; ring
  · simp [Set.indicator, hres, hε]

private lemma condExp_ae_eq_of_isPiSystem_loc {Ω : Type*} {m m' : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure[m₀] Ω} [IsFiniteMeasure P] (hm : m ≤ m') (hm' : m' ≤ m₀)
    {C : Set (Set Ω)} (hgen : m' = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    {f g : Ω → ℝ} (hf : Integrable f P) (hg_int : Integrable g P) (hg_sm : StronglyMeasurable[m] g)
    (htot : ∫ ω, g ω ∂P = ∫ ω, f ω ∂P) (hcyl : ∀ s ∈ C, ∫ ω in s, g ω ∂P = ∫ ω in s, f ω ∂P) :
    P[f | m] =ᵐ[P] g := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (hm.trans hm') hf (fun _ _ _ ↦ hg_int.integrableOn)
    (fun E hE _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  refine MeasurableSpace.induction_on_inter (m := m')
    (C := fun T _ ↦ ∫ ω in T, g ω ∂P = ∫ ω in T, f ω ∂P) hgen hpi (by simp) hcyl
    (fun T hTm _ ↦ by linarith [integral_add_compl (hm' _ hTm) hg_int,
      integral_add_compl (hm' _ hTm) hf]) (fun d hd_disj hd_meas ihd ↦ ?_) E (hm _ hE)
  rw [integral_iUnion (fun n ↦ hm' _ (hd_meas n)) hd_disj hg_int.integrableOn,
    integral_iUnion (fun n ↦ hm' _ (hd_meas n)) hd_disj hf.integrableOn]
  exact tsum_congr ihd

/-- `qMinusOneBrownian` under `qMinusOneLaw` is a harness. -/
theorem isHarness_qMinusOneBrownian : IsHarness qMinusOneBrownian qMinusOneLaw := by
  refine ⟨fun t _ ↦ measurable_qMinusOneBrownian t,
    fun t _ ↦ (memLp_two_qMinusOneBrownian t).integrable one_le_two, fun r s u hr hrs hsu ↦ ?_⟩
  have hs : 0 ≤ s := hr.trans hrs.le; have hu : 0 ≤ u := hs.trans hsu.le
  let qr := r.toNNReal; let qu := u.toNNReal
  let M : (ℝ≥0 → Bool) → ℝ := fun ω ↦
    ((u - s) / (u - r)) * qMinusOneBrownian r ω + ((s - r) / (u - r)) * qMinusOneBrownian u ω
  have hm_le_coord : pastFutureSigma qMinusOneBrownian r u ≤ coordPastFutureSigma qr qu :=
    iSup₂_le fun t ht ↦ by
      have ht_mem : t.toNNReal ≤ qr ∨ qu ≤ t.toNNReal :=
        ht.elim (fun h ↦ Or.inl (Real.toNNReal_le_toNNReal h.2))
          (fun h ↦ Or.inr (Real.toNNReal_le_toNNReal h))
      rw [← BorelSpace.measurable_eq (α := ℝ)]
      have hcomp : Measurable[coordPastFutureSigma qr qu] (qMinusOneBrownian t) := by
        rw [show qMinusOneBrownian t = fun ω ↦ √t * boolSign (ω t.toNNReal) by
          ext ω; exact qMinusOneBrownian_of_nonneg (ht.elim And.left (le_trans hu)) ω]
        exact measurable_const.mul ((Measurable.of_discrete (f := boolSign)).comp
          ((@comap_measurable (ℝ≥0 → Bool) Bool _ (fun ω ↦ ω t.toNNReal)).mono
            (le_iSup₂_of_le t.toNNReal ht_mem le_rfl) le_rfl))
      exact @Measurable.comap_le (ℝ≥0 → Bool) ℝ (coordPastFutureSigma qr qu) _ _ hcomp
  have hgen : coordPastFutureSigma qr qu =
      MeasurableSpace.generateFrom (pastFutureCylinders qr qu) := by
    refine le_antisymm (iSup₂_le fun q hq T hT ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rcases hT with ⟨U, _, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨{q}, {ε | ε ⟨q, Finset.mem_singleton_self q⟩ ∈ U}, by simpa using hq, rfl⟩
    · rintro _ ⟨A, S, hA, rfl⟩
      exact (@measurable_pi_iff _ _ _ (coordPastFutureSigma qr qu) _ (bRestr A) |>.mpr fun i : A ↦
        (@comap_measurable (ℝ≥0 → Bool) Bool _ (fun ω ↦ ω i.1)).mono
          (le_iSup₂_of_le i.1 (hA i.2) le_rfl) le_rfl) .of_discrete
  have hpi : IsPiSystem (pastFutureCylinders qr qu) := by
    rintro _ ⟨A₁, S₁, hA₁, rfl⟩ _ ⟨A₂, S₂, hA₂, rfl⟩ _
    exact ⟨A₁ ∪ A₂, bRestr₂ Finset.subset_union_left ⁻¹' S₁ ∩
      bRestr₂ Finset.subset_union_right ⁻¹' S₂,
      by rw [Finset.coe_union]; exact Set.union_subset hA₁ hA₂,
      by ext ω; simp [bRestr, bRestr₂, Finset.restrict_def, Finset.restrict₂_def]⟩
  have hM_sm : StronglyMeasurable[pastFutureSigma qMinusOneBrownian r u] M :=
    (((measurable_eval_pastFutureSigma qMinusOneBrownian (Or.inl ⟨hr, le_rfl⟩)).const_mul _).add
      ((measurable_eval_pastFutureSigma qMinusOneBrownian
        (Or.inr le_rfl)).const_mul _)).stronglyMeasurable
  have hM_int : Integrable M qMinusOneLaw :=
    (((memLp_two_qMinusOneBrownian r).integrable one_le_two).const_mul _).add
      (((memLp_two_qMinusOneBrownian u).integrable one_le_two).const_mul _)
  have htot := by simpa only [Set.preimage_univ, Measure.restrict_univ] using
    setIntegral_qMinusOneBrownian_cylinder hr hrs hsu (A := ∅) (by simp) Set.univ
  exact condExp_ae_eq_of_isPiSystem_loc hm_le_coord
    (iSup₂_le fun q _ ↦ (measurable_pi_apply q).comap_le) hgen hpi
    ((memLp_two_qMinusOneBrownian s).integrable one_le_two) hM_int hM_sm htot
    (by rintro _ ⟨A, S, hA, rfl⟩; exact setIntegral_qMinusOneBrownian_cylinder hr hrs hsu hA S)

/-- Covariance `E[X_s X_t] = min s t` for `qMinusOneBrownian` (`s, t ≥ 0`). -/
theorem integral_mul_qMinusOneBrownian {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ ω, qMinusOneBrownian s ω * qMinusOneBrownian t ω ∂qMinusOneLaw = min s t := by
  have hsq : ∀ r : ℝ, 0 ≤ r → ∫ ω, qMinusOneBrownian r ω ^ 2 ∂qMinusOneLaw = r := fun r hr ↦ by
    simp_rw [sq_qMinusOneBrownian hr]; rw [integral_const, probReal_univ, one_smul]
  have hle : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      ∫ ω, qMinusOneBrownian a ω * qMinusOneBrownian b ω ∂qMinusOneLaw = a := fun {a b} ha hab ↦ by
    have hsm := (measurable_eval_pastSigma qMinusOneBrownian ha le_rfl).stronglyMeasurable
    have hce := isHarness_qMinusOneBrownian.condExp_pastSigma_ae_eq_self
      (fun r _ ↦ memLp_two_qMinusOneBrownian r) hsq ha hab
    have hpull := condExp_mul_pastSigma_pullOut (P := qMinusOneLaw) a hsm.aestronglyMeasurable
      (memLp_two_qMinusOneBrownian a) (memLp_two_qMinusOneBrownian b)
    have hae : qMinusOneLaw[fun ω ↦ qMinusOneBrownian a ω * qMinusOneBrownian b ω |
        pastSigma qMinusOneBrownian a] =ᵐ[qMinusOneLaw] fun ω ↦ qMinusOneBrownian a ω ^ 2 := by
      filter_upwards [hpull, hce] with ω h1 h2; rw [h1, h2, sq]
    rw [← integral_condExp (pastSigma_le (fun r _ ↦ measurable_qMinusOneBrownian r) a),
      integral_congr_ae hae, hsq a ha]
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst]; exact hle hs hst
  · rw [min_eq_right hts, show (fun ω ↦ qMinusOneBrownian s ω * qMinusOneBrownian t ω) =
      fun ω ↦ qMinusOneBrownian t ω * qMinusOneBrownian s ω by ext ω; ring]; exact hle ht hts

/-- `qMinusOneBrownian` under `qMinusOneLaw` is a standard quadratic harness. -/
theorem isStandardQuadraticHarness_qMinusOneBrownian :
    IsStandardQuadraticHarness qMinusOneBrownian qMinusOneLaw := by
  refine ⟨isHarness_qMinusOneBrownian, fun t _ ↦ memLp_two_qMinusOneBrownian t,
    fun t ht ↦ integral_qMinusOneBrownian ht, fun s t hs ht ↦ integral_mul_qMinusOneBrownian hs ht,
    fun r s u hr hrs hsu ↦ ⟨0, 0, 0, 0, 0, s, ?_⟩⟩
  have hs : 0 ≤ s := hr.trans hrs.le
  rw [show (fun ω ↦ qMinusOneBrownian s ω ^ 2) = fun _ ↦ s by
    ext ω; exact sq_qMinusOneBrownian hs ω,
    condExp_const (pastFutureSigma_le (r := r) (fun t _ ↦ measurable_qMinusOneBrownian t)
      (hs.trans hsu.le)) s]
  exact Eventually.of_forall fun _ ↦ by ring

private lemma condVar_ae_eq_sub_sq_loc {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure[m₀] Ω} [IsFiniteMeasure P] (hm : m ≤ m₀) {f : Ω → ℝ} (hf : MemLp f 2 P) :
    Var[f; P | m] =ᵐ[P] fun ω ↦ P[fun x ↦ f x ^ 2 | m] ω - P[f | m] ω ^ 2 := by
  have hcov : Var[f; P | m] =ᵐ[P] P[f * f | m] - P[f | m] * P[f | m] := by
    rw [← condCov_self]; exact condCov_ae_eq_condExp_mul_sub_mul_condExp hm hf hf
  rw [show f * f = fun x ↦ f x ^ 2 by ext x; simp [sq]] at hcov
  filter_upwards [hcov] with ω hω; simpa [sq] using hω

/-- Conditional variance of `qMinusOneBrownian` with `χ = 1, θ = η = σ = τ = 0, γ = -1`. -/
theorem condVar_qMinusOneBrownian_pastFutureSigma {r s u : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hsu : s < u) :
    Var[qMinusOneBrownian s; qMinusOneLaw | pastFutureSigma qMinusOneBrownian r u] =ᵐ[qMinusOneLaw]
      fun ω ↦ ((s - r) * (u - s) / qhDenom 0 0 (-1) 1 r u) *
        qhQuadForm 0 0 0 0 ((-1) - 1) 1
          ((qMinusOneBrownian u ω - qMinusOneBrownian r ω) / (u - r))
          ((u * qMinusOneBrownian r ω - r * qMinusOneBrownian u ω) / (u - r)) := by
  have hs : 0 ≤ s := hr.trans hrs.le; have hu : 0 ≤ u := hs.trans hsu.le
  have hur : u - r ≠ 0 := sub_ne_zero.mpr (hrs.trans hsu).ne'
  have hru : r + u ≠ 0 := (add_pos_of_nonneg_of_pos hr (hr.trans_lt (hrs.trans hsu))).ne'
  have hm := pastFutureSigma_le (r := r) (fun t _ ↦ measurable_qMinusOneBrownian t) hu
  have hsq : qMinusOneLaw[fun x ↦ qMinusOneBrownian s x ^ 2 |
      pastFutureSigma qMinusOneBrownian r u] = fun _ ↦ s := by
    rw [show (fun x ↦ qMinusOneBrownian s x ^ 2) = fun _ ↦ s by
      ext ω; exact sq_qMinusOneBrownian hs ω, condExp_const hm s]
  filter_upwards [condVar_ae_eq_sub_sq_loc hm (memLp_two_qMinusOneBrownian s),
    isHarness_qMinusOneBrownian.2.2 r s u hr hrs hsu] with ω h1 h2
  rw [h1, hsq, h2]
  simp only [qhDenom_qMinusOne, show (-1 : ℝ) - 1 = -2 by norm_num, qhQuadForm_qMinusOne]
  field_simp [hur, hru]; ring_nf
  simp only [sq_qMinusOneBrownian hr ω, sq_qMinusOneBrownian hu ω]; ring

/-- Conditional variance of `qMinusOneBrownian` with `χ = θ = η = σ = γ = 0, τ = 1`. -/
theorem condVar_qMinusOneBrownian_chi_zero {r s u : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsu : s < u) :
    Var[qMinusOneBrownian s; qMinusOneLaw | pastFutureSigma qMinusOneBrownian r u] =ᵐ[qMinusOneLaw]
      fun ω ↦ ((s - r) * (u - s) / qhDenom 1 0 0 0 r u) *
        qhQuadForm 0 0 1 0 (0 - 0) 0
          ((qMinusOneBrownian u ω - qMinusOneBrownian r ω) / (u - r))
          ((u * qMinusOneBrownian r ω - r * qMinusOneBrownian u ω) / (u - r)) := by
  have heq : scaleProcess (fun _ : ℝ≥0 → Bool ↦ (1 : ℝ)) qMinusOneBrownian = qMinusOneBrownian := by
    ext t ω; simp only [scaleProcess_def, one_mul]
  simpa only [heq] using condVar_scaleProcess_pastFutureSigma isHarness_qMinusOneBrownian
    (fun t ht ↦ Eventually.of_forall (sq_qMinusOneBrownian ht)) measurable_const
    (memLp_const (1 : ℝ)) (indepFun_const_left 1 _) hr hrs hsu

/-- Failure of 6-element `AELinearIndep` for `qMinusOneBrownian` whenever `0 < r`. -/
theorem not_aeLinearIndep_six_qMinusOneBrownian {r u : ℝ} (hr : 0 < r) :
    ¬ AELinearIndep qMinusOneLaw
      ![fun _ ↦ 1, qMinusOneBrownian r, qMinusOneBrownian u,
        fun ω ↦ qMinusOneBrownian r ω * qMinusOneBrownian u ω,
        fun ω ↦ qMinusOneBrownian r ω ^ 2, fun ω ↦ qMinusOneBrownian u ω ^ 2] := by
  intro hind
  let c : Fin 6 → ℝ := ![-r, 0, 0, 0, 1, 0]
  have hc0 : c = 0 := hind c <| Eventually.of_forall fun ω ↦ by
    simp only [c, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.zero_apply, sq_qMinusOneBrownian hr.le ω]; ring
  have h4 := congr_fun hc0 4; norm_num [c] at h4

end QMinusOneBrownian

end Papers.arxiv_2007_03082
