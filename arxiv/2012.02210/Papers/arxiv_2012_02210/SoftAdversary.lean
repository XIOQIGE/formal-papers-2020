module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Or Meir, Avishay Tal,
   "Shrinkage under Random Projections, and Cubic Formula Lower Bounds for $\mathsf{AC}^0$",
   arXiv:2012.02210 (v3), https://arxiv.org/abs/2012.02210, DOI:
   https://doi.org/10.4086/toc.2023.v019a007. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02210.ShrinkageHiding
public import CslibFrontier.Computability.QueryComplexity.Quantum.AmbainisAdversary
public import CslibFrontier.Computability.Communication.Information
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soft-Adversary Bound and Information-Theoretic Formula Lower Bound (`arXiv:2012.02210v3`, §7.1, A)

This module formalizes Section 7.1 and Appendix A of Filmus, Meir, and Tal (`arXiv:2012.02210v3`):

* **Compact simplex attainment helper (`exists_min_prod_sup_condRatio`)**: lower-semicontinuity of
  maximal conditional event ratios on a finite-support probability simplex, guaranteeing exact
  attainment in both the soft-adversary bound (Definition 7.3) and the min-entropy Khrapchenko
  bound (Definition B.2).
* **Definition 7.1 (`unweightedAdversary`, $\mathrm{Adv}_u(f)$)** and **Theorem 7.2
  (`thm_ambainis_quantum_query`, Ambainis 2002)**.
* **Definition 7.3 (`softAdversary`, $\mathrm{Adv}_s(f)$)**, **Proposition 7.4 (`prop_Amb_Am`,
  $\mathrm{Adv}_s(f) \ge \mathrm{Adv}_u(f)$)**, and **Remark 7.8 (`remark_quadratic_barrier`,
  $\mathrm{Adv}_s(f) \le n$)**.
* **Appendix A (`fact_information_properties`, `claim_internal_vs_external_information`, and
  Proposition 7.5 `prop_L_Am`)**: $L(f) \ge \mathrm{Adv}_s(f)^2$ via Karchmer–Wigderson internal
  vs. external information cost.
* **Lemma 7.6 (`lemma_ambainis_hiding`)**: every non-constant $f$ admits a
  $(1 / \mathrm{Adv}_s(f))$-hiding projection $\boldsymbol{\pi}$ to a single variable such that
  $f|_{\boldsymbol{\pi}}$ is non-constant with probability $1$.
-/

public section

namespace Papers.arxiv_2012_02210

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Communication Cslib.Probability.PMF
open Finset
open scoped BigOperators ENNReal

/-! ## Compact probability-simplex attainment for products of max conditional probabilities -/

/-- Closed probability simplex supported on a finite subset `S : Finset α`. -/
def simplexOn {α : Type*} (S : Finset α) : Set (α → ℝ) :=
  {w | (∀ x, 0 ≤ w x) ∧ (∀ x, x ∉ S → w x = 0) ∧ ∑ x ∈ S, w x = 1}

private theorem continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (S : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ S, f i a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem isCompact_simplexOn {α : Type*} (S : Finset α) :
    IsCompact (simplexOn S) := by
  classical
  let box : Set (α → ℝ) := Set.pi Set.univ fun x =>
    if x ∈ S then Set.Icc (0 : ℝ) 1 else Set.Icc (0 : ℝ) 0
  have hbox : IsCompact box := isCompact_univ_pi fun x => by
    split_ifs <;> exact isCompact_Icc
  have hclosed_sum : IsClosed {w : α → ℝ | ∑ x ∈ S, w x = 1} :=
    isClosed_eq (continuous_sum_finset S fun x _ => continuous_apply x) continuous_const
  have heq : simplexOn S = box ∩ {w : α → ℝ | ∑ x ∈ S, w x = 1} := by
    ext w
    simp only [simplexOn, box, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      forall_const]
    constructor
    · rintro ⟨hnn, hout, hsum⟩
      refine ⟨fun x => ?_, hsum⟩
      by_cases hx : x ∈ S
      · simp only [hx, ↓reduceIte, Set.mem_Icc]
        refine ⟨hnn x, ?_⟩
        have hle : w x ≤ ∑ y ∈ S, w y :=
          Finset.single_le_sum (fun y _ => hnn y) hx
        linarith
      · simp [hx, hout x hx]
    · rintro ⟨hbox_w, hsum⟩
      refine ⟨fun x => ?_, fun x hx => ?_, hsum⟩
      · have hx := hbox_w x
        by_cases hm : x ∈ S <;> simp only [hm, ↓reduceIte, Set.mem_Icc] at hx <;> linarith
      · have hx0 := hbox_w x
        simp only [hx, ↓reduceIte, Set.mem_Icc] at hx0
        linarith
  rw [heq]
  exact hbox.inter_right hclosed_sum

/-- Conditional ratio $\frac{\sum_{x \in S,\, N(x) \wedge D(x)} w(x)}{\sum_{x \in S,\, D(x)} w(x)}$
with totalized `0` when the denominator vanishes. -/
noncomputable def simplexCondRatio {α : Type*} (S : Finset α) (N D : α → Bool) (w : α → ℝ) : ℝ :=
  let den := ∑ x ∈ S, if D x then w x else 0
  if den = 0 then 0 else (∑ x ∈ S, if (N x && D x) then w x else 0) / den

private theorem simplexCondRatio_nonneg {α : Type*} (S : Finset α) (N D : α → Bool)
    {w : α → ℝ} (hw : w ∈ simplexOn S) :
    0 ≤ simplexCondRatio S N D w := by
  unfold simplexCondRatio
  dsimp only
  split_ifs
  · exact le_rfl
  · refine div_nonneg (Finset.sum_nonneg fun x _ => ?_) (Finset.sum_nonneg fun x _ => ?_) <;>
      (split_ifs; exact hw.1 x; exact le_rfl)

private theorem lowerSemicontinuousOn_simplexCondRatio {α : Type*} (S : Finset α)
    (N D : α → Bool) :
    LowerSemicontinuousOn (simplexCondRatio S N D) (simplexOn S) := by
  rw [lowerSemicontinuousOn_iff_preimage_Ioi]
  intro b
  let numF (w : α → ℝ) : ℝ := ∑ x ∈ S, if (N x && D x) then w x else 0
  let denF (w : α → ℝ) : ℝ := ∑ x ∈ S, if D x then w x else 0
  have hnum_cont : Continuous numF :=
    continuous_sum_finset S fun x _ => by
      by_cases h : (N x && D x) = true <;> simp [h, continuous_apply, continuous_const]
  have hden_cont : Continuous denF :=
    continuous_sum_finset S fun x _ => by
      by_cases h : D x = true <;> simp [h, continuous_apply, continuous_const]
  by_cases hb : b < 0
  · refine ⟨Set.univ, isOpen_univ, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, and_true,
      and_iff_left_iff_imp]
    intro hw
    exact lt_of_lt_of_le hb (simplexCondRatio_nonneg S N D hw)
  · have hb0 : 0 ≤ b := not_lt.mp hb
    refine ⟨{w | 0 < denF w ∧ b * denF w < numF w},
      (isOpen_lt continuous_const hden_cont).inter
        (isOpen_lt (continuous_const.mul hden_cont) hnum_cont), ?_⟩
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
    refine and_congr_right fun hw => ?_
    have hden_nn : 0 ≤ denF w := Finset.sum_nonneg fun x _ => by
      split_ifs
      · exact hw.1 x
      · exact le_rfl
    change b < (if denF w = 0 then 0 else numF w / denF w) ↔ _
    by_cases hd0 : denF w = 0
    · simp [hd0, not_lt.mpr hb0]
    · have hdpos : 0 < denF w := lt_of_le_of_ne hden_nn (Ne.symm hd0)
      simp only [hd0, ↓reduceIte, hdpos, true_and]
      exact lt_div_iff₀ hdpos

private theorem lowerSemicontinuousOn_finset_sup' {α ι : Type*} [TopologicalSpace α] {K : Set α}
    (I : Finset ι) (hI : I.Nonempty) {g : ι → α → ℝ}
    (hg : ∀ i ∈ I, LowerSemicontinuousOn (g i) K) :
    LowerSemicontinuousOn (fun w => I.sup' hI fun i => g i w) K := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hg i (Finset.mem_singleton_self i)
  | cons i s his hs ih =>
    have hg_i : LowerSemicontinuousOn (g i) K := hg i (Finset.mem_cons_self i s)
    have hg_s : LowerSemicontinuousOn (fun w => s.sup' hs fun j => g j w) K :=
      ih fun j hj => hg j (Finset.mem_cons_of_mem hj)
    have heq : (fun w => (s.cons i his).sup' (s.cons_nonempty his) fun j => g j w) =
        fun w => g i w ⊔ s.sup' hs fun j => g j w := by
      funext w
      exact Finset.sup'_cons hs _
    rw [heq]
    exact hg_i.sup hg_s

private theorem lowerSemicontinuousOn_mul_nonneg {α : Type*} [TopologicalSpace α] {K : Set α}
    {f₁ f₂ : α → ℝ}
    (h₁ : LowerSemicontinuousOn f₁ K) (h₂ : LowerSemicontinuousOn f₂ K)
    (hnn₁ : ∀ w ∈ K, 0 ≤ f₁ w) (hnn₂ : ∀ w ∈ K, 0 ≤ f₂ w) :
    LowerSemicontinuousOn (fun w => f₁ w * f₂ w) K := by
  rw [lowerSemicontinuousOn_iff_preimage_Ioi] at h₁ h₂ ⊢
  intro b
  by_cases hb : b < 0
  · refine ⟨Set.univ, isOpen_univ, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, and_true,
      and_iff_left_iff_imp]
    intro hw
    exact lt_of_lt_of_le hb (mul_nonneg (hnn₁ w hw) (hnn₂ w hw))
  · have hb0 : 0 ≤ b := not_lt.mp hb
    choose u₁ hu₁_open hu₁_eq using h₁
    choose u₂ hu₂_open hu₂_eq using h₂
    refine ⟨⋃ (r : ℚ) (_ : (0 : ℝ) < r), u₁ r ∩ u₂ (b / r),
      isOpen_iUnion fun (r : ℚ) => isOpen_iUnion fun _ => (hu₁_open r).inter (hu₂_open (b / r)),
      ?_⟩
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, exists_prop]
    refine and_congr_right fun hw => ?_
    have hmem₁ : ∀ c : ℝ, w ∈ u₁ c ↔ c < f₁ w := fun c => by
      have := Set.ext_iff.mp (hu₁_eq c) w
      simpa [hw] using this.symm
    have hmem₂ : ∀ c : ℝ, w ∈ u₂ c ↔ c < f₂ w := fun c => by
      have := Set.ext_iff.mp (hu₂_eq c) w
      simpa [hw] using this.symm
    simp_rw [hmem₁, hmem₂]
    constructor
    · intro hlt
      have hpos : 0 < f₁ w * f₂ w := lt_of_le_of_lt hb0 hlt
      have hf₂_pos : 0 < f₂ w := by
        by_contra hle
        have hf₂0 : f₂ w = 0 := le_antisymm (not_lt.mp hle) (hnn₂ w hw)
        simp [hf₂0] at hpos
      have hf₁_pos : 0 < f₁ w := by
        by_contra hle
        have hf₁0 : f₁ w = 0 := le_antisymm (not_lt.mp hle) (hnn₁ w hw)
        simp [hf₁0] at hpos
      have hdiv : b / f₂ w < f₁ w := (div_lt_iff₀ hf₂_pos).mpr (by linarith)
      obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn (max_lt hf₁_pos hdiv)
      have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (le_max_left _ _) hr_gt
      have hbr : b / (r : ℝ) < f₂ w := by
        rw [div_lt_iff₀ hr0, mul_comm]
        exact (div_lt_iff₀ hf₂_pos).mp (lt_of_le_of_lt (le_max_right _ _) hr_gt)
      exact ⟨r, hr0, hr_lt, hbr⟩
    · rintro ⟨r, hr0, hr₁, hr₂⟩
      have hf₂_pos : 0 < f₂ w := lt_of_le_of_lt (div_nonneg hb0 hr0.le) hr₂
      calc b = (r : ℝ) * (b / r) := (mul_div_cancel₀ b hr0.ne').symm
        _ < (r : ℝ) * f₂ w := mul_lt_mul_of_pos_left hr₂ hr0
        _ < f₁ w * f₂ w := mul_lt_mul_of_pos_right hr₁ hf₂_pos

private theorem condProbPMF_eq_simplexCondRatio {α : Type*} [Fintype α] (S : Finset α)
    {μ : PMF α} (hsupp : ∀ x ∈ μ.support, x ∈ S) (N D : α → Bool) :
    condProbPMF μ {x | N x = true} {x | D x = true} =
      simplexCondRatio S N D (fun x => (μ x).toReal) := by
  classical
  have hd : probPMF μ {x | D x = true} = ∑ x ∈ S, if D x = true then (μ x).toReal else 0 := by
    rw [probPMF_eq_sum]
    trans ∑ x : α, if D x = true then (μ x).toReal else 0
    · exact Finset.sum_congr rfl fun x _ => by by_cases hD : D x = true <;> simp [hD]
    · symm
      refine Finset.sum_subset (Finset.subset_univ S) fun x _ hxS => ?_
      have h0 : μ x = 0 := by by_contra hne; exact hxS (hsupp x hne)
      simp [h0]
  have hn : probPMF μ ({x | N x = true} ∩ {x | D x = true}) =
      ∑ x ∈ S, if (N x && D x) = true then (μ x).toReal else 0 := by
    rw [probPMF_eq_sum]
    trans ∑ x : α, if (N x && D x) = true then (μ x).toReal else 0
    · exact Finset.sum_congr rfl fun x _ => by
        by_cases hN : N x = true <;> by_cases hD : D x = true <;> simp [hN, hD]
    · symm
      refine Finset.sum_subset (Finset.subset_univ S) fun x _ hxS => ?_
      have h0 : μ x = 0 := by by_contra hne; exact hxS (hsupp x hne)
      simp [h0]
  rw [condProbPMF_eq_ite]
  unfold simplexCondRatio
  dsimp only
  rw [hd, hn]

/-- Every pair of finite suprema of conditional event ratios attains its minimum product over all
`PMF`s supported on a nonempty finite set `S : Finset α`. -/
theorem exists_min_prod_sup_condRatio {α ι₀ ι₁ : Type*} [Fintype α]
    {S : Finset α} (hS : S.Nonempty)
    {I₀ : Finset ι₀} (hI₀ : I₀.Nonempty) (N₀ D₀ : ι₀ → α → Bool)
    {I₁ : Finset ι₁} (hI₁ : I₁.Nonempty) (N₁ D₁ : ι₁ → α → Bool) :
    ∃ μ₀ : PMF α, (∀ x ∈ μ₀.support, x ∈ S) ∧
      ∀ μ : PMF α, (∀ x ∈ μ.support, x ∈ S) →
        (I₀.sup' hI₀ fun i => condProbPMF μ {x | N₀ i x = true} {x | D₀ i x = true}) *
          (I₁.sup' hI₁ fun j => condProbPMF μ {x | N₁ j x = true} {x | D₁ j x = true}) ≥
        (I₀.sup' hI₀ fun i => condProbPMF μ₀ {x | N₀ i x = true} {x | D₀ i x = true}) *
          (I₁.sup' hI₁ fun j => condProbPMF μ₀ {x | N₁ j x = true} {x | D₁ j x = true}) := by
  classical
  let Q₀ (w : α → ℝ) : ℝ := I₀.sup' hI₀ fun i => simplexCondRatio S (N₀ i) (D₀ i) w
  let Q₁ (w : α → ℝ) : ℝ := I₁.sup' hI₁ fun j => simplexCondRatio S (N₁ j) (D₁ j) w
  have hK_ne : (simplexOn S).Nonempty := by
    obtain ⟨s₀, hs₀⟩ := hS
    refine ⟨fun x => if x = s₀ then 1 else 0, fun x => by dsimp only; split_ifs <;> positivity,
      fun x hx => by simp [show x ≠ s₀ from fun h => hx (h ▸ hs₀)], ?_⟩
    rw [Finset.sum_eq_single s₀]
    · simp
    · intro x _ hne; simp [hne]
    · intro h; exact False.elim (h hs₀)
  have hlsc₀ : LowerSemicontinuousOn Q₀ (simplexOn S) :=
    lowerSemicontinuousOn_finset_sup' I₀ hI₀ fun i _ =>
      lowerSemicontinuousOn_simplexCondRatio S (N₀ i) (D₀ i)
  have hlsc₁ : LowerSemicontinuousOn Q₁ (simplexOn S) :=
    lowerSemicontinuousOn_finset_sup' I₁ hI₁ fun j _ =>
      lowerSemicontinuousOn_simplexCondRatio S (N₁ j) (D₁ j)
  have hnn₀ : ∀ w ∈ simplexOn S, 0 ≤ Q₀ w := fun w hw => by
    obtain ⟨i₀, hi₀⟩ := hI₀
    exact (simplexCondRatio_nonneg S (N₀ i₀) (D₀ i₀) hw).trans
      (Finset.le_sup' (fun i => simplexCondRatio S (N₀ i) (D₀ i) w) hi₀)
  have hnn₁ : ∀ w ∈ simplexOn S, 0 ≤ Q₁ w := fun w hw => by
    obtain ⟨j₀, hj₀⟩ := hI₁
    exact (simplexCondRatio_nonneg S (N₁ j₀) (D₁ j₀) hw).trans
      (Finset.le_sup' (fun j => simplexCondRatio S (N₁ j) (D₁ j) w) hj₀)
  obtain ⟨w₀, hw₀K, hmin⟩ :=
    (lowerSemicontinuousOn_mul_nonneg hlsc₀ hlsc₁ hnn₀ hnn₁).exists_isMinOn
      hK_ne (isCompact_simplexOn S)
  let μ₀ : PMF α := PMF.ofFintype (fun x => ENNReal.ofReal (w₀ x)) (by
    have hsum_univ : ∑ x : α, ENNReal.ofReal (w₀ x) = ∑ x ∈ S, ENNReal.ofReal (w₀ x) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
      simp [hw₀K.2.1 x hx]
    rw [hsum_univ, ← ENNReal.ofReal_sum_of_nonneg (fun x _ => hw₀K.1 x), hw₀K.2.2,
      ENNReal.ofReal_one])
  have hμ₀_supp : ∀ x ∈ μ₀.support, x ∈ S := by
    intro x hx
    by_contra hxS
    have : μ₀ x = 0 := by simp [μ₀, PMF.ofFintype_apply, hw₀K.2.1 x hxS]
    exact hx this
  have hμ₀_toReal : (fun x => (μ₀ x).toReal) = w₀ := by
    funext x
    simp [μ₀, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw₀K.1 x)]
  have hpmf_in_K : ∀ μ : PMF α, (∀ x ∈ μ.support, x ∈ S) →
      (fun x => (μ x).toReal) ∈ simplexOn S := by
    intro μ hsupp
    refine ⟨fun _ => ENNReal.toReal_nonneg, fun x hxS => ?_, ?_⟩
    · have h0 : μ x = 0 := by by_contra hne; exact hxS (hsupp x hne)
      simp [h0]
    · rw [← sum_toReal_pmf μ]
      refine Finset.sum_subset (Finset.subset_univ S) fun x _ hxS => ?_
      have h0 : μ x = 0 := by by_contra hne; exact hxS (hsupp x hne)
      simp [h0]
  refine ⟨μ₀, hμ₀_supp, fun μ hsupp => ?_⟩
  simp_rw [condProbPMF_eq_simplexCondRatio S hsupp, condProbPMF_eq_simplexCondRatio S hμ₀_supp,
    hμ₀_toReal]
  exact hmin (hpmf_in_K μ hsupp)

/-! ## Section 7.1: Unweighted Adversary Bound (Definition 7.1 & Theorem 7.2) -/

/-- Valid triple $(A, B, R)$ for the unweighted adversary bound of $f$ (`v019a007.tex:1915-1930`):
non-empty $A \subseteq f^{-1}(1)$, non-empty $B \subseteq f^{-1}(0)$,
  and $R \subseteq A \times B$. -/
@[expose] def IsValidAdvTriple {n : ℕ} (f : BoolFun n) (A B : Finset (Cslib.BitString n))
    (R : Finset (Cslib.BitString n × Cslib.BitString n)) : Prop :=
  (∀ a ∈ A, f a = true) ∧ (∀ b ∈ B, f b = false) ∧ (∀ p ∈ R, p.1 ∈ A ∧ p.2 ∈ B) ∧
  A.Nonempty ∧ B.Nonempty

/-- Minimum degree $m_1 = \min_{a \in A} |R(a, B)|$. -/
@[expose] def advM1 {n : ℕ} (A : Finset (Cslib.BitString n)) (hA : A.Nonempty)
    (R : Finset (Cslib.BitString n × Cslib.BitString n)) : ℕ :=
  A.inf' hA fun a => (R.filter fun p => p.1 = a).card

/-- Minimum degree $m_0 = \min_{b \in B} |R(A, b)|$. -/
@[expose] def advM0 {n : ℕ} (B : Finset (Cslib.BitString n)) (hB : B.Nonempty)
    (R : Finset (Cslib.BitString n × Cslib.BitString n)) : ℕ :=
  B.inf' hB fun b => (R.filter fun p => p.2 = b).card

/-- Maximum coordinate degree $\ell_1 = \max_{a \in A,\, i \in [n]} |R_i(a, B)|$. -/
@[expose] def advL1 {n : ℕ} (A : Finset (Cslib.BitString n))
    (R : Finset (Cslib.BitString n × Cslib.BitString n)) : ℕ :=
  (A ×ˢ (Finset.univ : Finset (Fin n))).sup fun p =>
    (R.filter fun q => q.1 p.2 ≠ q.2 p.2 ∧ q.1 = p.1).card

/-- Maximum coordinate degree $\ell_0 = \max_{b \in B,\, i \in [n]} |R_i(A, b)|$. -/
@[expose] def advL0 {n : ℕ} (B : Finset (Cslib.BitString n))
    (R : Finset (Cslib.BitString n × Cslib.BitString n)) : ℕ :=
  (B ×ˢ (Finset.univ : Finset (Fin n))).sup fun p =>
    (R.filter fun q => q.1 p.2 ≠ q.2 p.2 ∧ q.2 = p.1).card

theorem advM1_eq_inf' {n : ℕ} (A : Finset (Cslib.BitString n)) (hA : A.Nonempty)
    (R : Finset (Cslib.BitString n × Cslib.BitString n)) :
    advM1 A hA R = A.inf' hA fun a => (R.filter fun p => p.1 = a).card := rfl

theorem advM0_eq_inf' {n : ℕ} (B : Finset (Cslib.BitString n)) (hB : B.Nonempty)
    (R : Finset (Cslib.BitString n × Cslib.BitString n)) :
    advM0 B hB R = B.inf' hB fun b => (R.filter fun p => p.2 = b).card := rfl

theorem advL1_le_iff {n : ℕ} {A : Finset (Cslib.BitString n)}
    {R : Finset (Cslib.BitString n × Cslib.BitString n)} {k : ℕ} :
    advL1 A R ≤ k ↔ ∀ a ∈ A, ∀ i : Fin n, (R.filter fun q => q.1 i ≠ q.2 i ∧ q.1 = a).card ≤ k := by
  unfold advL1
  simp only [Finset.sup_le_iff, Finset.mem_product, Finset.mem_univ, and_true, Prod.forall]
  exact ⟨fun h a ha i => h a i ha, fun h a i ha => h a ha i⟩

theorem advL0_le_iff {n : ℕ} {B : Finset (Cslib.BitString n)}
    {R : Finset (Cslib.BitString n × Cslib.BitString n)} {k : ℕ} :
    advL0 B R ≤ k ↔ ∀ b ∈ B, ∀ i : Fin n, (R.filter fun q => q.1 i ≠ q.2 i ∧ q.2 = b).card ≤ k := by
  unfold advL0
  simp only [Finset.sup_le_iff, Finset.mem_product, Finset.mem_univ, and_true, Prod.forall]
  exact ⟨fun h b hb i => h b i hb, fun h b i hb => h b hb i⟩

private theorem advM1_le_aux {n : ℕ} {A : Finset (Cslib.BitString n)} (hA : A.Nonempty)
    (R : Finset (Cslib.BitString n × Cslib.BitString n)) {a : Cslib.BitString n} (ha : a ∈ A) :
    advM1 A hA R ≤ (R.filter fun p => p.1 = a).card := Finset.inf'_le _ ha

theorem advM1_le_card_filter {n : ℕ} {A : Finset (Cslib.BitString n)} (hA : A.Nonempty)
    (R : Finset (Cslib.BitString n × Cslib.BitString n)) {a : Cslib.BitString n} (ha : a ∈ A)
    [DecidablePred fun p : Cslib.BitString n × Cslib.BitString n => p.1 = a] :
    advM1 A hA R ≤ (R.filter fun p => p.1 = a).card := by
  refine (advM1_le_aux hA R ha).trans_eq ?_; congr 1; ext q; simp

private theorem advM0_le_aux {n : ℕ} {B : Finset (Cslib.BitString n)} (hB : B.Nonempty)
    (R : Finset (Cslib.BitString n × Cslib.BitString n)) {b : Cslib.BitString n} (hb : b ∈ B) :
    advM0 B hB R ≤ (R.filter fun p => p.2 = b).card := Finset.inf'_le _ hb

theorem advM0_le_card_filter {n : ℕ} {B : Finset (Cslib.BitString n)} (hB : B.Nonempty)
    (R : Finset (Cslib.BitString n × Cslib.BitString n)) {b : Cslib.BitString n} (hb : b ∈ B)
    [DecidablePred fun p : Cslib.BitString n × Cslib.BitString n => p.2 = b] :
    advM0 B hB R ≤ (R.filter fun p => p.2 = b).card := by
  refine (advM0_le_aux hB R hb).trans_eq ?_; congr 1; ext q; simp

private theorem le_advL1_aux {n : ℕ} {A : Finset (Cslib.BitString n)}
    (R : Finset (Cslib.BitString n × Cslib.BitString n))
    {a : Cslib.BitString n} (ha : a ∈ A) (i : Fin n) :
    (R.filter fun q => q.1 i ≠ q.2 i ∧ q.1 = a).card ≤ advL1 A R := by
  have hm : (a, i) ∈ A ×ˢ (Finset.univ : Finset (Fin n)) :=
    Finset.mem_product.mpr ⟨ha, Finset.mem_univ i⟩
  exact Finset.le_sup
    (f := fun p : Cslib.BitString n × Fin n =>
      (R.filter fun q => q.1 p.2 ≠ q.2 p.2 ∧ q.1 = p.1).card) hm

theorem card_filter_le_advL1 {n : ℕ} {A : Finset (Cslib.BitString n)}
    (R : Finset (Cslib.BitString n × Cslib.BitString n))
    {a : Cslib.BitString n} (ha : a ∈ A) (i : Fin n)
    [DecidablePred fun q : Cslib.BitString n × Cslib.BitString n => q.1 i ≠ q.2 i ∧ q.1 = a] :
    (R.filter fun q => q.1 i ≠ q.2 i ∧ q.1 = a).card ≤ advL1 A R := by
  refine (le_of_eq ?_).trans (le_advL1_aux R ha i); congr 1; ext q; simp

private theorem le_advL0_aux {n : ℕ} {B : Finset (Cslib.BitString n)}
    (R : Finset (Cslib.BitString n × Cslib.BitString n))
    {b : Cslib.BitString n} (hb : b ∈ B) (i : Fin n) :
    (R.filter fun q => q.1 i ≠ q.2 i ∧ q.2 = b).card ≤ advL0 B R := by
  have hm : (b, i) ∈ B ×ˢ (Finset.univ : Finset (Fin n)) :=
    Finset.mem_product.mpr ⟨hb, Finset.mem_univ i⟩
  exact Finset.le_sup
    (f := fun p : Cslib.BitString n × Fin n =>
      (R.filter fun q => q.1 p.2 ≠ q.2 p.2 ∧ q.2 = p.1).card) hm

theorem card_filter_le_advL0 {n : ℕ} {B : Finset (Cslib.BitString n)}
    (R : Finset (Cslib.BitString n × Cslib.BitString n))
    {b : Cslib.BitString n} (hb : b ∈ B) (i : Fin n)
    [DecidablePred fun q : Cslib.BitString n × Cslib.BitString n => q.1 i ≠ q.2 i ∧ q.2 = b] :
    (R.filter fun q => q.1 i ≠ q.2 i ∧ q.2 = b).card ≤ advL0 B R := by
  refine (le_of_eq ?_).trans (le_advL0_aux R hb i); congr 1; ext q; simp

theorem one_le_advL1_of_mem {n : ℕ} {A : Finset (Cslib.BitString n)}
    {R : Finset (Cslib.BitString n × Cslib.BitString n)}
    {p₀ : Cslib.BitString n × Cslib.BitString n} (hp₀R : p₀ ∈ R) (hp₀A : p₀.1 ∈ A)
    {i : Fin n} (hi : p₀.1 i ≠ p₀.2 i) : 1 ≤ advL1 A R := by
  have hc : 1 ≤ (R.filter fun q => q.1 i ≠ q.2 i ∧ q.1 = p₀.1).card :=
    Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀R, hi, rfl⟩⟩
  exact hc.trans (le_advL1_aux R hp₀A i)

theorem one_le_advL0_of_mem {n : ℕ} {B : Finset (Cslib.BitString n)}
    {R : Finset (Cslib.BitString n × Cslib.BitString n)}
    {p₀ : Cslib.BitString n × Cslib.BitString n} (hp₀R : p₀ ∈ R) (hp₀B : p₀.2 ∈ B)
    {i : Fin n} (hi : p₀.1 i ≠ p₀.2 i) : 1 ≤ advL0 B R := by
  have hc : 1 ≤ (R.filter fun q => q.1 i ≠ q.2 i ∧ q.2 = p₀.2).card :=
    Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀R, hi, rfl⟩⟩
  exact hc.trans (le_advL0_aux R hp₀B i)

theorem probPMF_uniformOfFinset {α : Type*} [Fintype α]
    {R : Finset α} (hR : R.Nonempty) (P : α → Prop) [DecidablePred P] :
    probPMF (uniformOfFinset R hR) {q | P q} = ((R.filter P).card : ℝ) / (R.card : ℝ) := by
  classical
  rw [probPMF_eq_sum]
  have htr : ∀ q, (uniformOfFinset R hR q).toReal = if q ∈ R then (R.card : ℝ)⁻¹ else 0 := by
    intro q
    simp only [uniformOfFinset_apply]
    by_cases hq : q ∈ R <;> simp [hq]
  simp_rw [htr]
  have hfilt : R.filter P = Finset.univ.filter (fun q => q ∈ R ∧ P q) := by
    ext q; simp
  have hsum : (∑ q : α, if q ∈ {q | P q} then (if q ∈ R then (R.card : ℝ)⁻¹ else 0) else 0) =
      ∑ q ∈ R.filter P, (R.card : ℝ)⁻¹ := by
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hP : P q <;> by_cases hq : q ∈ R <;> simp [hP, hq]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Score $\sqrt{\frac{m_0 \cdot m_1}{\ell_0 \cdot \ell_1}}$ of an unweighted adversary triple. -/
@[expose] noncomputable def unweightedAdvScore {n : ℕ} (A B : Finset (Cslib.BitString n))
    (hA : A.Nonempty) (hB : B.Nonempty)
    (R : Finset (Cslib.BitString n × Cslib.BitString n)) : ℝ :=
  Real.sqrt (((advM0 B hB R : ℝ) * advM1 A hA R) / ((advL0 B R : ℝ) * advL1 A R))

theorem unweightedAdvScore_eq {n : ℕ} (A B : Finset (Cslib.BitString n))
    (hA : A.Nonempty) (hB : B.Nonempty)
    (R : Finset (Cslib.BitString n × Cslib.BitString n)) :
    unweightedAdvScore A B hA hB R =
      Real.sqrt (((advM0 B hB R : ℝ) * advM1 A hA R) / ((advL0 B R : ℝ) * advL1 A R)) := rfl

/-- **Definition 7.1** (`def:unweighted-adversary`, Ambainis 2002, `v019a007.tex:1915-1930`):
the unweighted quantum adversary bound $\mathrm{Adv}_u(f)$, equal to `0` on constant functions. -/
@[expose] noncomputable def unweightedAdversary {n : ℕ} (f : BoolFun n) : ℝ :=
  sSup {v : ℝ | ∃ (A B : Finset (Cslib.BitString n))
    (R : Finset (Cslib.BitString n × Cslib.BitString n))
    (h : IsValidAdvTriple f A B R),
      v = unweightedAdvScore A B h.2.2.2.1 h.2.2.2.2 R}

theorem exists_attains_unweightedAdversary {n : ℕ} {f : BoolFun n} (hf : ¬ IsConstant f) :
    ∃ (A B : Finset (Cslib.BitString n)) (R : Finset (Cslib.BitString n × Cslib.BitString n))
      (h : IsValidAdvTriple f A B R),
        unweightedAdversary f = unweightedAdvScore A B h.2.2.2.1 h.2.2.2.2 R ∧
        ∀ (A' B' : Finset (Cslib.BitString n))
          (R' : Finset (Cslib.BitString n × Cslib.BitString n))
          (h' : IsValidAdvTriple f A' B' R'),
            unweightedAdvScore A' B' h'.2.2.2.1 h'.2.2.2.2 R' ≤ unweightedAdversary f := by
  classical
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := not_isConstant_iff.mp hf
  let T := {t : Finset (Cslib.BitString n) × Finset (Cslib.BitString n) ×
      Finset (Cslib.BitString n × Cslib.BitString n) //
      IsValidAdvTriple f t.1 t.2.1 t.2.2}
  have hT_ne : (Finset.univ : Finset T).Nonempty :=
    ⟨⟨({a₀}, {b₀}, {(a₀, b₀)}),
      by simp [IsValidAdvTriple, ha₀, hb₀]⟩, Finset.mem_univ _⟩
  let scoreT (t : T) : ℝ :=
    unweightedAdvScore t.1.1 t.1.2.1 t.2.2.2.2.1 t.2.2.2.2.2 t.1.2.2
  obtain ⟨t_max, _, ht_max⟩ := Finset.exists_max_image Finset.univ scoreT hT_ne
  have hset_eq : {v : ℝ | ∃ (A B : Finset (Cslib.BitString n))
      (R : Finset (Cslib.BitString n × Cslib.BitString n))
      (h : IsValidAdvTriple f A B R),
        v = unweightedAdvScore A B h.2.2.2.1 h.2.2.2.2 R} =
      ↑((Finset.univ : Finset T).image scoreT) := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range]
    constructor
    · rintro ⟨A, B, R, h, rfl⟩
      exact ⟨⟨(A, B, R), h⟩, rfl⟩
    · rintro ⟨⟨⟨A, B, R⟩, h⟩, rfl⟩
      exact ⟨A, B, R, h, rfl⟩
  have hsup_eq : unweightedAdversary f = scoreT t_max := by
    unfold unweightedAdversary
    rw [hset_eq]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨scoreT t_max, ?_⟩ ?_
      · simp
      · rintro v hv
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hv
        obtain ⟨t', rfl⟩ := hv
        exact ht_max t' (Finset.mem_univ _)
    · refine le_csSup ?_ (by simp)
      exact (Finset.finite_toSet _).bddAbove
  refine ⟨t_max.1.1, t_max.1.2.1, t_max.1.2.2, t_max.2, hsup_eq, ?_⟩
  intro A' B' R' h'
  rw [hsup_eq]
  exact ht_max ⟨(A', B', R'), h'⟩ (Finset.mem_univ _)

theorem le_unweightedAdversary {n : ℕ} {f : BoolFun n} {A B : Finset (Cslib.BitString n)}
    {R : Finset (Cslib.BitString n × Cslib.BitString n)} (h : IsValidAdvTriple f A B R) :
    unweightedAdvScore A B h.2.2.2.1 h.2.2.2.2 R ≤ unweightedAdversary f := by
  have hf : ¬ IsConstant f := by
    obtain ⟨a, ha⟩ := h.2.2.2.1
    obtain ⟨b, hb⟩ := h.2.2.2.2
    exact not_isConstant_iff.mpr ⟨⟨a, h.1 a ha⟩, ⟨b, h.2.1 b hb⟩⟩
  obtain ⟨_, _, _, _, -, hmax⟩ := exists_attains_unweightedAdversary hf
  exact hmax A B R h

theorem unweightedAdversary_eq_zero_of_isConstant {n : ℕ} {f : BoolFun n} (hf : IsConstant f) :
    unweightedAdversary f = 0 := by
  have hemp : {v : ℝ | ∃ (A B : Finset (Cslib.BitString n))
      (R : Finset (Cslib.BitString n × Cslib.BitString n))
      (h : IsValidAdvTriple f A B R),
        v = unweightedAdvScore A B h.2.2.2.1 h.2.2.2.2 R} = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨A, B, R, h, -⟩
    obtain ⟨a, ha⟩ := h.2.2.2.1
    obtain ⟨b, hb⟩ := h.2.2.2.2
    exact not_isConstant_iff.mpr ⟨⟨a, h.1 a ha⟩, ⟨b, h.2.1 b hb⟩⟩ hf
  simp [unweightedAdversary, hemp]

theorem unweightedAdversary_nonneg {n : ℕ} (f : BoolFun n) :
    0 ≤ unweightedAdversary f := by
  by_cases hf : IsConstant f
  · simp [unweightedAdversary_eq_zero_of_isConstant hf]
  · obtain ⟨A, B, R, h, heq, -⟩ := exists_attains_unweightedAdversary hf
    rw [heq]
    exact Real.sqrt_nonneg _

/-- **Theorem 7.2** (Ambainis's quantum query lower bound [A02], `v019a007.tex:1932-1935`):
any `T`-query quantum algorithm computing `f` with bounded error `ε ≤ 1/2` satisfies
`(1 - 2 * √(ε * (1 - ε))) * Adv_u(f) ≤ 2 * T`. -/
theorem thm_ambainis_quantum_query {n : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → Cslib.Quantum.State n W →ₗᵢ[ℂ] Cslib.Quantum.State n W)
    {ψ₀ : Cslib.Quantum.State n W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S : Finset (Fin n × Bool × W)) {f : BoolFun n} {ε : ℝ}
    (h₁ : ∀ x, f x = true → 1 - ε ≤ Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T) S)
    (h₂ : ∀ y, f y = false → Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ y T) S ≤ ε)
    (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * unweightedAdversary f ≤ 2 * (T : ℝ) := by
  have hfactor_nn : 0 ≤ 1 - 2 * Real.sqrt (ε * (1 - ε)) := by
    have h4 : 4 * (ε * (1 - ε)) ≤ 1 := by nlinarith [sq_nonneg (2 * ε - 1)]
    have hsq : 2 * Real.sqrt (ε * (1 - ε)) ≤ 1 := by
      have hnn : 0 ≤ ε * (1 - ε) := mul_nonneg hε0 (by linarith)
      have := Real.sq_sqrt hnn
      nlinarith [Real.sqrt_nonneg (ε * (1 - ε)), sq_nonneg (2 * Real.sqrt (ε * (1 - ε)) - 1)]
    linarith
  by_cases hf : IsConstant f
  · rw [unweightedAdversary_eq_zero_of_isConstant hf, mul_zero]
    positivity
  · obtain ⟨A, B, R, h, heq, -⟩ := exists_attains_unweightedAdversary hf
    rw [heq]
    by_cases hm_zero : advM0 B h.2.2.2.2 R * advM1 A h.2.2.2.1 R = 0
    · have : (advM0 B h.2.2.2.2 R : ℝ) * advM1 A h.2.2.2.1 R = 0 := by exact_mod_cast hm_zero
      simp [unweightedAdvScore, this]
    · have hm1_pos : 1 ≤ advM1 A h.2.2.2.1 R :=
        Nat.pos_of_ne_zero (right_ne_zero_of_mul hm_zero)
      obtain ⟨a₀, ha₀⟩ := h.2.2.2.1
      have hR_a₀ : 1 ≤ (R.filter fun p => p.1 = a₀).card :=
        hm1_pos.trans (Finset.inf'_le _ ha₀)
      obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hR_a₀
      have hp₀R : p₀ ∈ R := (Finset.mem_filter.mp hp₀).1
      have hR_ne : R.Nonempty := ⟨p₀, hp₀R⟩
      -- p₀.1 ∈ A and p₀.2 ∈ B have different f-values, so they differ at some coordinate i₀
      have hp₀AB := h.2.2.1 p₀ hp₀R
      have hne_ab : p₀.1 ≠ p₀.2 := fun heq_ab => by
        have := (h.1 p₀.1 hp₀AB.1).symm.trans (heq_ab ▸ h.2.1 p₀.2 hp₀AB.2)
        exact Bool.noConfusion this
      obtain ⟨i₀, hi₀⟩ : ∃ i, p₀.1 i ≠ p₀.2 i := by
        by_contra hall
        push Not at hall
        exact hne_ab (funext hall)
      have hL1_pos : 1 ≤ advL1 A R := one_le_advL1_of_mem hp₀R hp₀AB.1 hi₀
      have hL0_pos : 1 ≤ advL0 B R := one_le_advL0_of_mem hp₀R hp₀AB.2 hi₀
      have hamb := Cslib.Quantum.one_sub_two_mul_sqrt_mul_sqrt_le_two_mul_mul_sqrt U hψ₀ T S hR_ne
        (fun p hp => h₁ p.1 (h.1 p.1 (h.2.2.1 p hp).1))
        (fun p hp => h₂ p.2 (h.2.1 p.2 (h.2.2.1 p hp).2))
        hε
        (m := advM1 A h.2.2.2.1 R) (m' := advM0 B h.2.2.2.2 R)
        (l := advL1 A R) (l' := advL0 B R)
        (fun p hp => advM1_le_card_filter h.2.2.2.1 R (h.2.2.1 p hp).1)
        (fun p hp => advM0_le_card_filter h.2.2.2.2 R (h.2.2.1 p hp).2)
        (fun p hp i => card_filter_le_advL1 R (h.2.2.1 p hp).1 i)
        (fun p hp i => card_filter_le_advL0 R (h.2.2.1 p hp).2 i)
      have hden_pos : 0 < Real.sqrt ((advL0 B R : ℝ) * advL1 A R) :=
        Real.sqrt_pos.mpr (by
          have : 1 ≤ advL0 B R * advL1 A R := Nat.mul_pos hL0_pos hL1_pos
          exact_mod_cast this)
      unfold unweightedAdvScore
      rw [Real.sqrt_div (by positivity), mul_div_assoc', div_le_iff₀ hden_pos]
      simpa [mul_comm (advM0 B h.2.2.2.2 R : ℝ), mul_comm (advL0 B R : ℝ)] using hamb

/-! ## Section 7.1: Soft-Adversary Bound (Definition 7.3, Proposition 7.4, Remark 7.8) -/

/-- Valid joint distribution $(\boldsymbol{a}, \boldsymbol{b})$ on $f^{-1}(1) \times f^{-1}(0)$
for the soft-adversary bound (`v019a007.tex:1953`). -/
@[expose] def IsSoftAdvDist {n : ℕ} (f : BoolFun n)
    (μ : PMF (Cslib.BitString n × Cslib.BitString n)) : Prop :=
  ∀ p ∈ μ.support, f p.1 = true ∧ f p.2 = false

/-- Maximal conditional coordinate disagreement given $\boldsymbol{b} = b$:
$q_0(\mu) = \max_{b \in \mathrm{supp}(\boldsymbol{b}),\, i \in [n]}
\Pr[\boldsymbol{a}_i \ne \boldsymbol{b}_i \mid \boldsymbol{b} = b]$ (`v019a007.tex:2011-2014`). -/
@[expose] noncomputable def softAdvQ0 {n : ℕ} (μ : PMF (Cslib.BitString n × Cslib.BitString n))
  : ℝ :=
  if h : (Finset.univ : Finset (Cslib.BitString n × Fin n)).Nonempty then
    Finset.univ.sup' h fun p => condProbPMF μ {q | q.1 p.2 ≠ q.2 p.2} {q | q.2 = p.1}
  else 0

/-- Maximal conditional coordinate disagreement given $\boldsymbol{a} = a$:
$q_1(\mu) = \max_{a \in \mathrm{supp}(\boldsymbol{a}),\, i \in [n]}
\Pr[\boldsymbol{a}_i \ne \boldsymbol{b}_i \mid \boldsymbol{a} = a]$ (`v019a007.tex:2014-2018`). -/
@[expose] noncomputable def softAdvQ1 {n : ℕ} (μ : PMF (Cslib.BitString n × Cslib.BitString n))
  : ℝ :=
  if h : (Finset.univ : Finset (Cslib.BitString n × Fin n)).Nonempty then
    Finset.univ.sup' h fun p => condProbPMF μ {q | q.1 p.2 ≠ q.2 p.2} {q | q.1 = p.1}
  else 0

/-- Soft-adversary objective of a distribution $\mu$ (`v019a007.tex:1945-1951`):
$\sqrt{\frac{1}{q_1(\mu)} \cdot \frac{1}{q_0(\mu)}}$. -/
@[expose] noncomputable def softAdvVal {n : ℕ} (μ : PMF (Cslib.BitString n × Cslib.BitString n))
  : ℝ :=
  Real.sqrt ((1 / softAdvQ1 μ) * (1 / softAdvQ0 μ))

theorem softAdvVal_eq {n : ℕ} (μ : PMF (Cslib.BitString n × Cslib.BitString n)) :
    softAdvVal μ = Real.sqrt ((1 / softAdvQ1 μ) * (1 / softAdvQ0 μ)) := rfl

theorem softAdvQ0_le_of_forall {n : ℕ} [NeZero n]
    {μ : PMF (Cslib.BitString n × Cslib.BitString n)} {q : ℝ}
    (h : ∀ b i, condProbPMF μ {p | p.1 i ≠ p.2 i} {p | p.2 = b} ≤ q) : softAdvQ0 μ ≤ q := by
  have hne : (Finset.univ : Finset (Cslib.BitString n × Fin n)).Nonempty := Finset.univ_nonempty
  simp only [softAdvQ0, hne, ↓reduceDIte]; exact Finset.sup'_le hne _ fun ⟨b, i⟩ _ => h b i

theorem softAdvQ1_le_of_forall {n : ℕ} [NeZero n]
    {μ : PMF (Cslib.BitString n × Cslib.BitString n)} {q : ℝ}
    (h : ∀ a i, condProbPMF μ {p | p.1 i ≠ p.2 i} {p | p.1 = a} ≤ q) : softAdvQ1 μ ≤ q := by
  have hne : (Finset.univ : Finset (Cslib.BitString n × Fin n)).Nonempty := Finset.univ_nonempty
  simp only [softAdvQ1, hne, ↓reduceDIte]; exact Finset.sup'_le hne _ fun ⟨a, i⟩ _ => h a i

/-- **Definition 7.3** (`def:soft-ambainis`, `v019a007.tex:1940-1954`):
the soft-adversary bound $\mathrm{Adv}_s(f)$, equal to `0` when $f$ is constant. -/
@[expose] noncomputable def softAdversary {n : ℕ} (f : BoolFun n) : ℝ :=
  sSup {v : ℝ | ∃ μ : PMF (Cslib.BitString n × Cslib.BitString n),
    IsSoftAdvDist f μ ∧ v = softAdvVal μ}

theorem condProb_le_softAdvQ0 {n : ℕ} [NeZero n]
    (μ : PMF (Cslib.BitString n × Cslib.BitString n)) (b : Cslib.BitString n) (i : Fin n) :
    condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.2 = b} ≤ softAdvQ0 μ := by
  have hne : (Finset.univ : Finset (Cslib.BitString n × Fin n)).Nonempty := Finset.univ_nonempty
  simp only [softAdvQ0, hne, ↓reduceDIte]
  exact Finset.le_sup'
    (fun p : Cslib.BitString n × Fin n => condProbPMF μ {q | q.1 p.2 ≠ q.2 p.2} {q | q.2 = p.1})
    (Finset.mem_univ (b, i))

theorem condProb_le_softAdvQ1 {n : ℕ} [NeZero n]
    (μ : PMF (Cslib.BitString n × Cslib.BitString n)) (a : Cslib.BitString n) (i : Fin n) :
    condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.1 = a} ≤ softAdvQ1 μ := by
  have hne : (Finset.univ : Finset (Cslib.BitString n × Fin n)).Nonempty := Finset.univ_nonempty
  simp only [softAdvQ1, hne, ↓reduceDIte]
  exact Finset.le_sup'
    (fun p : Cslib.BitString n × Fin n => condProbPMF μ {q | q.1 p.2 ≠ q.2 p.2} {q | q.1 = p.1})
    (Finset.mem_univ (a, i))

/-- Core averaging lower bound of **Remark 7.8** (`v019a007.tex:2080-2095`): for every valid
soft-adversary distribution $\mu$, both $q_0(\mu) \ge 1 / n$ and $q_1(\mu) \ge 1 / n$ (and both
are at most $1$). -/
theorem one_div_le_softAdvQ0_and_Q1 {n : ℕ} {f : BoolFun n}
    {μ : PMF (Cslib.BitString n × Cslib.BitString n)} (hμ : IsSoftAdvDist f μ) :
    1 / (n : ℝ) ≤ softAdvQ0 μ ∧ softAdvQ0 μ ≤ 1 ∧
      1 / (n : ℝ) ≤ softAdvQ1 μ ∧ softAdvQ1 μ ≤ 1 := by
  obtain ⟨p₀, hp₀⟩ := μ.support_nonempty
  have hf : ¬ IsConstant f :=
    not_isConstant_iff.mpr ⟨⟨p₀.1, (hμ p₀ hp₀).1⟩, ⟨p₀.2, (hμ p₀ hp₀).2⟩⟩
  have : NeZero n := neZero_of_not_isConstant hf
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hne : (Finset.univ : Finset (Cslib.BitString n × Fin n)).Nonempty := Finset.univ_nonempty
  have hcond_le1 : ∀ A B : Set (Cslib.BitString n × Cslib.BitString n),
      condProbPMF μ A B ≤ 1 := by
    intro A B
    exact condProbPMF_le_of_mul_le zero_le_one
      ((probPMF_mono μ Set.inter_subset_right).trans_eq (one_mul _).symm)
  have hq0_le1 : softAdvQ0 μ ≤ 1 := by
    simp only [softAdvQ0, hne, ↓reduceDIte]
    exact Finset.sup'_le hne _ fun p _ => hcond_le1 _ _
  have hq1_le1 : softAdvQ1 μ ≤ 1 := by
    simp only [softAdvQ1, hne, ↓reduceDIte]
    exact Finset.sup'_le hne _ fun p _ => hcond_le1 _ _
  -- At p₀.2, probPMF μ {q | q.2 = p₀.2} ≥ (μ p₀).toReal > 0, and every supported q differs on
  -- at least one coordinate!
  have hp₀_pos : 0 < (μ p₀).toReal := ENNReal.toReal_pos hp₀ (PMF.apply_ne_top _ _)
  have hb_pos : 0 < probPMF μ {q | q.2 = p₀.2} :=
    lt_of_lt_of_le hp₀_pos (by
      rw [← probPMF_singleton μ p₀]
      exact probPMF_mono μ fun q hq => by rw [Set.mem_singleton_iff.mp hq]; rfl)
  have ha_pos : 0 < probPMF μ {q | q.1 = p₀.1} :=
    lt_of_lt_of_le hp₀_pos (by
      rw [← probPMF_singleton μ p₀]
      exact probPMF_mono μ fun q hq => by rw [Set.mem_singleton_iff.mp hq]; rfl)
  have hsum_q0 : 1 ≤ ∑ i : Fin n,
      condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.2 = p₀.2} := by
    have h1 : ∀ i : Fin n, condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.2 = p₀.2} =
        probPMF μ ({q | q.1 i ≠ q.2 i} ∩ {q | q.2 = p₀.2}) / probPMF μ {q | q.2 = p₀.2} :=
      fun _ => condProbPMF_of_ne_zero _ _ _ hb_pos.ne'
    simp_rw [h1, ← Finset.sum_div, one_le_div hb_pos]
    calc probPMF μ {q | q.2 = p₀.2}
        = probPMF μ (({q | ∃ i : Fin n, q.1 i ≠ q.2 i} ∩ {q | q.2 = p₀.2})) :=
          probPMF_eq_of_support μ fun q hq_supp => by
            have hne_q : q.1 ≠ q.2 := fun heq =>
              Bool.noConfusion (((hμ q hq_supp).1).symm.trans (heq ▸ (hμ q hq_supp).2))
            have hex : ∃ i, q.1 i ≠ q.2 i := by
              by_contra hall; push Not at hall; exact hne_q (funext hall)
            exact ⟨fun h => ⟨hex, h⟩, fun h => h.2⟩
      _ = probPMF μ (⋃ i ∈ (Finset.univ : Finset (Fin n)),
            {q | q.1 i ≠ q.2 i} ∩ {q | q.2 = p₀.2}) := by
          congr 1; ext q; simp
      _ ≤ ∑ i : Fin n, probPMF μ ({q | q.1 i ≠ q.2 i} ∩ {q | q.2 = p₀.2}) :=
          probPMF_biUnion_le μ Finset.univ _
  have hsum_q1 : 1 ≤ ∑ i : Fin n,
      condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.1 = p₀.1} := by
    have h1 : ∀ i : Fin n, condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.1 = p₀.1} =
        probPMF μ ({q | q.1 i ≠ q.2 i} ∩ {q | q.1 = p₀.1}) / probPMF μ {q | q.1 = p₀.1} :=
      fun _ => condProbPMF_of_ne_zero _ _ _ ha_pos.ne'
    simp_rw [h1, ← Finset.sum_div, one_le_div ha_pos]
    calc probPMF μ {q | q.1 = p₀.1}
        = probPMF μ (({q | ∃ i : Fin n, q.1 i ≠ q.2 i} ∩ {q | q.1 = p₀.1})) :=
          probPMF_eq_of_support μ fun q hq_supp => by
            have hne_q : q.1 ≠ q.2 := fun heq =>
              Bool.noConfusion (((hμ q hq_supp).1).symm.trans (heq ▸ (hμ q hq_supp).2))
            have hex : ∃ i, q.1 i ≠ q.2 i := by
              by_contra hall; push Not at hall; exact hne_q (funext hall)
            exact ⟨fun h => ⟨hex, h⟩, fun h => h.2⟩
      _ = probPMF μ (⋃ i ∈ (Finset.univ : Finset (Fin n)),
            {q | q.1 i ≠ q.2 i} ∩ {q | q.1 = p₀.1}) := by
          congr 1; ext q; simp
      _ ≤ ∑ i : Fin n, probPMF μ ({q | q.1 i ≠ q.2 i} ∩ {q | q.1 = p₀.1}) :=
          probPMF_biUnion_le μ Finset.univ _
  have hq0_ge : 1 / (n : ℝ) ≤ softAdvQ0 μ := by
    rw [div_le_iff₀ hn_pos]
    have hle_n : ∑ i : Fin n, condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.2 = p₀.2} ≤
        (n : ℝ) * softAdvQ0 μ := by
      calc ∑ i : Fin n, condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.2 = p₀.2}
          ≤ ∑ _i : Fin n, softAdvQ0 μ :=
            Finset.sum_le_sum fun i _ => condProb_le_softAdvQ0 μ p₀.2 i
        _ = (n : ℝ) * softAdvQ0 μ := by simp
    linarith [mul_comm (softAdvQ0 μ) (n : ℝ)]
  have hq1_ge : 1 / (n : ℝ) ≤ softAdvQ1 μ := by
    rw [div_le_iff₀ hn_pos]
    have hle_n : ∑ i : Fin n, condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.1 = p₀.1} ≤
        (n : ℝ) * softAdvQ1 μ := by
      calc ∑ i : Fin n, condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.1 = p₀.1}
          ≤ ∑ _i : Fin n, softAdvQ1 μ :=
            Finset.sum_le_sum fun i _ => condProb_le_softAdvQ1 μ p₀.1 i
        _ = (n : ℝ) * softAdvQ1 μ := by simp
    linarith [mul_comm (softAdvQ1 μ) (n : ℝ)]
  exact ⟨hq0_ge, hq0_le1, hq1_ge, hq1_le1⟩

/-- Every non-constant Boolean function $f$ attains its soft-adversary bound $\mathrm{Adv}_s(f)$
at an explicit joint distribution $\mu_0$ on $f^{-1}(1) \times f^{-1}(0)$. -/
theorem exists_attains_softAdversary {n : ℕ} {f : BoolFun n} (hf : ¬ IsConstant f) :
    ∃ μ₀ : PMF (Cslib.BitString n × Cslib.BitString n),
      IsSoftAdvDist f μ₀ ∧
      softAdversary f = softAdvVal μ₀ ∧
      1 ≤ softAdversary f ∧
      ∀ μ : PMF (Cslib.BitString n × Cslib.BitString n),
        IsSoftAdvDist f μ → softAdvVal μ ≤ softAdversary f := by
  classical
  have : NeZero n := neZero_of_not_isConstant hf
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := not_isConstant_iff.mp hf
  let S : Finset (Cslib.BitString n × Cslib.BitString n) :=
    Finset.univ.filter fun q => f q.1 = true ∧ f q.2 = false
  have hS : S.Nonempty := ⟨(a₀, b₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀, hb₀⟩⟩
  have hI : (Finset.univ : Finset (Cslib.BitString n × Fin n)).Nonempty := Finset.univ_nonempty
  obtain ⟨μ₀, hμ₀_S, hmin⟩ := exists_min_prod_sup_condRatio hS
    hI (fun p q => decide (q.1 p.2 ≠ q.2 p.2)) (fun p q => decide (q.2 = p.1))
    hI (fun p q => decide (q.1 p.2 ≠ q.2 p.2)) (fun p q => decide (q.1 = p.1))
  have hμ₀_dist : IsSoftAdvDist f μ₀ := fun q hq => (Finset.mem_filter.mp (hμ₀_S q hq)).2
  have hdist_iff : ∀ μ, IsSoftAdvDist f μ ↔ ∀ q ∈ μ.support, q ∈ S := by
    intro μ
    refine ⟨fun h q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h q hq⟩,
      fun h q hq => (Finset.mem_filter.mp (h q hq)).2⟩
  have hQ_eq : ∀ μ,
      (Finset.univ.sup' hI fun p : Cslib.BitString n × Fin n =>
        condProbPMF μ {q | decide (q.1 p.2 ≠ q.2 p.2) = true} {q | decide (q.2 = p.1) = true}) =
        softAdvQ0 μ ∧
      (Finset.univ.sup' hI fun p : Cslib.BitString n × Fin n =>
        condProbPMF μ {q | decide (q.1 p.2 ≠ q.2 p.2) = true} {q | decide (q.1 = p.1) = true}) =
        softAdvQ1 μ := by
    intro μ
    simp [softAdvQ0, softAdvQ1, hI]
  have hval_le : ∀ μ, IsSoftAdvDist f μ → softAdvVal μ ≤ softAdvVal μ₀ := by
    intro μ hμ
    have hprod_le := hmin μ ((hdist_iff μ).mp hμ)
    rw [(hQ_eq μ).1, (hQ_eq μ).2, (hQ_eq μ₀).1, (hQ_eq μ₀).2] at hprod_le
    obtain ⟨hq0_ge, -, hq1_ge, -⟩ := one_div_le_softAdvQ0_and_Q1 hμ₀_dist
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hq0_pos : 0 < softAdvQ0 μ₀ := lt_of_lt_of_le (by positivity) hq0_ge
    have hq1_pos : 0 < softAdvQ1 μ₀ := lt_of_lt_of_le (by positivity) hq1_ge
    obtain ⟨hmq0_ge, -, hmq1_ge, -⟩ := one_div_le_softAdvQ0_and_Q1 hμ
    have hmq0_pos : 0 < softAdvQ0 μ := lt_of_lt_of_le (by positivity) hmq0_ge
    have hmq1_pos : 0 < softAdvQ1 μ := lt_of_lt_of_le (by positivity) hmq1_ge
    unfold softAdvVal
    refine Real.sqrt_le_sqrt ?_
    rw [one_div_mul_one_div, one_div_mul_one_div, mul_comm (softAdvQ1 μ), mul_comm (softAdvQ1 μ₀)]
    exact one_div_le_one_div_of_le (mul_pos hq0_pos hq1_pos) hprod_le
  have hsup_eq : softAdversary f = softAdvVal μ₀ :=
    le_antisymm
      (csSup_le ⟨softAdvVal μ₀, μ₀, hμ₀_dist, rfl⟩ fun _ ⟨μ, hμ, hv⟩ => hv ▸ hval_le μ hμ)
      (le_csSup ⟨softAdvVal μ₀, fun _ ⟨μ, hμ, hv⟩ => hv ▸ hval_le μ hμ⟩ ⟨μ₀, hμ₀_dist, rfl⟩)
  have hge1 : 1 ≤ softAdvVal μ₀ := by
    obtain ⟨hq0_ge, hq0_le1, hq1_ge, hq1_le1⟩ := one_div_le_softAdvQ0_and_Q1 hμ₀_dist
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hq0_pos : 0 < softAdvQ0 μ₀ := lt_of_lt_of_le (by positivity) hq0_ge
    have hq1_pos : 0 < softAdvQ1 μ₀ := lt_of_lt_of_le (by positivity) hq1_ge
    unfold softAdvVal; conv_lhs => rw [← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    have h1 : 1 ≤ 1 / softAdvQ1 μ₀ := (one_le_div hq1_pos).mpr hq1_le1
    have h0 : 1 ≤ 1 / softAdvQ0 μ₀ := (one_le_div hq0_pos).mpr hq0_le1
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (1 / softAdvQ1 μ₀) * (1 / softAdvQ0 μ₀) :=
          mul_le_mul h1 h0 zero_le_one (by positivity)
  refine ⟨μ₀, hμ₀_dist, hsup_eq, hsup_eq ▸ hge1, fun μ hμ => hsup_eq ▸ hval_le μ hμ⟩

theorem le_softAdversary {n : ℕ} {f : BoolFun n}
    {μ : PMF (Cslib.BitString n × Cslib.BitString n)} (hμ : IsSoftAdvDist f μ) :
    softAdvVal μ ≤ softAdversary f := by
  obtain ⟨p₀, hp₀⟩ := μ.support_nonempty
  have hf : ¬ IsConstant f :=
    not_isConstant_iff.mpr ⟨⟨p₀.1, (hμ p₀ hp₀).1⟩, ⟨p₀.2, (hμ p₀ hp₀).2⟩⟩
  obtain ⟨_, -, -, -, hmax⟩ := exists_attains_softAdversary hf
  exact hmax μ hμ

theorem softAdversary_eq_zero_of_isConstant {n : ℕ} {f : BoolFun n} (hf : IsConstant f) :
    softAdversary f = 0 := by
  have hemp : {v : ℝ | ∃ μ, IsSoftAdvDist f μ ∧ v = softAdvVal μ} = ∅ := by
    ext; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro μ hμ _
    obtain ⟨p₀, hp₀⟩ := μ.support_nonempty
    exact not_isConstant_iff.mpr ⟨⟨p₀.1, (hμ p₀ hp₀).1⟩, ⟨p₀.2, (hμ p₀ hp₀).2⟩⟩ hf
  simp [softAdversary, hemp]

theorem softAdversary_nonneg {n : ℕ} (f : BoolFun n) : 0 ≤ softAdversary f := by
  by_cases hf : IsConstant f
  · simp [softAdversary_eq_zero_of_isConstant hf]
  · obtain ⟨_, -, -, h1, -⟩ := exists_attains_softAdversary hf; linarith

/-- **Remark 7.8** (`remark:quadratic-barrier`, `v019a007.tex:2068-2096`):
for every Boolean function $f : \{0, 1\}^n \to \{0, 1\}$, $\mathrm{Adv}_s(f) \le n$. -/
theorem remark_quadratic_barrier {n : ℕ} (f : BoolFun n) :
    softAdversary f ≤ (n : ℝ) := by
  by_cases hf : IsConstant f
  · rw [softAdversary_eq_zero_of_isConstant hf]
    exact Nat.cast_nonneg n
  · have : NeZero n := neZero_of_not_isConstant hf
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    obtain ⟨μ₀, hμ₀, heq, -, -⟩ := exists_attains_softAdversary hf
    obtain ⟨hq0_ge, -, hq1_ge, -⟩ := one_div_le_softAdvQ0_and_Q1 hμ₀
    rw [heq]
    unfold softAdvVal
    have h0 : 1 / softAdvQ0 μ₀ ≤ n := by
      have := one_div_le_one_div_of_le (by positivity : 0 < 1 / (n : ℝ)) hq0_ge
      simpa using this
    have h1 : 1 / softAdvQ1 μ₀ ≤ n := by
      have := one_div_le_one_div_of_le (by positivity : 0 < 1 / (n : ℝ)) hq1_ge
      simpa using this
    rw [← Real.sqrt_sq hn_pos.le]
    refine Real.sqrt_le_sqrt ?_
    have hq1_pos : 0 < softAdvQ1 μ₀ := lt_of_lt_of_le (by positivity) hq1_ge
    nlinarith [one_div_pos.mpr hq1_pos]

/-- **Proposition 7.4** (`prop:Amb-Am`, `v019a007.tex:1964-1975`):
for every Boolean function $f : \{0, 1\}^n \to \{0, 1\}$,
  $\mathrm{Adv}_s(f) \ge \mathrm{Adv}_u(f)$. -/
theorem prop_Amb_Am {n : ℕ} (f : BoolFun n) :
    unweightedAdversary f ≤ softAdversary f := by
  classical
  by_cases hf : IsConstant f
  · rw [unweightedAdversary_eq_zero_of_isConstant hf]
    exact softAdversary_nonneg f
  · have : NeZero n := neZero_of_not_isConstant hf
    obtain ⟨A, B, R, h, heq, -⟩ := exists_attains_unweightedAdversary hf
    rw [heq]
    by_cases hm_zero : advM0 B h.2.2.2.2 R * advM1 A h.2.2.2.1 R = 0
    · have : (advM0 B h.2.2.2.2 R : ℝ) * advM1 A h.2.2.2.1 R = 0 := by exact_mod_cast hm_zero
      simp only [unweightedAdvScore, this, zero_div, Real.sqrt_zero]
      exact softAdversary_nonneg f
    · have hm0_pos : 1 ≤ advM0 B h.2.2.2.2 R :=
        Nat.pos_of_ne_zero (left_ne_zero_of_mul hm_zero)
      have hm1_pos : 1 ≤ advM1 A h.2.2.2.1 R :=
        Nat.pos_of_ne_zero (right_ne_zero_of_mul hm_zero)
      obtain ⟨a₀, ha₀⟩ := h.2.2.2.1
      have hRa₀ : 1 ≤ (R.filter fun p => p.1 = a₀).card := hm1_pos.trans (Finset.inf'_le _ ha₀)
      obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hRa₀
      have hR_ne : R.Nonempty := ⟨p₀, (Finset.mem_filter.mp hp₀).1⟩
      -- Uniform distribution over R
      let μ : PMF (Cslib.BitString n × Cslib.BitString n) := uniformOfFinset R hR_ne
      have hμ_dist : IsSoftAdvDist f μ := by
        intro q hq
        rw [mem_support_uniformOfFinset_iff hR_ne] at hq
        exact ⟨h.1 q.1 (h.2.2.1 q hq).1, h.2.1 q.2 (h.2.2.1 q hq).2⟩
      have hprob_R : ∀ (P : Cslib.BitString n × Cslib.BitString n → Prop) [DecidablePred P],
          probPMF μ {q | P q} = ((R.filter P).card : ℝ) / (R.card : ℝ) :=
        fun P _ => probPMF_uniformOfFinset hR_ne P
      have hRcard_pos : (0 : ℝ) < R.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hR_ne)
      -- Bound softAdvQ1 μ ≤ advL1 A R / advM1 A hA R
      have hne_univ : (Finset.univ : Finset (Cslib.BitString n × Fin n)).Nonempty :=
        Finset.univ_nonempty
      have hp₀R : p₀ ∈ R := (Finset.mem_filter.mp hp₀).1
      have hp₀AB := h.2.2.1 p₀ hp₀R
      have hne_ab : p₀.1 ≠ p₀.2 := fun heq_ab =>
        Bool.noConfusion ((h.1 p₀.1 hp₀AB.1).symm.trans (heq_ab ▸ h.2.1 p₀.2 hp₀AB.2))
      obtain ⟨i₀, hi₀⟩ : ∃ i, p₀.1 i ≠ p₀.2 i := by
        by_contra hall; push Not at hall; exact hne_ab (funext hall)
      have hL1_pos : 1 ≤ advL1 A R := one_le_advL1_of_mem hp₀R hp₀AB.1 hi₀
      have hL0_pos : 1 ≤ advL0 B R := one_le_advL0_of_mem hp₀R hp₀AB.2 hi₀
      have hQ1_le : softAdvQ1 μ ≤ (advL1 A R : ℝ) / (advM1 A h.2.2.2.1 R : ℝ) := by
        simp only [softAdvQ1, hne_univ, ↓reduceDIte]
        refine Finset.sup'_le hne_univ _ fun ⟨a, i⟩ _ => ?_
        refine condProbPMF_le_of_mul_le (by positivity) ?_
        have hinter : ({q : Cslib.BitString n × Cslib.BitString n | q.1 i ≠ q.2 i} ∩
            {q | q.1 = a}) = {q | q.1 i ≠ q.2 i ∧ q.1 = a} := rfl
        rw [hinter, hprob_R (fun q => q.1 i ≠ q.2 i ∧ q.1 = a), hprob_R (fun q => q.1 = a)]
        by_cases haA : a ∈ A
        · have hm1_a : (advM1 A h.2.2.2.1 R : ℝ) ≤ (R.filter fun q => q.1 = a).card := by
            exact_mod_cast advM1_le_card_filter h.2.2.2.1 R haA
          have hl1_ai : ((R.filter fun q => q.1 i ≠ q.2 i ∧ q.1 = a).card : ℝ) ≤ advL1 A R := by
            exact_mod_cast card_filter_le_advL1 R haA i
          have hm1_rpos : (0 : ℝ) < advM1 A h.2.2.2.1 R := by exact_mod_cast hm1_pos
          rw [div_eq_mul_inv, div_eq_mul_inv (a := ((R.filter fun q => q.1 = a).card : ℝ)),
            ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hRcard_pos.le)
          rw [div_mul_eq_mul_div, le_div_iff₀ hm1_rpos]
          exact (mul_le_mul_of_nonneg_left hm1_a (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hl1_ai (Nat.cast_nonneg _))
        · have h0L : (R.filter fun q => q.1 i ≠ q.2 i ∧ q.1 = a) = ∅ := by
            ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hqR _ hqa; exact haA (hqa ▸ (h.2.2.1 q hqR).1)
          rw [h0L, Finset.card_empty, Nat.cast_zero, zero_div]
          positivity
      have hQ0_le : softAdvQ0 μ ≤ (advL0 B R : ℝ) / (advM0 B h.2.2.2.2 R : ℝ) := by
        simp only [softAdvQ0, hne_univ, ↓reduceDIte]
        refine Finset.sup'_le hne_univ _ fun ⟨b, i⟩ _ => ?_
        refine condProbPMF_le_of_mul_le (by positivity) ?_
        have hinter : ({q : Cslib.BitString n × Cslib.BitString n | q.1 i ≠ q.2 i} ∩
            {q | q.2 = b}) = {q | q.1 i ≠ q.2 i ∧ q.2 = b} := rfl
        rw [hinter, hprob_R (fun q => q.1 i ≠ q.2 i ∧ q.2 = b), hprob_R (fun q => q.2 = b)]
        by_cases hbB : b ∈ B
        · have hm0_b : (advM0 B h.2.2.2.2 R : ℝ) ≤ (R.filter fun q => q.2 = b).card := by
            exact_mod_cast advM0_le_card_filter h.2.2.2.2 R hbB
          have hl0_bi : ((R.filter fun q => q.1 i ≠ q.2 i ∧ q.2 = b).card : ℝ) ≤ advL0 B R := by
            exact_mod_cast card_filter_le_advL0 R hbB i
          have hm0_rpos : (0 : ℝ) < advM0 B h.2.2.2.2 R := by exact_mod_cast hm0_pos
          rw [div_eq_mul_inv, div_eq_mul_inv (a := ((R.filter fun q => q.2 = b).card : ℝ)),
            ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hRcard_pos.le)
          rw [div_mul_eq_mul_div, le_div_iff₀ hm0_rpos]
          exact (mul_le_mul_of_nonneg_left hm0_b (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hl0_bi (Nat.cast_nonneg _))
        · have h0L : (R.filter fun q => q.1 i ≠ q.2 i ∧ q.2 = b) = ∅ := by
            ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hqR _ hqb; exact hbB (hqb ▸ (h.2.2.1 q hqR).2)
          rw [h0L, Finset.card_empty, Nat.cast_zero, zero_div]
          positivity
      refine ( ?_ : unweightedAdvScore A B h.2.2.2.1 h.2.2.2.2 R ≤ softAdvVal μ).trans
        (le_softAdversary hμ_dist)
      obtain ⟨hq0_ge, -, hq1_ge, -⟩ := one_div_le_softAdvQ0_and_Q1 hμ_dist
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      have hq0_pos : 0 < softAdvQ0 μ := lt_of_lt_of_le (by positivity) hq0_ge
      have hq1_pos : 0 < softAdvQ1 μ := lt_of_lt_of_le (by positivity) hq1_ge
      unfold unweightedAdvScore softAdvVal
      refine Real.sqrt_le_sqrt ?_
      have h1 : (advM1 A h.2.2.2.1 R : ℝ) / advL1 A R ≤ 1 / softAdvQ1 μ := by
        have hposL1 : (0 : ℝ) < advL1 A R := by exact_mod_cast hL1_pos
        have hposM1 : (0 : ℝ) < advM1 A h.2.2.2.1 R := by exact_mod_cast hm1_pos
        have := one_div_le_one_div_of_le hq1_pos hQ1_le
        rwa [one_div_div] at this
      have h0 : (advM0 B h.2.2.2.2 R : ℝ) / advL0 B R ≤ 1 / softAdvQ0 μ := by
        have := one_div_le_one_div_of_le hq0_pos hQ0_le
        rwa [one_div_div] at this
      calc ((advM0 B h.2.2.2.2 R : ℝ) * advM1 A h.2.2.2.1 R) / ((advL0 B R : ℝ) * advL1 A R)
          = ((advM1 A h.2.2.2.1 R : ℝ) / advL1 A R) * ((advM0 B h.2.2.2.2 R : ℝ) / advL0 B R) := by
            ring
        _ ≤ (1 / softAdvQ1 μ) * (1 / softAdvQ0 μ) :=
            mul_le_mul h1 h0 (by positivity) (by positivity)

/-! ## Appendix A: Information Theory Facts, Claim A.3, and Proposition 7.5 (`prop:L-Am`) -/

/-- **Fact A.2** (`fact:information-properties`, `v019a007.tex:2476-2496`): basic properties of
Shannon entropy, conditional entropy, mutual information, and conditional mutual information on
finite-support discrete random variables (recalled from `CslibFrontier.Probability`). -/
theorem fact_information_properties {X Y Z W : Type*} [Fintype X] [Finite Y] [Finite Z]
    [Finite W] (μX : PMF X) (μXY : PMF (X × Y)) (μZXY : PMF (Z × X × Y))
    (ν : PMF W) (fW : W → W) (fx : W → X) (fy : W → Y) (fz : W → Z) :
    (0 ≤ entropy μX ∧ entropy μX ≤ Real.logb 2 (Fintype.card X)) ∧
    (0 ≤ conditionalEntropy μXY ∧
      conditionalEntropy (μXY.map Prod.swap) ≤ entropy (μXY.map Prod.fst)) ∧
    (0 ≤ mutualInfo μXY ∧ mutualInfo μXY ≤ entropy (μXY.map Prod.snd)) ∧
    (0 ≤ condMutualInfo μZXY ∧
      condMutualInfo μZXY ≤ conditionalEntropy (μZXY.map (Prod.map id Prod.fst))) ∧
    mutualInfo (μXY.map Prod.swap) = mutualInfo μXY ∧
    condMutualInfo (ν.map fun ω => (fW ω, fx ω, (fy ω, fz ω))) =
      condMutualInfo (ν.map fun ω => (fW ω, fx ω, fz ω)) +
      condMutualInfo (ν.map fun ω => ((fW ω, fz ω), fx ω, fy ω)) := by
  refine ⟨⟨entropy_nonneg μX, entropy_le_log_card μX⟩,
    ⟨conditionalEntropy_nonneg μXY, ?_⟩,
    ⟨mutualInfo_nonneg μXY, mutualInfo_le_entropy_map_snd μXY⟩,
    ⟨condMutualInfo_nonneg μZXY, condMutualInfo_le_conditionalEntropy_fst μZXY⟩,
    ?_, ?_⟩
  · have h1 := mutualInfo_nonneg (μXY.map Prod.swap)
    have h2 := mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy (μXY.map Prod.swap)
    have h3 : (μXY.map Prod.swap).map Prod.snd = μXY.map Prod.fst := by
      rw [PMF.map_comp]; rfl
    rw [h3] at h2
    linarith
  · have hL := mutualInfo_map μXY Prod.snd Prod.fst
    have hR := mutualInfo_map μXY Prod.fst Prod.snd
    have hid : (μXY.map fun ω => (ω.1, ω.2)) = μXY := PMF.map_id μXY
    have hsw : (μXY.map fun ω => (ω.2, ω.1)) = μXY.map Prod.swap := rfl
    have hinj := entropy_map_of_injective μXY Prod.swap_injective
    rw [hsw, hinj] at hL
    rw [hid] at hR
    linarith
  · -- Chain rule I(X; Y, Z | W) = I(X; Z | W) + I(X; Y | W, Z)
    simp only [condMutualInfo_map]
    have e1 := entropy_map_eq_of_comp ν
      (F := fun ω => (fW ω, fx ω, (fy ω, fz ω)))
      (G := fun ω => ((fW ω, fz ω), fx ω, fy ω))
      (e := fun t => ((t.1, t.2.2.2), t.2.1, t.2.2.1))
      (fun s t h => by
        rcases s with ⟨w1, x1, y1, z1⟩; rcases t with ⟨w2, x2, y2, z2⟩
        simp only [Prod.mk.injEq] at h ⊢; tauto)
      (fun _ _ => rfl)
    have e3 := entropy_map_eq_of_comp ν
      (F := fun ω => (fW ω, (fy ω, fz ω)))
      (G := fun ω => ((fW ω, fz ω), fy ω))
      (e := fun t => ((t.1, t.2.2), t.2.1))
      (fun s t h => by
        rcases s with ⟨w1, y1, z1⟩; rcases t with ⟨w2, y2, z2⟩
        simp only [Prod.mk.injEq] at h ⊢; tauto)
      (fun _ _ => rfl)
    have e4 := entropy_map_eq_of_comp ν
      (F := fun ω => (fW ω, fx ω, fz ω))
      (G := fun ω => ((fW ω, fz ω), fx ω))
      (e := fun t => ((t.1, t.2.2), t.2.1))
      (fun s t h => by
        rcases s with ⟨w1, x1, z1⟩; rcases t with ⟨w2, x2, z2⟩
        simp only [Prod.mk.injEq] at h ⊢; tauto)
      (fun _ _ => rfl)
    linarith

/-- **Claim A.3** (`claim:internal-vs-external-information`, Barak–Braverman–Chen–Rao 2013,
`v019a007.tex:2500-2508`): for every deterministic protocol $\Pi$ invoked on random inputs
$(\boldsymbol{x}, \boldsymbol{y}) \sim \mu$, reaching random leaf $\boldsymbol{\ell}$,
$I(\boldsymbol{x}, \boldsymbol{y}; \boldsymbol{\ell}) \ge
I(\boldsymbol{x}; \boldsymbol{\ell} \mid \boldsymbol{y}) +
I(\boldsymbol{y}; \boldsymbol{\ell} \mid \boldsymbol{x})$. -/
public theorem claim_internal_vs_external_information {X Y Z : Type*} [Finite X] [Finite Y]
    (p : Protocol X Y Z) (μ : PMF (X × Y)) :
    internalInfoCost (p.transcriptLaw μ) ≤ externalInfoCost (p.transcriptLaw μ) :=
  p.internalInfoCost_le_externalInfoCost μ

private theorem probPMF_map_set {α β : Type*} [Fintype α] [Fintype β]
    (ν : PMF α) (f : α → β) (S : Set β) :
    probPMF (ν.map f) S = probPMF ν {a | f a ∈ S} :=
  probPMF_map ν f S

/-- **Proposition 7.5** (`prop:L-Am`, `v019a007.tex:1980-1982`, `2451-2574`):
for every Boolean function $f : \{0, 1\}^n \to \{0, 1\}$, $L(f) \ge \mathrm{Adv}_s(f)^2$. -/
theorem prop_L_Am {n : ℕ} (f : BoolFun n) :
    softAdversary f ^ 2 ≤ (formulaComplexity f : ℝ) := by
  classical
  by_cases hf : IsConstant f
  · rw [softAdversary_eq_zero_of_isConstant hf, zero_pow (by norm_num)]
    exact Nat.cast_nonneg _
  · have : NeZero n := neZero_of_not_isConstant hf
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    obtain ⟨μ, hμ, heq, -, -⟩ := exists_attains_softAdversary hf
    obtain ⟨hq0_ge, hq0_le1, hq1_ge, hq1_le1⟩ := one_div_le_softAdvQ0_and_Q1 hμ
    have hq0_pos : 0 < softAdvQ0 μ := lt_of_lt_of_le (by positivity) hq0_ge
    have hq1_pos : 0 < softAdvQ1 μ := lt_of_lt_of_le (by positivity) hq1_ge
    obtain ⟨p, hp_solves, hp_leaves⟩ := (thm_KW_connection hf).2.1
    let law := p.transcriptLaw μ
    -- Step 1: internalInfoCost law ≤ externalInfoCost law ≤ log₂ p.leafCount
    have hinfo_le : internalInfoCost law ≤ Real.logb 2 (p.leafCount : ℝ) := by
      have h1 := claim_internal_vs_external_information p μ
      have h2 := externalInfoCost_le_logb_card law
      simp only [Fintype.card_fin] at h2
      exact h1.trans h2
    -- Step 2: since (a, b) deterministically determines p.leaf a b,
    -- I(b; ℓ | a) = H(ℓ | a) and I(a; ℓ | b) = H(ℓ | b)!
    have hcmi_a : condMutualInfo (μ.map fun q => (q.1, q.2, p.leaf q.1 q.2)) =
        conditionalEntropy (μ.map fun q => (q.1, p.leaf q.1 q.2)) := by
      rw [condMutualInfo_map, conditionalEntropy]
      simp only [PMF.map_comp, Function.comp_def]
      have hinj1 : entropy (μ.map fun x => (x.1, x.2, p.leaf x.1 x.2)) =
          entropy (μ.map fun x => (x.1, x.2)) :=
        entropy_map_eq_of_comp μ (F := fun x => (x.1, x.2))
          (G := fun x => (x.1, x.2, p.leaf x.1 x.2))
          (e := fun t => (t.1, t.2, p.leaf t.1 t.2))
          (fun s t h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
          (fun _ _ => rfl)
      linarith
    have hcmi_b : condMutualInfo (μ.map fun q => (q.2, q.1, p.leaf q.1 q.2)) =
        conditionalEntropy (μ.map fun q => (q.2, p.leaf q.1 q.2)) := by
      rw [condMutualInfo_map, conditionalEntropy]
      simp only [PMF.map_comp, Function.comp_def]
      have hinj2 : entropy (μ.map fun x => (x.2, x.1, p.leaf x.1 x.2)) =
          entropy (μ.map fun x => (x.2, x.1)) :=
        entropy_map_eq_of_comp μ (F := fun x => (x.2, x.1))
          (G := fun x => (x.2, x.1, p.leaf x.1 x.2))
          (e := fun t => (t.1, t.2, p.leaf t.2 t.1))
          (fun s t h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
          (fun _ _ => rfl)
      linarith
    -- Step 3: H(ℓ | a) ≥ log₂(1 / q₁) and H(ℓ | b) ≥ log₂(1 / q₀)
    have hH_a : Real.logb 2 (1 / softAdvQ1 μ) ≤
        conditionalEntropy (μ.map fun q => (q.1, p.leaf q.1 q.2)) := by
      let J₁ := μ.map fun q => (q.1, p.leaf q.1 q.2)
      rw [conditionalEntropy_eq_sum_surprisal J₁]
      have hsum1 : ∑ pair : Cslib.BitString n × Fin p.leafCount, (J₁ pair).toReal = 1 :=
        sum_toReal_pmf J₁
      calc Real.logb 2 (1 / softAdvQ1 μ)
          = (∑ pair, (J₁ pair).toReal) * Real.logb 2 (1 / softAdvQ1 μ) := by rw [hsum1, one_mul]
        _ = ∑ pair, (J₁ pair).toReal * Real.logb 2 (1 / softAdvQ1 μ) := Finset.sum_mul _ _ _
        _ ≤ ∑ pair, (J₁ pair).toReal * surprisal (conditionalSnd J₁ pair.1) pair.2 := by
            refine Finset.sum_le_sum fun ⟨a, ℓ⟩ _ => ?_
            by_cases hJ0 : J₁ (a, ℓ) = 0
            · simp [hJ0]
            · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              have ha_supp : a ∈ (J₁.map Prod.fst).support := by
                rw [PMF.mem_support_map_iff]
                exact ⟨(a, ℓ), hJ0, rfl⟩
              have hcs_pos : 0 < (conditionalSnd J₁ a ℓ).toReal := by
                rw [conditionalSnd_apply J₁ a ha_supp ℓ]
                exact ENNReal.toReal_pos
                  (ENNReal.div_ne_zero.mpr ⟨hJ0, PMF.apply_ne_top _ _⟩)
                  (ENNReal.div_ne_top (PMF.apply_ne_top _ _) ha_supp)
              have hJ_prob : (J₁ (a, ℓ)).toReal =
                  probPMF μ {q | p.leaf q.1 q.2 = ℓ ∧ q.1 = a} := by
                rw [← probPMF_singleton J₁ (a, ℓ),
                  probPMF_map_set μ (fun q => (q.1, p.leaf q.1 q.2)) {(a, ℓ)}]
                congr 1; ext q; simp [and_comm]
              have hmarg_prob : ((J₁.map Prod.fst) a).toReal = probPMF μ {q | q.1 = a} := by
                have hm : J₁.map Prod.fst = μ.map Prod.fst := by
                  dsimp only [J₁]; rw [PMF.map_comp]; rfl
                rw [hm, ← probPMF_singleton (μ.map Prod.fst) a, probPMF_map_set μ Prod.fst {a}]
                rfl
              have hcs_le_q1 : (conditionalSnd J₁ a ℓ).toReal ≤ softAdvQ1 μ := by
                rw [conditionalSnd_apply J₁ a ha_supp ℓ, ENNReal.toReal_div,
                  hJ_prob, hmarg_prob]
                have hden_pos : 0 < probPMF μ {q | q.1 = a} := by
                  rw [← hmarg_prob]
                  exact ENNReal.toReal_pos ha_supp (PMF.apply_ne_top _ _)
                let xi := p.leafOutput ℓ
                have hle_diff : probPMF μ {q | p.leaf q.1 q.2 = ℓ ∧ q.1 = a} ≤
                    probPMF μ ({q | q.1 xi ≠ q.2 xi} ∩ {q | q.1 = a}) :=
                  probPMF_le_of_support μ fun q hq_supp hleaf => by
                    have hmem_rect := Protocol.leaf_eq_iff.mp hleaf.1
                    have hdiff : DiffersAt q.1 q.2 xi := by
                      have hdiff' := hp_solves q.1 (hμ q hq_supp).1 q.2 (hμ q hq_supp).2
                      rwa [Protocol.run_eq_leafOutput hmem_rect.1 hmem_rect.2] at hdiff'
                    exact ⟨hdiff, hleaf.2⟩
                calc probPMF μ {q | p.leaf q.1 q.2 = ℓ ∧ q.1 = a} / probPMF μ {q | q.1 = a}
                    ≤ probPMF μ ({q | q.1 xi ≠ q.2 xi} ∩ {q | q.1 = a}) /
                        probPMF μ {q | q.1 = a} :=
                      div_le_div_of_nonneg_right hle_diff hden_pos.le
                  _ = condProbPMF μ {q | q.1 xi ≠ q.2 xi} {q | q.1 = a} :=
                      (condProbPMF_of_ne_zero _ _ _ hden_pos.ne').symm
                  _ ≤ softAdvQ1 μ := condProb_le_softAdvQ1 μ a xi
              rw [surprisal, one_div, Real.logb_inv]
              exact neg_le_neg (Real.logb_le_logb_of_le (by norm_num) hcs_pos hcs_le_q1)
    have hH_b : Real.logb 2 (1 / softAdvQ0 μ) ≤
        conditionalEntropy (μ.map fun q => (q.2, p.leaf q.1 q.2)) := by
      let J₀ := μ.map fun q => (q.2, p.leaf q.1 q.2)
      rw [conditionalEntropy_eq_sum_surprisal J₀]
      have hsum1 : ∑ pair : Cslib.BitString n × Fin p.leafCount, (J₀ pair).toReal = 1 :=
        sum_toReal_pmf J₀
      calc Real.logb 2 (1 / softAdvQ0 μ)
          = (∑ pair, (J₀ pair).toReal) * Real.logb 2 (1 / softAdvQ0 μ) := by rw [hsum1, one_mul]
        _ = ∑ pair, (J₀ pair).toReal * Real.logb 2 (1 / softAdvQ0 μ) := Finset.sum_mul _ _ _
        _ ≤ ∑ pair, (J₀ pair).toReal * surprisal (conditionalSnd J₀ pair.1) pair.2 := by
            refine Finset.sum_le_sum fun ⟨b, ℓ⟩ _ => ?_
            by_cases hJ0 : J₀ (b, ℓ) = 0
            · simp [hJ0]
            · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              have hb_supp : b ∈ (J₀.map Prod.fst).support := by
                rw [PMF.mem_support_map_iff]
                exact ⟨(b, ℓ), hJ0, rfl⟩
              have hcs_pos : 0 < (conditionalSnd J₀ b ℓ).toReal := by
                rw [conditionalSnd_apply J₀ b hb_supp ℓ]
                exact ENNReal.toReal_pos
                  (ENNReal.div_ne_zero.mpr ⟨hJ0, PMF.apply_ne_top _ _⟩)
                  (ENNReal.div_ne_top (PMF.apply_ne_top _ _) hb_supp)
              have hJ_prob : (J₀ (b, ℓ)).toReal =
                  probPMF μ {q | p.leaf q.1 q.2 = ℓ ∧ q.2 = b} := by
                rw [← probPMF_singleton J₀ (b, ℓ),
                  probPMF_map_set μ (fun q => (q.2, p.leaf q.1 q.2)) {(b, ℓ)}]
                congr 1; ext q; simp [and_comm]
              have hmarg_prob : ((J₀.map Prod.fst) b).toReal = probPMF μ {q | q.2 = b} := by
                have hm : J₀.map Prod.fst = μ.map Prod.snd := by
                  dsimp only [J₀]; rw [PMF.map_comp]; rfl
                rw [hm, ← probPMF_singleton (μ.map Prod.snd) b, probPMF_map_set μ Prod.snd {b}]
                rfl
              have hcs_le_q0 : (conditionalSnd J₀ b ℓ).toReal ≤ softAdvQ0 μ := by
                rw [conditionalSnd_apply J₀ b hb_supp ℓ, ENNReal.toReal_div,
                  hJ_prob, hmarg_prob]
                have hden_pos : 0 < probPMF μ {q | q.2 = b} := by
                  rw [← hmarg_prob]
                  exact ENNReal.toReal_pos hb_supp (PMF.apply_ne_top _ _)
                let xi := p.leafOutput ℓ
                have hle_diff : probPMF μ {q | p.leaf q.1 q.2 = ℓ ∧ q.2 = b} ≤
                    probPMF μ ({q | q.1 xi ≠ q.2 xi} ∩ {q | q.2 = b}) :=
                  probPMF_le_of_support μ fun q hq_supp hleaf => by
                    have hmem_rect := Protocol.leaf_eq_iff.mp hleaf.1
                    have hdiff : DiffersAt q.1 q.2 xi := by
                      have hdiff' := hp_solves q.1 (hμ q hq_supp).1 q.2 (hμ q hq_supp).2
                      rwa [Protocol.run_eq_leafOutput hmem_rect.1 hmem_rect.2] at hdiff'
                    exact ⟨hdiff, hleaf.2⟩
                calc probPMF μ {q | p.leaf q.1 q.2 = ℓ ∧ q.2 = b} / probPMF μ {q | q.2 = b}
                    ≤ probPMF μ ({q | q.1 xi ≠ q.2 xi} ∩ {q | q.2 = b}) /
                        probPMF μ {q | q.2 = b} :=
                      div_le_div_of_nonneg_right hle_diff hden_pos.le
                  _ = condProbPMF μ {q | q.1 xi ≠ q.2 xi} {q | q.2 = b} :=
                      (condProbPMF_of_ne_zero _ _ _ hden_pos.ne').symm
                  _ ≤ softAdvQ0 μ := condProb_le_softAdvQ0 μ b xi
              rw [surprisal, one_div, Real.logb_inv]
              exact neg_le_neg (Real.logb_le_logb_of_le (by norm_num) hcs_pos hcs_le_q0)
    -- Step 4: Combine log₂(1/q₀) + log₂(1/q₁) ≤ log₂(p.leafCount) and exponentiate base 2!
    have hlog_sum : Real.logb 2 ((1 / softAdvQ1 μ) * (1 / softAdvQ0 μ)) ≤
        Real.logb 2 (p.leafCount : ℝ) := by
      rw [Real.logb_mul (one_div_ne_zero hq1_pos.ne') (one_div_ne_zero hq0_pos.ne')]
      have hcost : internalInfoCost law =
          condMutualInfo (μ.map fun q => (q.2, q.1, p.leaf q.1 q.2)) +
            condMutualInfo (μ.map fun q => (q.1, q.2, p.leaf q.1 q.2)) := by
        dsimp only [law]
        rw [Protocol.transcriptLaw_eq, internalInfoCost_map]
      linarith [hH_a, hH_b, hcmi_a, hcmi_b, hinfo_le]
    have hleaf_pos : (0 : ℝ) < p.leafCount := Nat.cast_pos.mpr p.leafCount_pos
    have hprod_pos : 0 < (1 / softAdvQ1 μ) * (1 / softAdvQ0 μ) := by positivity
    have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_sum
    rw [Real.rpow_logb (by norm_num) (by norm_num) hprod_pos,
      Real.rpow_logb (by norm_num) (by norm_num) hleaf_pos] at hrpow
    rw [heq, softAdvVal, Real.sq_sqrt hprod_pos.le, ← hp_leaves]
    exact hrpow

/-! ## Lemma 7.6: Constructing Hiding Projections from the Soft-Adversary Bound -/

/-- Single-variable projection constructed from a pair $(a, b) \in \{0, 1\}^n \times \{0, 1\}^n$
(`v019a007.tex:2001-2006`): maps $x_i$ to $a_i$ if $a_i = b_i$, to $y$ if $(a_i, b_i) = (1, 0)$,
and to $\overline{y}$ if $(a_i, b_i) = (0, 1)$. -/
def pairToSingleVarProj {n : ℕ} (a b : Cslib.BitString n) : Projection n 1 :=
  fun i =>
    if a i = b i then .const (a i)
    else if a i then .lit 0 false
    else .lit 0 true

private theorem pairToSingleVarProj_subst_true {n : ℕ} (a b : Cslib.BitString n) :
    (pairToSingleVarProj a b).substVar 0 true = fun i => .const (a i) := by
  funext i
  simp only [Projection.substVar_apply, pairToSingleVarProj]
  cases ha : a i <;> cases hb : b i <;> simp

private theorem pairToSingleVarProj_subst_false {n : ℕ} (a b : Cslib.BitString n) :
    (pairToSingleVarProj a b).substVar 0 false = fun i => .const (b i) := by
  funext i
  simp only [Projection.substVar_apply, pairToSingleVarProj]
  cases ha : a i <;> cases hb : b i <;> simp

private theorem pairToSingleVarProj_var?_iff {n : ℕ} (a b : Cslib.BitString n) (i : Fin n) :
    ((pairToSingleVarProj a b) i).var? = some 0 ↔ a i ≠ b i := by
  simp only [pairToSingleVarProj]
  cases ha : a i <;> cases hb : b i <;> simp

/-- **Lemma 7.6** (`lemma:ambainis-hiding`, `v019a007.tex:1988-2033`):
for every non-constant Boolean function $f : \{0, 1\}^n \to \{0, 1\}$, there exists a random
projection $\mu_{\mathrm{proj}} : \mathrm{PMF}\,(\mathrm{Projection}\,n\,1)$ to a single variable
$y$ that is $(1 / \mathrm{Adv}_s(f))$-hiding and satisfies that $f|_{\boldsymbol{\pi}}$ is
non-constant for every $\pi$ in the support of $\mu_{\mathrm{proj}}$ (hence with probability
$1$). -/
theorem lemma_ambainis_hiding {n : ℕ} {f : BoolFun n} (hf : ¬ IsConstant f) :
    ∃ μ_proj : PMF (Projection n 1),
      IsHidingProjection (1 / softAdversary f) μ_proj ∧
      (∀ π ∈ μ_proj.support, ¬ IsConstant (projFun f π)) ∧
      probPMF μ_proj {π | ¬ IsConstant (projFun f π)} = 1 := by
  classical
  have : NeZero n := neZero_of_not_isConstant hf
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨μ, hμ, heq, -, -⟩ := exists_attains_softAdversary hf
  obtain ⟨hq0_ge, -, hq1_ge, -⟩ := one_div_le_softAdvQ0_and_Q1 hμ
  have hq0_pos : 0 < softAdvQ0 μ := lt_of_lt_of_le (by positivity) hq0_ge
  have hq1_pos : 0 < softAdvQ1 μ := lt_of_lt_of_le (by positivity) hq1_ge
  let μ_proj : PMF (Projection n 1) := μ.map fun q => pairToSingleVarProj q.1 q.2
  have hprob_map : ∀ S : Set (Projection n 1),
      probPMF μ_proj S = probPMF μ {q | pairToSingleVarProj q.1 q.2 ∈ S} :=
    probPMF_map μ (fun q => pairToSingleVarProj q.1 q.2)
  -- Prove IsPairHidingProjection (softAdvQ0 μ) (softAdvQ1 μ) μ_proj
  have hpair : IsPairHidingProjection (softAdvQ0 μ) (softAdvQ1 μ) μ_proj := by
    refine ⟨hq0_pos.le, hq1_pos.le, fun π σ i j => ?_⟩
    rw [Subsingleton.elim j 0, hprob_map, hprob_map]
    change probPMF μ {q | ((pairToSingleVarProj q.1 q.2) i).var? = some 0 ∧
        (pairToSingleVarProj q.1 q.2).substVar 0 σ = π} ≤
      (if σ then softAdvQ1 μ else softAdvQ0 μ) *
        probPMF μ {q | (pairToSingleVarProj q.1 q.2).substVar 0 σ = π}
    -- Check whether π has the form (fun k => .const (z k)) for some z : BitString n
    by_cases hconst_proj : ∃ z : Cslib.BitString n, π = fun k => .const (z k)
    · obtain ⟨z, rfl⟩ := hconst_proj
      have hconst_inj : ∀ w : Cslib.BitString n,
          (fun k => (ProjVal.const (w k) : ProjVal 1)) = (fun k => .const (z k)) ↔ w = z := by
        intro w
        exact ⟨fun h => funext fun k => ProjVal.const.inj (congrFun h k), fun h => h ▸ rfl⟩
      cases σ
      · -- σ = false: substVar 0 false gives b!
        simp only [Bool.false_eq_true, ↓reduceIte]
        have heq_L : {q : Cslib.BitString n × Cslib.BitString n |
            ((pairToSingleVarProj q.1 q.2) i).var? = some 0 ∧
            (pairToSingleVarProj q.1 q.2).substVar 0 false = fun k => .const (z k)} =
            ({q | q.1 i ≠ q.2 i} ∩ {q | q.2 = z}) := by
          ext q
          simp [pairToSingleVarProj_var?_iff, pairToSingleVarProj_subst_false, hconst_inj]
        have heq_R : {q : Cslib.BitString n × Cslib.BitString n |
            (pairToSingleVarProj q.1 q.2).substVar 0 false = fun k => .const (z k)} =
            {q | q.2 = z} := by
          ext q
          simp [pairToSingleVarProj_subst_false, hconst_inj]
        rw [heq_L, heq_R]
        by_cases hden0 : probPMF μ {q | q.2 = z} = 0
        · have hnum0 : probPMF μ ({q | q.1 i ≠ q.2 i} ∩ {q | q.2 = z}) = 0 :=
            le_antisymm
              ((probPMF_mono μ Set.inter_subset_right).trans hden0.le)
              (probPMF_nonneg _ _)
          rw [hnum0, hden0, mul_zero]
        · have hden_pos : 0 < probPMF μ {q | q.2 = z} :=
            lt_of_le_of_ne (probPMF_nonneg _ _) (Ne.symm hden0)
          rw [← div_le_iff₀ hden_pos]
          have hc : probPMF μ ({q | q.1 i ≠ q.2 i} ∩ {q | q.2 = z}) / probPMF μ {q | q.2 = z} =
              condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.2 = z} :=
            (condProbPMF_of_ne_zero _ _ _ hden0).symm
          rw [hc]
          exact condProb_le_softAdvQ0 μ z i
      · -- σ = true: substVar 0 true gives a!
        simp only [↓reduceIte]
        have heq_L : {q : Cslib.BitString n × Cslib.BitString n |
            ((pairToSingleVarProj q.1 q.2) i).var? = some 0 ∧
            (pairToSingleVarProj q.1 q.2).substVar 0 true = fun k => .const (z k)} =
            ({q | q.1 i ≠ q.2 i} ∩ {q | q.1 = z}) := by
          ext q
          simp [pairToSingleVarProj_var?_iff, pairToSingleVarProj_subst_true, hconst_inj]
        have heq_R : {q : Cslib.BitString n × Cslib.BitString n |
            (pairToSingleVarProj q.1 q.2).substVar 0 true = fun k => .const (z k)} =
            {q | q.1 = z} := by
          ext q
          simp [pairToSingleVarProj_subst_true, hconst_inj]
        rw [heq_L, heq_R]
        by_cases hden0 : probPMF μ {q | q.1 = z} = 0
        · have hnum0 : probPMF μ ({q | q.1 i ≠ q.2 i} ∩ {q | q.1 = z}) = 0 :=
            le_antisymm
              ((probPMF_mono μ Set.inter_subset_right).trans hden0.le)
              (probPMF_nonneg _ _)
          rw [hnum0, hden0, mul_zero]
        · have hden_pos : 0 < probPMF μ {q | q.1 = z} :=
            lt_of_le_of_ne (probPMF_nonneg _ _) (Ne.symm hden0)
          rw [← div_le_iff₀ hden_pos]
          have hc : probPMF μ ({q | q.1 i ≠ q.2 i} ∩ {q | q.1 = z}) / probPMF μ {q | q.1 = z} =
              condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.1 = z} :=
            (condProbPMF_of_ne_zero _ _ _ hden0).symm
          rw [hc]
          exact condProb_le_softAdvQ1 μ z i
    · -- π is not all-constant, so substVar 0 σ NEVER equals π (both sides are 0)!
      push Not at hconst_proj
      have hnot_eq : ∀ q : Cslib.BitString n × Cslib.BitString n,
          (pairToSingleVarProj q.1 q.2).substVar 0 σ ≠ π := by
        intro q heq_π
        cases σ
        · rw [pairToSingleVarProj_subst_false] at heq_π
          exact hconst_proj q.2 heq_π.symm
        · rw [pairToSingleVarProj_subst_true] at heq_π
          exact hconst_proj q.1 heq_π.symm
      have h0L : probPMF μ {q | ((pairToSingleVarProj q.1 q.2) i).var? = some 0 ∧
          (pairToSingleVarProj q.1 q.2).substVar 0 σ = π} = 0 :=
        probPMF_eq_zero_of_forall_notMem μ fun q h => hnot_eq q h.2
      have h0R : probPMF μ {q | (pairToSingleVarProj q.1 q.2).substVar 0 σ = π} = 0 :=
        probPMF_eq_zero_of_forall_notMem μ fun q h => hnot_eq q h
      rw [h0L, h0R, mul_zero]
  have hq_eq : 1 / softAdversary f = Real.sqrt (softAdvQ0 μ * softAdvQ1 μ) := by
    rw [heq, softAdvVal, one_div_mul_one_div, mul_comm (softAdvQ1 μ)]
    simp only [one_div, Real.sqrt_inv, inv_inv]
  have hsupp_nonconst : ∀ π ∈ μ_proj.support, ¬ IsConstant (projFun f π) := by
    intro π hπ
    rw [PMF.mem_support_map_iff] at hπ
    obtain ⟨q, hq_supp, rfl⟩ := hπ
    rw [not_isConstant_iff]
    refine ⟨⟨fun _ => true, ?_⟩, ⟨fun _ => false, ?_⟩⟩
    · have heval1 : (pairToSingleVarProj q.1 q.2).eval (fun _ => true) = q.1 := by
        funext i
        simp only [Projection.eval_apply, pairToSingleVarProj]
        cases ha : q.1 i <;> cases hb : q.2 i <;> simp
      simp [projFun_apply, heval1, (hμ q hq_supp).1]
    · have heval0 : (pairToSingleVarProj q.1 q.2).eval (fun _ => false) = q.2 := by
        funext i
        simp only [Projection.eval_apply, pairToSingleVarProj]
        cases ha : q.1 i <;> cases hb : q.2 i <;> simp
      simp [projFun_apply, heval0, (hμ q hq_supp).2]
  have hprob1 : probPMF μ_proj {π | ¬ IsConstant (projFun f π)} = 1 :=
    probPMF_eq_one_of_support μ_proj hsupp_nonconst
  exact ⟨μ_proj, ⟨softAdvQ0 μ, softAdvQ1 μ, hpair, hq_eq⟩, hsupp_nonconst, hprob1⟩

end Papers.arxiv_2012_02210
