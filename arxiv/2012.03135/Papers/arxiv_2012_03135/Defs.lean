module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masatoshi Noumi, Ayako Sano, "An infinite
   family of higher-order difference operators that commute with Ruijsenaars operators of type
   A", arXiv:2012.03135, https://arxiv.org/abs/2012.03135, DOI:
   https://doi.org/10.1007/s11005-021-01435-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RuijsenaarsMacdonald.DifferenceAlgebra
public import PaperLib.Analysis.RuijsenaarsMacdonald.FrobeniusDeterminant
public import PaperLib.Analysis.RuijsenaarsMacdonald.HirotaTheta
public import PaperLib.Analysis.RuijsenaarsMacdonald.ThetaVanishing

/-!
# Ruijsenaars Operators and Higher-Order Difference Operators of Type $A$: Core Definitions

This module defines the algebraic and analytic objects introduced in Section 1 of Noumi and Sano
(`arXiv:2012.03135`):

* **Subset indicator vectors (`indicatorVec`)**: $\epsilon_I \in \mathbb{N}^n$ for
  $I \subseteq \{1, \ldots, n\}$, with evaluation, support, and sum APIs.
* **Ruijsenaars operators (`ruijsenaarsOp`)**: the linear difference operators $D_r = D_r^x$
  ($r \in \mathbb{N}$) in $n$ variables with parameters $(\delta, \kappa)$ associated with an
  entire Hirota function $[z]$ (`Complex.IsHirotaEntire`), realized inside the skew-monoid
  difference operator algebra `RuijsenaarsMacdonald.ShiftDiffOp (Complex.shiftAct f n δ)` on the
  regular shift locus `Complex.RegularShiftLocus f n δ`, together with the generated subalgebra
  $\mathcal{R} = \mathbb{C}[D_1, \ldots, D_n]$ (`ruijsenaarsSubalgebra`).
* **Higher-order Noumi--Sano difference operators (`higherRuijsenaarsOp`)**: the infinite family
  $H_l = H_l^x$ ($l \in \mathbb{N}$) defined via difference products `RuijsenaarsMacdonald.diffProd`
  and $\delta$-shifted factorials `RuijsenaarsMacdonald.thetaShiftFac`, together with both
  equivalent expressions (1.6) and (1.7) from Section 1 and Section 2 coefficient formulas.

## Main declarations

* `Papers.arxiv_2012_03135.indicatorVec`: indicator multi-index $\epsilon_I \in \mathbb{N}^n$.
* `Papers.arxiv_2012_03135.ruijsenaarsCoeff`: coefficient function
  $A_I(x) = \prod_{i \in I, j \notin I} [x_i - x_j + \kappa] / [x_i - x_j]$, with its
  difference-product reformulation `ruijsenaarsCoeff_eq_diffProd_div` (2.3).
* `Papers.arxiv_2012_03135.ruijsenaarsOp`: the Ruijsenaars difference operator $D_r^x$ (1.4),
  satisfying `ruijsenaarsOp_zero` ($D_0 = 1$) and `ruijsenaarsOp_gt` ($D_r = 0$ for $r > n$).
* `Papers.arxiv_2012_03135.ruijsenaarsSubalgebra`: the $\mathbb{C}$-subalgebra
  $\mathcal{R} = \mathbb{C}[D_1, \ldots, D_n]$.
* `Papers.arxiv_2012_03135.higherCoeff`: coefficient function $H_\mu(x)$ in both the
  $(i, j)$-product form (1.7) and the $(j, i)$-product form `higherCoeff_eq_swap` (2.4).
* `Papers.arxiv_2012_03135.higherRuijsenaarsOp`: the higher-order difference operator $H_l^x$
  (1.7), with `higherRuijsenaarsOp_zero` ($H_0 = 1$) and `higherRuijsenaarsOp_eq_explicit`
  matching the expanded triple-product formula (1.6).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.03135`):
* Lines 85--136 (Section 1): Hirota three-term setup (`Complex.IsHirotaEntire`), Ruijsenaars
  operators $D_r^x$, base conventions $D_0 = 1$ and $D_r = 0$ ($r > n$), and subalgebra
  $\mathcal{R} = \mathbb{C}[D_1, \ldots, D_n]$.
* Lines 138--169: higher-order operators $H_l^x$, expanded product formula
  (1.6), compact difference-product / $\delta$-shifted factorial formula (1.7).
* Lines 425--440 (Section 2): $A_I(x) = \Delta(x + \epsilon_I \kappa) / \Delta(x)$ and $H_\mu(x)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03135

open Finset RuijsenaarsMacdonald
open scoped BigOperators

/-! ### 1. Multi-index indicator vectors and regular shift locus helpers -/

/-- The indicator multi-index $\epsilon_I \in \mathbb{N}^n$ of a subset
$I \subseteq \mathrm{Fin}\,n$, taking value `1` on `I` and `0` outside `I`. -/
def indicatorVec {n : ℕ} (I : Finset (Fin n)) : Fin n → ℕ :=
  fun i ↦ if i ∈ I then 1 else 0

/-- Unapplied definitional expansion of `indicatorVec`. -/
theorem indicatorVec_def {n : ℕ} (I : Finset (Fin n)) :
    indicatorVec I = fun i ↦ if i ∈ I then 1 else 0 := by
  rfl

@[simp, grind =]
theorem indicatorVec_apply {n : ℕ} (I : Finset (Fin n)) (i : Fin n) :
    indicatorVec I i = if i ∈ I then 1 else 0 := by
  rfl

@[simp, grind =]
theorem indicatorVec_empty (n : ℕ) : indicatorVec (∅ : Finset (Fin n)) = 0 := by
  ext i; simp [indicatorVec_apply]

/-- When `i ∈ I`, `indicatorVec I i = 1`. -/
@[grind =]
theorem indicatorVec_apply_of_mem {n : ℕ} {I : Finset (Fin n)} {i : Fin n} (hi : i ∈ I) :
    indicatorVec I i = 1 := by
  simp [hi]

/-- When `i ∉ I`, `indicatorVec I i = 0`. -/
@[grind =]
theorem indicatorVec_apply_of_notMem {n : ℕ} {I : Finset (Fin n)} {i : Fin n} (hi : i ∉ I) :
    indicatorVec I i = 0 := by
  simp [hi]

/-- The total degree $|\epsilon_I| = \sum_{i=1}^n (\epsilon_I)_i$ equals $|I|$. -/
@[grind =]
theorem sum_indicatorVec {n : ℕ} (I : Finset (Fin n)) :
    ∑ i : Fin n, indicatorVec I i = I.card := by
  simp [indicatorVec_apply]

/-- `indicatorVec` is injective on `Finset (Fin n)`. -/
theorem indicatorVec_injective (n : ℕ) :
    Function.Injective (indicatorVec (n := n)) := by
  intro I J h
  ext i
  have hi := congrFun h i
  by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;> simp_all

/-- Adding $\mu \delta$ (`μ : Fin n → ℕ`) to a point in `Complex.RegularShiftLocus f n δ` inside
the subtype. -/
def shiftPoint {f : ℂ → ℂ} {n : ℕ} {δ : ℂ}
    (x : Complex.RegularShiftLocus f n δ) (μ : Fin n → ℕ) :
    Complex.RegularShiftLocus f n δ :=
  ⟨fun i ↦ x.1 i + (μ i : ℂ) * δ, Complex.mem_regularShiftLocus_add_nsmul x.2 μ⟩

/-- Definitional expansion of `shiftPoint`. -/
theorem shiftPoint_def {f : ℂ → ℂ} {n : ℕ} {δ : ℂ}
    (x : Complex.RegularShiftLocus f n δ) (μ : Fin n → ℕ) :
    shiftPoint x μ =
      ⟨fun i ↦ x.1 i + (μ i : ℂ) * δ, Complex.mem_regularShiftLocus_add_nsmul x.2 μ⟩ := by
  rfl

@[simp, grind =]
theorem coe_shiftPoint_apply {f : ℂ → ℂ} {n : ℕ} {δ : ℂ}
    (x : Complex.RegularShiftLocus f n δ) (μ : Fin n → ℕ) (i : Fin n) :
    (shiftPoint x μ).1 i = x.1 i + (μ i : ℂ) * δ := by
  rfl

@[simp, grind =]
theorem shiftPoint_zero {f : ℂ → ℂ} {n : ℕ} {δ : ℂ}
    (x : Complex.RegularShiftLocus f n δ) :
    shiftPoint x 0 = x := by
  ext i; simp

@[simp, grind =]
theorem shiftPoint_add {f : ℂ → ℂ} {n : ℕ} {δ : ℂ}
    (x : Complex.RegularShiftLocus f n δ) (μ ν : Fin n → ℕ) :
    shiftPoint (shiftPoint x μ) ν = shiftPoint x (μ + ν) := by
  ext i; simp [add_mul, add_assoc]

/-- Abbreviation for the algebra of $\delta$-shift difference operators on
`Complex.RegularShiftLocus f n δ → ℂ`. -/
abbrev DiffOp (f : ℂ → ℂ) (n : ℕ) (δ : ℂ) : Type :=
  ShiftDiffOp (Complex.shiftAct f n δ)

/-! ### 2. Ruijsenaars difference operators $D_r^x$ and subalgebra $\mathcal{R}$ -/

/-- The subset coefficient $A_I(x) = \prod_{i \in I, j \notin I} [x_i - x_j + \kappa] / [x_i - x_j]$
of the Ruijsenaars operator $D_r^x$ on `Complex.RegularShiftLocus f n δ`. -/
noncomputable def ruijsenaarsCoeff (f : ℂ → ℂ) {n : ℕ} (δ κ : ℂ) (I : Finset (Fin n))
    (x : Complex.RegularShiftLocus f n δ) : ℂ :=
  ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (x.1 i - x.1 j + κ) / f (x.1 i - x.1 j)

/-- Unapplied definitional formula for `ruijsenaarsCoeff`. -/
theorem ruijsenaarsCoeff_def (f : ℂ → ℂ) {n : ℕ} (δ κ : ℂ) (I : Finset (Fin n)) :
    ruijsenaarsCoeff f δ κ I = fun x ↦
      ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (x.1 i - x.1 j + κ) / f (x.1 i - x.1 j) := by
  rfl

@[simp, grind =]
theorem ruijsenaarsCoeff_apply (f : ℂ → ℂ) {n : ℕ} (δ κ : ℂ) (I : Finset (Fin n))
    (x : Complex.RegularShiftLocus f n δ) :
    ruijsenaarsCoeff f δ κ I x =
      ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (x.1 i - x.1 j + κ) / f (x.1 i - x.1 j) := by
  rfl

@[simp, grind =]
theorem ruijsenaarsCoeff_empty (f : ℂ → ℂ) {n : ℕ} (δ κ : ℂ) :
    ruijsenaarsCoeff f δ κ (∅ : Finset (Fin n)) = 1 := by
  ext x; simp

@[simp, grind =]
theorem ruijsenaarsCoeff_univ (f : ℂ → ℂ) {n : ℕ} (δ κ : ℂ) :
    ruijsenaarsCoeff f δ κ (Finset.univ : Finset (Fin n)) = 1 := by
  ext x; simp

/-- General difference-product ratio identity
$\Delta(x + \epsilon_I \kappa) / \Delta(x) =
\prod_{i \in I, j \notin I} [x_i - x_j + \kappa] / [x_i - x_j]$
for any odd function $f$ (`f (-w) = -f w`) when pairwise differences $f(x_i - x_j)$ ($i \ne j$)
do not vanish (Section 2, equation (2.3)). -/
theorem diffProd_shift_indicatorVec_div {f : ℂ → ℂ} (hf_neg : ∀ w, f (-w) = -f w)
    {n : ℕ} {x : Fin n → ℂ} (hx : ∀ i j : Fin n, i ≠ j → f (x i - x j) ≠ 0)
    (I : Finset (Fin n)) (κ : ℂ) :
    diffProd f (fun i ↦ x i + (indicatorVec I i : ℂ) * κ) / diffProd f x =
      ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (x i - x j + κ) / f (x i - x j) := by
  have hpair : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i,
      f ((x i + (indicatorVec I i : ℂ) * κ) - (x j + (indicatorVec I j : ℂ) * κ)) /
          f (x i - x j) =
        if i ∈ I ∧ j ∉ I then f (x i - x j + κ) / f (x i - x j)
        else if j ∈ I ∧ i ∉ I then f (x j - x i + κ) / f (x j - x i)
        else 1 := by
    intro i j hj
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    have hne : f (x i - x j) ≠ 0 := hx i j hij
    by_cases hiI : i ∈ I <;> by_cases hjI : j ∈ I
    · simp only [indicatorVec_apply, hiI, hjI, ↓reduceIte, Nat.cast_one, one_mul, not_true_eq_false,
        and_false]
      rw [show x i + κ - (x j + κ) = x i - x j by ring, div_self hne]
    · simp only [indicatorVec_apply, hiI, hjI, ↓reduceIte, Nat.cast_one, one_mul, Nat.cast_zero,
        zero_mul, add_zero, not_false_eq_true, and_self]
      congr 2; ring
    · simp only [indicatorVec_apply, hiI, hjI, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero,
        Nat.cast_one, one_mul, false_and, not_false_eq_true, and_self]
      rw [show x i - (x j + κ) = -(x j - x i + κ) by ring,
        show x i - x j = -(x j - x i) by ring, hf_neg, hf_neg, neg_div_neg_eq]
    · simp only [indicatorVec_apply, hiI, hjI, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero,
        false_and, div_self hne]
  rw [diffProd_def, diffProd_def, ← Finset.prod_div_distrib]
  simp_rw [← Finset.prod_div_distrib]
  have hlhs :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          f ((x i + (indicatorVec I i : ℂ) * κ) - (x j + (indicatorVec I j : ℂ) * κ)) /
            f (x i - x j)) =
        ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
          (if p.1 ∈ I ∧ p.2 ∉ I then f (x p.1 - x p.2 + κ) / f (x p.1 - x p.2)
           else if p.2 ∈ I ∧ p.1 ∉ I then f (x p.2 - x p.1 + κ) / f (x p.2 - x p.1)
           else 1) := by
    rw [Finset.prod_sigma' (Finset.univ : Finset (Fin n)) (fun i : Fin n ↦ Finset.Ioi i)]
    refine Finset.prod_bij (fun s _ ↦ (s.1, s.2))
      (fun s hs ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_Ioi.mp (Finset.mem_sigma.mp hs).2⟩)
      (fun s₁ _ s₂ _ h ↦ by cases s₁; cases s₂; cases h; rfl)
      (fun p hp ↦ ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      (fun s hs ↦ hpair s.1 s.2 (Finset.mem_sigma.mp hs).2)
  rw [hlhs]
  let P := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)
  let P₁ := P.filter (fun p ↦ p.1 ∈ I ∧ p.2 ∉ I)
  let P₂ := P.filter (fun p ↦ p.2 ∈ I ∧ p.1 ∉ I)
  have hdisj : Disjoint P₁ P₂ := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ h1.2 h2.1
  have hprod_split :
      (∏ p ∈ P,
        (if p.1 ∈ I ∧ p.2 ∉ I then f (x p.1 - x p.2 + κ) / f (x p.1 - x p.2)
         else if p.2 ∈ I ∧ p.1 ∉ I then f (x p.2 - x p.1 + κ) / f (x p.2 - x p.1)
         else 1)) =
      (∏ p ∈ P₁, f (x p.1 - x p.2 + κ) / f (x p.1 - x p.2)) *
        (∏ p ∈ P₂, f (x p.2 - x p.1 + κ) / f (x p.2 - x p.1)) := by
    have hsub : P₁ ∪ P₂ ⊆ P :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_congr rfl fun p hp ↦ ?_
        have h1 := (Finset.mem_filter.mp hp).2
        simp [h1]
      · refine Finset.prod_congr rfl fun p hp ↦ ?_
        have h2 := (Finset.mem_filter.mp hp).2
        have hn1 : ¬(p.1 ∈ I ∧ p.2 ∉ I) := fun h1 ↦ h1.2 h2.1
        rw [ite_eq_right hn1, ite_eq_left h2]
    · intro p hp hnot
      simp only [Finset.mem_union, P₁, P₂, Finset.mem_filter, hp, true_and, not_or] at hnot
      simp [hnot.1, hnot.2]
  rw [hprod_split, ← Finset.prod_product']
  let Q := I ×ˢ (Finset.univ \ I)
  have hQ_part : I ×ˢ (Finset.univ \ I) =
      Q.filter (fun q ↦ q.1 < q.2) ∪ Q.filter (fun q ↦ q.2 < q.1) := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, Q, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    refine ⟨fun hq ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hne : q.1 ≠ q.2 := fun heq ↦ hq.2 (heq ▸ hq.1)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hq, hlt⟩
    · exact Or.inr ⟨hq, hgt⟩
  have hQ_disj : Disjoint (Q.filter (fun q ↦ q.1 < q.2)) (Q.filter (fun q ↦ q.2 < q.1)) :=
    Finset.disjoint_filter.mpr fun q _ h1 h2 ↦ lt_asymm h1 h2
  rw [hQ_part, Finset.prod_union hQ_disj]
  congr 1
  · refine Finset.prod_bij (fun p _ ↦ p)
      (fun p hp ↦ by
        simp only [P₁, P, Finset.mem_filter, Finset.mem_univ, true_and, Q, Finset.mem_product,
          Finset.mem_sdiff] at hp ⊢
        exact ⟨⟨hp.2.1, hp.2.2⟩, hp.1⟩)
      (fun _ _ _ _ h ↦ h)
      (fun q hq ↦ ⟨q, by
        simp only [P₁, P, Finset.mem_filter, Finset.mem_univ, true_and, Q, Finset.mem_product,
          Finset.mem_sdiff] at hq ⊢
        exact ⟨hq.2, hq.1.1, hq.1.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  · refine Finset.prod_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        simp only [P₂, P, Finset.mem_filter, Finset.mem_univ, true_and, Q, Finset.mem_product,
          Finset.mem_sdiff] at hp ⊢
        exact ⟨⟨hp.2.1, hp.2.2⟩, hp.1⟩)
      (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
      (fun q hq ↦ ⟨(q.2, q.1), by
        simp only [P₂, P, Finset.mem_filter, Finset.mem_univ, true_and, Q, Finset.mem_product,
          Finset.mem_sdiff] at hq ⊢
        exact ⟨hq.2, hq.1.1, hq.1.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)

/-- On `Complex.RegularShiftLocus f n δ`, `ruijsenaarsCoeff` equals the difference-product ratio
$\Delta(x + \epsilon_I \kappa) / \Delta(x)$ (equation (2.3) in Section 2). -/
theorem ruijsenaarsCoeff_eq_diffProd_div {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) (I : Finset (Fin n)) (x : Complex.RegularShiftLocus f n δ) :
    ruijsenaarsCoeff f δ κ I x =
      diffProd f (fun i ↦ x.1 i + (indicatorVec I i : ℂ) * κ) / diffProd f x.1 := by
  rw [ruijsenaarsCoeff_apply]
  exact (diffProd_shift_indicatorVec_div hf.map_neg
    (fun i j hij ↦ by simpa using x.2 i j hij 0) I κ).symm

/-- The **Ruijsenaars difference operator** $D_r^x$ ($r \in \mathbb{N}$) in $n$ variables with
parameters $(\delta, \kappa)$ associated with $f : \mathbb{C} \to \mathbb{C}$ (equation (1.5)):
$$D_r^x = \sum_{|I| = r} \left(\prod_{i \in I, j \notin I}
  \frac{[x_i - x_j + \kappa]}{[x_i - x_j]}\right) T_x^{\epsilon_I \delta}.$$ -/
noncomputable def ruijsenaarsOp (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (r : ℕ) : DiffOp f n δ :=
  ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
    ShiftDiffOp.single (indicatorVec I) (ruijsenaarsCoeff f δ κ I)

/-- Definitional expansion of `ruijsenaarsOp`. -/
theorem ruijsenaarsOp_def (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (r : ℕ) :
    ruijsenaarsOp f n δ κ r =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        ShiftDiffOp.single (indicatorVec I) (ruijsenaarsCoeff f δ κ I) := by
  rfl

/-- Base convention $D_0 = 1$ (Section 1, line 132). -/
@[simp, grind =]
theorem ruijsenaarsOp_zero (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) :
    ruijsenaarsOp f n δ κ 0 = 1 := by
  rw [ruijsenaarsOp_def, Finset.powersetCard_zero, Finset.sum_singleton, indicatorVec_empty,
    ruijsenaarsCoeff_empty, ShiftDiffOp.single_zero_one]

/-- Vanishing convention $D_r = 0$ for $r > n$ (Section 1, line 132). -/
@[simp, grind =]
theorem ruijsenaarsOp_gt (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) {r : ℕ} (hr : n < r) :
    ruijsenaarsOp f n δ κ r = 0 := by
  rw [ruijsenaarsOp_def, Finset.powersetCard_eq_empty.mpr (by simpa using hr), Finset.sum_empty]

/-- Pointwise action of `ruijsenaarsOp f n δ κ r` on a function
`g : RegularShiftLocus f n δ → ℂ`. -/
theorem evalHom_ruijsenaarsOp_apply (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (r : ℕ)
    (g : Complex.RegularShiftLocus f n δ → ℂ) (x : Complex.RegularShiftLocus f n δ) :
    ShiftDiffOp.evalHom (ruijsenaarsOp f n δ κ r) g x =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        ruijsenaarsCoeff f δ κ I x * g (shiftPoint x (indicatorVec I)) := by
  rw [ruijsenaarsOp_def, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [ShiftDiffOp.evalHom_single, Pi.mul_apply, Complex.shiftAct_ofAdd_apply]
  rfl

/-- The $\mathbb{C}$-subalgebra $\mathcal{R} = \mathbb{C}[D_1, \ldots, D_n]$ generated by the
Ruijsenaars difference operators $D_1, \ldots, D_n$ inside `DiffOp f n δ` (Section 1, line 128). -/
noncomputable def ruijsenaarsSubalgebra (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) :
    Subalgebra ℂ (DiffOp f n δ) :=
  Algebra.adjoin ℂ (Set.range fun r : Fin n ↦ ruijsenaarsOp f n δ κ (r.1 + 1))

/-- Definitional expansion of `ruijsenaarsSubalgebra`. -/
theorem ruijsenaarsSubalgebra_def (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) :
    ruijsenaarsSubalgebra f n δ κ =
      Algebra.adjoin ℂ (Set.range fun r : Fin n ↦ ruijsenaarsOp f n δ κ (r.1 + 1)) := by
  rfl

/-- Every Ruijsenaars operator $D_r$ ($r \in \mathbb{N}$, including $r = 0$ and $r > n$) belongs to
$\mathcal{R} = \mathbb{C}[D_1, \ldots, D_n]$. -/
theorem ruijsenaarsOp_mem_ruijsenaarsSubalgebra (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (r : ℕ) :
    ruijsenaarsOp f n δ κ r ∈ ruijsenaarsSubalgebra f n δ κ := by
  rw [ruijsenaarsSubalgebra_def]
  rcases r with _ | m
  · rw [ruijsenaarsOp_zero]; exact Subalgebra.one_mem _
  · by_cases hmn : m < n
    · exact Algebra.subset_adjoin ⟨⟨m, hmn⟩, rfl⟩
    · rw [ruijsenaarsOp_gt f n δ κ (by omega)]; exact Subalgebra.zero_mem _

/-! ### 3. Higher-order difference operators $H_l^x$ -/

/-- The multi-index coefficient $H_\mu(x)$ of the higher-order difference operator $H_l^x$
(equation (1.10)):
$$H_\mu(x) = \frac{\Delta(x + \mu\delta)}{\Delta(x)}
  \prod_{i, j=1}^n \frac{[x_i - x_j + \kappa]_{\mu_i}}{[x_i - x_j + \delta]_{\mu_i}}.$$ -/
noncomputable def higherCoeff (f : ℂ → ℂ) {n : ℕ} (δ κ : ℂ) (μ : Fin n → ℕ)
    (x : Complex.RegularShiftLocus f n δ) : ℂ :=
  (diffProd f (fun i ↦ x.1 i + (μ i : ℂ) * δ) / diffProd f x.1) *
    ∏ i : Fin n, ∏ j : Fin n,
      thetaShiftFac f (x.1 i - x.1 j + κ) δ (μ i) /
        thetaShiftFac f (x.1 i - x.1 j + δ) δ (μ i)

/-- Unapplied definitional formula for `higherCoeff`. -/
theorem higherCoeff_def (f : ℂ → ℂ) {n : ℕ} (δ κ : ℂ) (μ : Fin n → ℕ) :
    higherCoeff f δ κ μ = fun x ↦
      (diffProd f (fun i ↦ x.1 i + (μ i : ℂ) * δ) / diffProd f x.1) *
        ∏ i : Fin n, ∏ j : Fin n,
          thetaShiftFac f (x.1 i - x.1 j + κ) δ (μ i) /
            thetaShiftFac f (x.1 i - x.1 j + δ) δ (μ i) := by
  rfl

@[simp, grind =]
theorem higherCoeff_apply (f : ℂ → ℂ) {n : ℕ} (δ κ : ℂ) (μ : Fin n → ℕ)
    (x : Complex.RegularShiftLocus f n δ) :
    higherCoeff f δ κ μ x =
      (diffProd f (fun i ↦ x.1 i + (μ i : ℂ) * δ) / diffProd f x.1) *
        ∏ i : Fin n, ∏ j : Fin n,
          thetaShiftFac f (x.1 i - x.1 j + κ) δ (μ i) /
            thetaShiftFac f (x.1 i - x.1 j + δ) δ (μ i) := by
  rfl

@[simp, grind =]
theorem higherCoeff_zero (f : ℂ → ℂ) {n : ℕ} (δ κ : ℂ) :
    higherCoeff f δ κ (0 : Fin n → ℕ) = 1 := by
  ext x
  have hdx_ne : diffProd f x.1 ≠ 0 := by
    rw [diffProd_def]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
      simpa using x.2 i j (ne_of_lt (Finset.mem_Ioi.mp hj)) 0
  simp [higherCoeff_apply, thetaShiftFac_zero, div_self hdx_ne]

/-- Equivalence with the reindexed product $\prod_{i, j} [x_j - x_i + \kappa]_{\mu_j} /
[x_j - x_i + \delta]_{\mu_j}$ used in Section 2, equation (2.4). -/
theorem higherCoeff_eq_swap (f : ℂ → ℂ) {n : ℕ} (δ κ : ℂ) (μ : Fin n → ℕ)
    (x : Complex.RegularShiftLocus f n δ) :
    higherCoeff f δ κ μ x =
      (diffProd f (fun i ↦ x.1 i + (μ i : ℂ) * δ) / diffProd f x.1) *
        ∏ i : Fin n, ∏ j : Fin n,
          thetaShiftFac f (x.1 j - x.1 i + κ) δ (μ j) /
            thetaShiftFac f (x.1 j - x.1 i + δ) δ (μ j) := by
  rw [higherCoeff_apply, Finset.prod_comm (s := (Finset.univ : Finset (Fin n)))]

/-- Expanded triple-product form of `higherCoeff` matching the defining equation (1.9). -/
theorem higherCoeff_eq_explicit (f : ℂ → ℂ) {n : ℕ} (δ κ : ℂ) (μ : Fin n → ℕ)
    (x : Complex.RegularShiftLocus f n δ) :
    higherCoeff f δ κ μ x =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        f (x.1 i - x.1 j + ((μ i : ℂ) - (μ j : ℂ)) * δ) / f (x.1 i - x.1 j)) *
      (∏ i : Fin n, ∏ j : Fin n, ∏ k ∈ Finset.range (μ i),
        f (x.1 i - x.1 j + κ + (k : ℂ) * δ) / f (x.1 i - x.1 j + δ + (k : ℂ) * δ)) := by
  rw [higherCoeff_apply]
  congr 1
  · rw [diffProd_def, diffProd_def, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 2; ring
  · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [thetaShiftFac_def, thetaShiftFac_def, Finset.prod_div_distrib]

/-- The **higher-order Noumi--Sano difference operator** $H_l^x$ ($l \in \mathbb{N}$) in $n$
variables with parameters $(\delta, \kappa)$ associated with $f : \mathbb{C} \to \mathbb{C}$
(equations (1.9) and (1.10)):
$$H_l^x = \sum_{\mu \in \mathbb{N}^n,\, |\mu| = l}
  \frac{\Delta(x + \mu\delta)}{\Delta(x)}
  \left(\prod_{i, j=1}^n \frac{[x_i - x_j + \kappa]_{\mu_i}}{[x_i - x_j + \delta]_{\mu_i}}\right)
  T_x^{\mu\delta}.$$ -/
noncomputable def higherRuijsenaarsOp (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (l : ℕ) : DiffOp f n δ :=
  ∑ μ ∈ (Finset.univ : Finset (Fin n)).piAntidiag l,
    ShiftDiffOp.single μ (higherCoeff f δ κ μ)

/-- Definitional expansion of `higherRuijsenaarsOp`. -/
theorem higherRuijsenaarsOp_def (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (l : ℕ) :
    higherRuijsenaarsOp f n δ κ l =
      ∑ μ ∈ (Finset.univ : Finset (Fin n)).piAntidiag l,
        ShiftDiffOp.single μ (higherCoeff f δ κ μ) := by
  rfl

/-- At order $l = 0$, $H_0^x = 1$. -/
@[simp, grind =]
theorem higherRuijsenaarsOp_zero (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) :
    higherRuijsenaarsOp f n δ κ 0 = 1 := by
  rw [higherRuijsenaarsOp_def, Finset.piAntidiag_zero, Finset.sum_singleton, higherCoeff_zero,
    ShiftDiffOp.single_zero_one]

/-- Equivalence of `higherRuijsenaarsOp` with the expanded triple-product formula (1.9). -/
theorem higherRuijsenaarsOp_eq_explicit (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (l : ℕ) :
    higherRuijsenaarsOp f n δ κ l =
      ∑ μ ∈ (Finset.univ : Finset (Fin n)).piAntidiag l,
        ShiftDiffOp.single μ (fun x ↦
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            f (x.1 i - x.1 j + ((μ i : ℂ) - (μ j : ℂ)) * δ) / f (x.1 i - x.1 j)) *
          (∏ i : Fin n, ∏ j : Fin n, ∏ k ∈ Finset.range (μ i),
            f (x.1 i - x.1 j + κ + (k : ℂ) * δ) / f (x.1 i - x.1 j + δ + (k : ℂ) * δ))) := by
  rw [higherRuijsenaarsOp_def]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  congr 1; ext x; exact higherCoeff_eq_explicit f δ κ μ x

/-- Pointwise action of `higherRuijsenaarsOp f n δ κ l` on a function
`g : RegularShiftLocus f n δ → ℂ`. -/
theorem evalHom_higherRuijsenaarsOp_apply (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (l : ℕ)
    (g : Complex.RegularShiftLocus f n δ → ℂ) (x : Complex.RegularShiftLocus f n δ) :
    ShiftDiffOp.evalHom (higherRuijsenaarsOp f n δ κ l) g x =
      ∑ μ ∈ (Finset.univ : Finset (Fin n)).piAntidiag l,
        higherCoeff f δ κ μ x * g (shiftPoint x μ) := by
  rw [higherRuijsenaarsOp_def, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [ShiftDiffOp.evalHom_single, Pi.mul_apply, Complex.shiftAct_ofAdd_apply]
  rfl

end Papers.arxiv_2012_03135
