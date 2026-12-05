module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola Ferrari, Isabella Furci, Stefano
   Serra-Capizzano, "Multilevel symmetrized Toeplitz structures and spectral distribution
   results for the related matrix-sequences", arXiv:2011.10835,
   https://arxiv.org/abs/2011.10835v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10835.Preliminaries

/-!
# Split Two-Orthant Domain and Multilevel Symmetrized Spectral Symbols

This module formalizes the two-orthant domain `symmSplitBox k`
(`[-2\pi, 0]^k ∪ [0, 2\pi]^k`), the multilevel signed spectral symbol `psiMultilevel`
(`ψ_g` in Definition 3.1 of `arXiv:2011.10835v1`) and `psiAbsSymbol` (`ψ_{|f|}`),
and the reflected multilevel symbol `phiMultilevel` (`φ_g` in Corollary 3.5) and
`phiAbsSymbol` (`φ_{|f|}`), together with their Lebesgue measure, integrability,
$L^1$ stability, and equidistribution properties.

## Main declarations

* **Multilevel domains (`Papers.arxiv_2011_10835`)**:
  - `symmSplitBox` (`_def`, `mem_symmSplitBox_iff`, `measurableSet_symmSplitBox`,
    `symmSplitBox_fin_one`, `volume_symmSplitBox`, `volume_real_symmSplitBox`,
    `symmSplitBox_pos_ne_top`).
  - `fullTwoPiBox` (`_def`, `mem_fullTwoPiBox_iff`, `measurableSet_fullTwoPiBox`,
    `volume_fullTwoPiBox`, `volume_real_fullTwoPiBox`) and `negTwoPiBox` (`_def`,
    `mem_negTwoPiBox_iff`, `measurableSet_negTwoPiBox`, `volume_negTwoPiBox`).
* **Multilevel signed symbols `ψ_g` and `ψ_{|f|}` (`Papers.arxiv_2011_10835`)**:
  - `psiMultilevel` (`_def`, `_apply`, `_of_mem_posPiBox`, `_of_notMem_posPiBox`,
    `_of_mem_neg_ne_zero`, `measurable_psiMultilevel`).
  - `psiAbsSymbol` (`_def`, `_apply`, `_im_eq_zero`, `_of_mem_posPiBox`,
    `_of_mem_neg_ne_zero`, `_eq_of_isPeriodPi2`, `integrableOn_psiAbsSymbol_symmSplitBox`,
    `integral_symmSplitBox_comp_psiAbsSymbol`, `symbolIntegralFunctional_symmSplitBox_psiAbsSymbol`,
    `integral_symmSplitBox_norm_psiAbsSymbol_sub_le`,
    `areEquidistributed_psiAbsSymbol_psiUnilevelSymbol`).
* **Reflected multilevel symbols `φ_g` and `φ_{|f|}` (`Papers.arxiv_2011_10835`)**:
  - `phiMultilevel` (`_def`, `_apply`, `_of_mem_posPiBox`, `_of_notMem_posPiBox`,
    `_of_mem_neg_ne_zero`, `measurable_phiMultilevel`), `phiAbsSymbol` (`_def`,
    `_apply`, `_im_eq_zero`, `_eq_of_isPeriodPi2`).
  - `areEquidistributed_psiMultilevel_phiMultilevel` and
    `areEquidistributed_psiAbsSymbol_phiAbsSymbol`.

## Source correspondence

Corresponds to Definition 3.1 (, Eq. 3.1, lines 272–284) and the symbol definition
and rearrangement identity of Corollary 3.5 (, lines 448–472) in
`multi_symm.tex` (`arXiv:2011.10835v1`).

## Formalization Notes

* In Corollary 3.5 (, lines 448–472), the stated domain `[-2\pi, 2\pi]^k` is
  refuted for `k ≥ 2` in `Papers/arxiv_2011_10835/Errata.lean`; the equidistribution
  `areEquidistributed_psiAbsSymbol_phiAbsSymbol` holds over
  `symmSplitBox k` (`[-2\pi, 0]^k ∪ [0, 2\pi]^k`) for every `k ≥ 1`, which agrees
  with `[-2\pi, 2\pi]^1` when `k = 1`.
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix MeasureTheory Set Topology
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2011_10835

section SymmSplitBox

private def negClosedTwoPiBox (k : ℕ) : Set (Fin k → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc (-2 * Real.pi) 0

private def negSplitTwoPiBox (k : ℕ) : Set (Fin k → ℝ) :=
  negClosedTwoPiBox k \ ({0} : Set (Fin k → ℝ))

private lemma measurableSet_negClosedTwoPiBox (k : ℕ) : MeasurableSet (negClosedTwoPiBox k) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma measurableSet_negSplitTwoPiBox (k : ℕ) : MeasurableSet (negSplitTwoPiBox k) :=
  (measurableSet_negClosedTwoPiBox k).diff (measurableSet_singleton 0)

private lemma volume_negClosedTwoPiBox (k : ℕ) :
    volume (negClosedTwoPiBox k) = ENNReal.ofReal ((2 * Real.pi) ^ k) := by
  rw [negClosedTwoPiBox, volume_pi_pi]
  have hlen : (0 : ℝ) - (-2 * Real.pi) = 2 * Real.pi := by ring
  simp only [Real.volume_Icc, hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow (by positivity) k).symm

private lemma negClosedTwoPiBox_inter_posPiBox (k : ℕ) :
    negClosedTwoPiBox k ∩ posPiBox k = ({0} : Set (Fin k → ℝ)) := by
  ext θ
  simp only [Set.mem_inter_iff, negClosedTwoPiBox, Set.mem_univ_pi, Set.mem_Icc,
    mem_posPiBox_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hneg, hpos⟩
    ext i
    exact le_antisymm (hneg i).2 (hpos i).1
  · rintro rfl
    exact ⟨fun _ ↦ ⟨by simp only [Pi.zero_apply]; linarith [Real.pi_pos], le_rfl⟩,
      fun _ ↦ ⟨le_rfl, by simp only [Pi.zero_apply]; positivity [Real.pi_pos]⟩⟩

private lemma volume_singleton_pi_zero {k : ℕ} (hk : 1 ≤ k) :
    volume ({0} : Set (Fin k → ℝ)) = 0 := by
  have hpi : ({0} : Set (Fin k → ℝ)) = Set.univ.pi fun _ : Fin k ↦ ({0} : Set ℝ) := by
    ext θ
    simp only [Set.mem_singleton_iff, Set.mem_univ_pi, funext_iff, Pi.zero_apply]
  rw [hpi, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) (by simp)

private lemma negSplitTwoPiBox_ae_eq {k : ℕ} (hk : 1 ≤ k) :
    (negSplitTwoPiBox k : Set (Fin k → ℝ)) =ᵐ[volume] negClosedTwoPiBox k := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun _ hx ↦ absurd hx.1.1 hx.2) (volume_singleton_pi_zero hk), ?_⟩
  refine measure_mono_null (fun θ hx ↦ ?_) (volume_singleton_pi_zero hk)
  by_contra hne
  exact hx.2 ⟨hx.1, hne⟩

private lemma disjoint_negSplitTwoPiBox_posPiBox (k : ℕ) :
    Disjoint (negSplitTwoPiBox k) (posPiBox k) := by
  rw [Set.disjoint_left]
  intro θ hneg hpos
  have hinter : θ ∈ negClosedTwoPiBox k ∩ posPiBox k := ⟨hneg.1, hpos⟩
  rw [negClosedTwoPiBox_inter_posPiBox] at hinter
  exact hneg.2 hinter

/-- The two-orthant union `[-2\pi, 0]^k ∪ [0, 2\pi]^k` in `Fin k → ℝ`. -/
def symmSplitBox (k : ℕ) : Set (Fin k → ℝ) :=
  (Set.univ.pi fun _ ↦ Set.Icc (-2 * Real.pi) 0) ∪ posPiBox k

/-- Definitional formula for `symmSplitBox`. -/
theorem symmSplitBox_def (k : ℕ) :
    symmSplitBox k = (Set.univ.pi fun _ ↦ Set.Icc (-2 * Real.pi) 0) ∪ posPiBox k := rfl

@[simp, grind =]
theorem mem_symmSplitBox_iff {k : ℕ} {θ : Fin k → ℝ} :
    θ ∈ symmSplitBox k ↔
      (∀ i : Fin k, -2 * Real.pi ≤ θ i ∧ θ i ≤ 0) ∨
        (∀ i : Fin k, 0 ≤ θ i ∧ θ i ≤ 2 * Real.pi) := by
  simp only [symmSplitBox_def, Set.mem_union, Set.mem_univ_pi, Set.mem_Icc, mem_posPiBox_iff]

/-- `symmSplitBox k` is measurable. -/
theorem measurableSet_symmSplitBox (k : ℕ) : MeasurableSet (symmSplitBox k) :=
  (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).union (measurableSet_posPiBox k)

private lemma symmSplitBox_eq_negSplit_union (k : ℕ) :
    symmSplitBox k = negSplitTwoPiBox k ∪ posPiBox k := by
  have h0 : (0 : Fin k → ℝ) ∈ posPiBox k :=
    mem_posPiBox_iff.mpr fun _ ↦ ⟨le_rfl, by positivity [Real.pi_pos]⟩
  ext θ
  simp only [symmSplitBox_def, Set.mem_union, negSplitTwoPiBox, Set.mem_sdiff,
    Set.mem_singleton_iff]
  change (θ ∈ negClosedTwoPiBox k ∨ θ ∈ posPiBox k) ↔
    ((θ ∈ negClosedTwoPiBox k ∧ θ ≠ 0) ∨ θ ∈ posPiBox k)
  constructor
  · rintro (h | h)
    · by_cases hθ0 : θ = 0
      · subst hθ0; exact Or.inr h0
      · exact Or.inl ⟨h, hθ0⟩
    · exact Or.inr h
  · rintro (⟨h, _⟩ | h)
    · exact Or.inl h
    · exact Or.inr h

/-- In dimension `1`, `symmSplitBox 1` coincides with `[-2\pi, 2\pi]^1`. -/
theorem symmSplitBox_fin_one :
    symmSplitBox 1 = Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (-2 * Real.pi) (2 * Real.pi) := by
  ext θ
  simp only [mem_symmSplitBox_iff, Set.mem_univ_pi, Set.mem_Icc, Fin.forall_fin_one]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith [Real.pi_pos]
  · rintro ⟨h1, h2⟩
    rcases le_total (θ 0) 0 with hle | hge
    · exact Or.inl ⟨h1, hle⟩
    · exact Or.inr ⟨hge, h2⟩

/-- For `k ≥ 1`, the Lebesgue measure of `symmSplitBox k` is `2 * (2\pi)^k`. -/
theorem volume_symmSplitBox {k : ℕ} (hk : 1 ≤ k) :
    volume (symmSplitBox k) = ENNReal.ofReal (2 * (2 * Real.pi) ^ k) := by
  rw [symmSplitBox_eq_negSplit_union,
    measure_union (disjoint_negSplitTwoPiBox_posPiBox k) (measurableSet_posPiBox k),
    measure_congr (negSplitTwoPiBox_ae_eq hk), volume_negClosedTwoPiBox, volume_posPiBox,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- For `k ≥ 1`, the real-valued Lebesgue measure of `symmSplitBox k` is
`2 * (2\pi)^k`. -/
theorem volume_real_symmSplitBox {k : ℕ} (hk : 1 ≤ k) :
    volume.real (symmSplitBox k) = 2 * (2 * Real.pi) ^ k := by
  rw [measureReal_def, volume_symmSplitBox hk, ENNReal.toReal_ofReal (by positivity)]

/-- For `k ≥ 1`, `symmSplitBox k` has strictly positive and finite Lebesgue
measure. -/
theorem symmSplitBox_pos_ne_top {k : ℕ} (hk : 1 ≤ k) :
    0 < volume (symmSplitBox k) ∧ volume (symmSplitBox k) ≠ ⊤ := by
  rw [volume_symmSplitBox hk]
  exact ⟨ENNReal.ofReal_pos.mpr (by positivity [Real.pi_pos]), ENNReal.ofReal_ne_top⟩

/-- The full symmetric `k`-dimensional cube `[-2\pi, 2\pi]^k` in `Fin k → ℝ`. -/
def fullTwoPiBox (k : ℕ) : Set (Fin k → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc (-2 * Real.pi) (2 * Real.pi)

/-- Definitional formula for `fullTwoPiBox`. -/
theorem fullTwoPiBox_def (k : ℕ) :
    fullTwoPiBox k = Set.univ.pi fun _ ↦ Set.Icc (-2 * Real.pi) (2 * Real.pi) := rfl

@[simp, grind =]
theorem mem_fullTwoPiBox_iff {k : ℕ} {θ : Fin k → ℝ} :
    θ ∈ fullTwoPiBox k ↔ ∀ i : Fin k, -2 * Real.pi ≤ θ i ∧ θ i ≤ 2 * Real.pi := by
  simp only [fullTwoPiBox_def, Set.mem_univ_pi, Set.mem_Icc]

/-- `fullTwoPiBox k` is measurable. -/
theorem measurableSet_fullTwoPiBox (k : ℕ) : MeasurableSet (fullTwoPiBox k) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- The Lebesgue measure of `fullTwoPiBox k` is `(4\pi)^k`. -/
theorem volume_fullTwoPiBox (k : ℕ) :
    volume (fullTwoPiBox k) = ENNReal.ofReal ((4 * Real.pi) ^ k) := by
  rw [fullTwoPiBox_def, volume_pi_pi]
  have hpi : 2 * Real.pi - (-2 * Real.pi) = 4 * Real.pi := by ring
  simp only [Real.volume_Icc, hpi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow (by positivity) k).symm

/-- The real-valued Lebesgue measure of `fullTwoPiBox k` is `(4\pi)^k`. -/
theorem volume_real_fullTwoPiBox (k : ℕ) :
    volume.real (fullTwoPiBox k) = (4 * Real.pi) ^ k := by
  rw [measureReal_def, volume_fullTwoPiBox k, ENNReal.toReal_ofReal (by positivity)]

/-- The negative half-open `k`-dimensional cube `[-2\pi, 0)^k` in `Fin k → ℝ`. -/
def negTwoPiBox (k : ℕ) : Set (Fin k → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ico (-2 * Real.pi) 0

/-- Definitional formula for `negTwoPiBox`. -/
theorem negTwoPiBox_def (k : ℕ) :
    negTwoPiBox k = Set.univ.pi fun _ ↦ Set.Ico (-2 * Real.pi) 0 := rfl

@[simp, grind =]
theorem mem_negTwoPiBox_iff {k : ℕ} {θ : Fin k → ℝ} :
    θ ∈ negTwoPiBox k ↔ ∀ i : Fin k, -2 * Real.pi ≤ θ i ∧ θ i < 0 := by
  simp only [negTwoPiBox_def, Set.mem_univ_pi, Set.mem_Ico]

/-- `negTwoPiBox k` is measurable. -/
theorem measurableSet_negTwoPiBox (k : ℕ) : MeasurableSet (negTwoPiBox k) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- The Lebesgue measure of `negTwoPiBox k` is `(2\pi)^k`. -/
theorem volume_negTwoPiBox (k : ℕ) :
    volume (negTwoPiBox k) = ENNReal.ofReal ((2 * Real.pi) ^ k) := by
  rw [negTwoPiBox_def, volume_pi_pi]
  have hpi : (0 : ℝ) - (-2 * Real.pi) = 2 * Real.pi := by ring
  simp only [Real.volume_Ico, hpi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow (by positivity) k).symm

end SymmSplitBox

section PsiAndPhiSymbols

/-- Multilevel signed even/odd extension `ψ_g` on `[-2\pi, 0]^k ∪ [0, 2\pi]^k`: equals `g θ` on
`[0, 2\pi]^k` and `-g (θ + 2\pi · 1)` elsewhere. -/
def psiMultilevel {k : ℕ} (g : (Fin k → ℝ) → ℝ) (θ : Fin k → ℝ) : ℝ :=
  @ite _ (θ ∈ posPiBox k) (Classical.propDecidable _) (g θ) (-g fun i ↦ θ i + 2 * Real.pi)

/-- Definitional formula for `psiMultilevel`. -/
theorem psiMultilevel_def {k : ℕ} (g : (Fin k → ℝ) → ℝ) :
    psiMultilevel g = fun θ ↦
      @ite _ (θ ∈ posPiBox k) (Classical.propDecidable _) (g θ)
        (-g fun i ↦ θ i + 2 * Real.pi) := rfl

@[simp, grind =]
theorem psiMultilevel_apply {k : ℕ} (g : (Fin k → ℝ) → ℝ) (θ : Fin k → ℝ) :
    psiMultilevel g θ =
      @ite _ (θ ∈ posPiBox k) (Classical.propDecidable _) (g θ)
        (-g fun i ↦ θ i + 2 * Real.pi) := rfl

/-- Evaluation of `psiMultilevel` on `MeasureTheory.posPiBox k`. -/
theorem psiMultilevel_of_mem_posPiBox {k : ℕ} (g : (Fin k → ℝ) → ℝ) {θ : Fin k → ℝ}
    (hθ : θ ∈ posPiBox k) : psiMultilevel g θ = g θ := by
  classical
  rw [psiMultilevel_apply]
  exact ite_eq_left_iff.mpr fun nh ↦ absurd hθ nh

/-- Evaluation of `psiMultilevel` outside `MeasureTheory.posPiBox k`. -/
theorem psiMultilevel_of_notMem_posPiBox {k : ℕ} (g : (Fin k → ℝ) → ℝ) {θ : Fin k → ℝ}
    (hθ : θ ∉ posPiBox k) : psiMultilevel g θ = -g fun i ↦ θ i + 2 * Real.pi := by
  classical
  rw [psiMultilevel_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hθ

/-- Evaluation of `psiMultilevel` on `[-2\pi, 0]^k \ {0}`. -/
theorem psiMultilevel_of_mem_neg_ne_zero {k : ℕ} (g : (Fin k → ℝ) → ℝ) {θ : Fin k → ℝ}
    (hneg : ∀ i : Fin k, -2 * Real.pi ≤ θ i ∧ θ i ≤ 0) (hne : θ ≠ 0) :
    psiMultilevel g θ = -g fun i ↦ θ i + 2 * Real.pi := by
  refine psiMultilevel_of_notMem_posPiBox g fun hpos ↦ hne ?_
  rw [mem_posPiBox_iff] at hpos
  ext i
  exact le_antisymm (hneg i).2 (hpos i).1

/-- `psiMultilevel` preserves measurability. -/
theorem measurable_psiMultilevel {k : ℕ} {g : (Fin k → ℝ) → ℝ} (hg : Measurable g) :
    Measurable (psiMultilevel g) := by
  classical
  rw [psiMultilevel_def]
  refine Measurable.ite (measurableSet_posPiBox k) hg ?_
  exact (hg.comp (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).add_const _)).neg

private lemma periodicExtendBox_eq_of_isPeriodPi2 {k : ℕ} {f : (Fin k → ℝ) → ℂ}
    (hf : IsPeriodPi2 f) : periodicExtendBox f = f := by
  ext x
  rw [periodicExtendBox_def]
  let m : Fin k → ℤ := fun i ↦ -toIocDiv Real.two_pi_pos (-Real.pi) (x i)
  have hmod : (fun i : Fin k ↦ toIocMod Real.two_pi_pos (-Real.pi) (x i)) =
      fun i ↦ x i + 2 * Real.pi * (m i : ℝ) := by
    ext i
    dsimp only [m]
    rw [← self_sub_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) (x i), zsmul_eq_mul]
    push_cast; ring
  rw [hmod]
  exact (isPeriodPi2_def f).mp hf x m

/-- Complex-valued multilevel symmetrized Toeplitz spectral symbol `ψ_{|f|}` built from the
`(2\pi)`-periodic extension `MeasureTheory.periodicExtendBox f`. -/
def psiAbsSymbol {k : ℕ} (f : (Fin k → ℝ) → ℂ) (θ : Fin k → ℝ) : ℂ :=
  (psiMultilevel (fun x ↦ ‖periodicExtendBox f x‖) θ : ℂ)

/-- Definitional formula for `psiAbsSymbol`. -/
theorem psiAbsSymbol_def {k : ℕ} (f : (Fin k → ℝ) → ℂ) :
    psiAbsSymbol f = fun θ ↦ (psiMultilevel (fun x ↦ ‖periodicExtendBox f x‖) θ : ℂ) := rfl

@[simp, grind =]
theorem psiAbsSymbol_apply {k : ℕ} (f : (Fin k → ℝ) → ℂ) (θ : Fin k → ℝ) :
    psiAbsSymbol f θ = (psiMultilevel (fun x ↦ ‖periodicExtendBox f x‖) θ : ℂ) := rfl

/-- `psiAbsSymbol f` is real-valued everywhere on `Fin k → ℝ`. -/
theorem psiAbsSymbol_im_eq_zero {k : ℕ} (f : (Fin k → ℝ) → ℂ) (θ : Fin k → ℝ) :
    (psiAbsSymbol f θ).im = 0 := by
  rw [psiAbsSymbol_apply, Complex.ofReal_im]

/-- Evaluation of `psiAbsSymbol` on `MeasureTheory.posPiBox k`. -/
theorem psiAbsSymbol_of_mem_posPiBox {k : ℕ} (f : (Fin k → ℝ) → ℂ) {θ : Fin k → ℝ}
    (hθ : θ ∈ posPiBox k) : psiAbsSymbol f θ = (‖periodicExtendBox f θ‖ : ℂ) := by
  rw [psiAbsSymbol_apply, psiMultilevel_of_mem_posPiBox _ hθ]

/-- Evaluation of `psiAbsSymbol` on `[-2\pi, 0]^k \ {0}`. -/
theorem psiAbsSymbol_of_mem_neg_ne_zero {k : ℕ} (f : (Fin k → ℝ) → ℂ) {θ : Fin k → ℝ}
    (hneg : ∀ i : Fin k, -2 * Real.pi ≤ θ i ∧ θ i ≤ 0) (hne : θ ≠ 0) :
    psiAbsSymbol f θ = (-‖periodicExtendBox f fun i ↦ θ i + 2 * Real.pi‖ : ℂ) := by
  rw [psiAbsSymbol_apply, psiMultilevel_of_mem_neg_ne_zero _ hneg hne, Complex.ofReal_neg]

/-- When `f` is already `(2\pi)`-periodic in each coordinate, `psiAbsSymbol f`
simplifies to `(psiMultilevel (fun x ↦ ‖f x‖) θ : ℂ)` without periodic extension. -/
theorem psiAbsSymbol_eq_of_isPeriodPi2 {k : ℕ} {f : (Fin k → ℝ) → ℂ} (hf : IsPeriodPi2 f)
    (θ : Fin k → ℝ) :
    psiAbsSymbol f θ = (psiMultilevel (fun x ↦ ‖f x‖) θ : ℂ) := by
  rw [psiAbsSymbol_apply, periodicExtendBox_eq_of_isPeriodPi2 hf]

private def shiftTwoPiEquiv (k : ℕ) : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) where
  toFun θ i := θ i + 2 * Real.pi
  invFun θ i := θ i - 2 * Real.pi
  left_inv θ := by ext i; ring
  right_inv θ := by ext i; ring
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).add_const _
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).sub_const _

private lemma measurePreserving_shiftTwoPiEquiv (k : ℕ) :
    MeasurePreserving (shiftTwoPiEquiv k) volume volume :=
  measurePreserving_add_right (volume : Measure (Fin k → ℝ)) fun _ ↦ 2 * Real.pi

private lemma preimage_shiftTwoPiEquiv_posPiBox (k : ℕ) :
    (shiftTwoPiEquiv k) ⁻¹' posPiBox k = negClosedTwoPiBox k := by
  ext θ
  simp only [Set.mem_preimage, mem_posPiBox_iff, negClosedTwoPiBox, Set.mem_univ_pi, Set.mem_Icc,
    shiftTwoPiEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private def negPiEquiv (k : ℕ) : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) :=
  MeasurableEquiv.neg (Fin k → ℝ)

private lemma measurePreserving_negPiEquiv (k : ℕ) :
    MeasurePreserving (negPiEquiv k) volume volume :=
  Measure.measurePreserving_neg (volume : Measure (Fin k → ℝ))

private lemma preimage_negPiEquiv_posPiBox (k : ℕ) :
    (negPiEquiv k) ⁻¹' posPiBox k = negClosedTwoPiBox k := by
  ext θ
  simp only [Set.mem_preimage, mem_posPiBox_iff, negClosedTwoPiBox, Set.mem_univ_pi, Set.mem_Icc,
    negPiEquiv, MeasurableEquiv.neg_apply, Pi.neg_apply]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma integrableOn_negSplit_equiv_iff {k : ℕ} (hk : 1 ≤ k) {E : Type*}
    [NormedAddCommGroup E] (e : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ))
    (hmp : MeasurePreserving e volume volume) (hpre : e ⁻¹' posPiBox k = negClosedTwoPiBox k)
    (K : (Fin k → ℝ) → E) (H : (Fin k → ℝ) → E)
    (heq : Set.EqOn H (fun θ ↦ K (e θ)) (negSplitTwoPiBox k)) :
    IntegrableOn H (negSplitTwoPiBox k) volume ↔ IntegrableOn K (posPiBox k) volume := by
  have h1 : IntegrableOn H (negSplitTwoPiBox k) volume ↔
      IntegrableOn (fun θ ↦ K (e θ)) (negSplitTwoPiBox k) volume :=
    integrableOn_congr_fun heq (measurableSet_negSplitTwoPiBox k)
  have h2 : IntegrableOn (fun θ ↦ K (e θ)) (negSplitTwoPiBox k) volume ↔
      IntegrableOn (fun θ ↦ K (e θ)) (negClosedTwoPiBox k) volume :=
    integrableOn_congr_set_ae (negSplitTwoPiBox_ae_eq hk)
  have h3 : IntegrableOn (fun θ ↦ K (e θ)) (negClosedTwoPiBox k) volume ↔
      IntegrableOn K (posPiBox k) volume := by
    rw [← hpre]
    exact hmp.integrableOn_comp_preimage e.measurableEmbedding
  exact h1.trans (h2.trans h3)

private lemma setIntegral_negSplit_equiv {k : ℕ} (hk : 1 ≤ k) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ))
    (hmp : MeasurePreserving e volume volume) (hpre : e ⁻¹' posPiBox k = negClosedTwoPiBox k)
    (K : (Fin k → ℝ) → E) (H : (Fin k → ℝ) → E)
    (heq : Set.EqOn H (fun θ ↦ K (e θ)) (negSplitTwoPiBox k)) :
    ∫ θ in negSplitTwoPiBox k, H θ = ∫ θ in posPiBox k, K θ := by
  rw [setIntegral_congr_fun (measurableSet_negSplitTwoPiBox k) heq,
    setIntegral_congr_set (negSplitTwoPiBox_ae_eq hk), ← hpre]
  exact hmp.setIntegral_preimage_emb e.measurableEmbedding K (posPiBox k)

private lemma integrableOn_periodicExtendBox_posPiBox {k : ℕ} {f : (Fin k → ℝ) → ℂ}
    (hf : IntegrableOn f (symmPiBox k) volume) :
    IntegrableOn (periodicExtendBox f) (posPiBox k) volume :=
  (integrableOn_posPiBox_iff_symmPiBox (isPeriodPi2_periodicExtendBox f)).mpr
    (hf.congr_fun_ae (periodicExtendBox_ae_eq_on_symmPiBox f).symm)

/-- Any `f ∈ L¹([-\pi, \pi]^k)` induces an integrable symmetrized symbol
`psiAbsSymbol f` on `symmSplitBox k`. -/
theorem integrableOn_psiAbsSymbol_symmSplitBox {k : ℕ} {f : (Fin k → ℝ) → ℂ}
    (hf : IntegrableOn f (symmPiBox k) volume) :
    IntegrableOn (psiAbsSymbol f) (symmSplitBox k) volume := by
  have hpos_norm : IntegrableOn (fun θ ↦ (‖periodicExtendBox f θ‖ : ℂ)) (posPiBox k) volume :=
    Complex.ofRealCLM.integrableOn_comp (integrableOn_periodicExtendBox_posPiBox hf).norm
  have hpos : IntegrableOn (psiAbsSymbol f) (posPiBox k) volume :=
    hpos_norm.congr_fun (fun _ hθ ↦ (psiAbsSymbol_of_mem_posPiBox f hθ).symm)
      (measurableSet_posPiBox k)
  rcases k with _ | k'
  · have heq : symmSplitBox 0 = posPiBox 0 := by
      ext θ; simp [symmSplitBox_def, posPiBox_def]
    rwa [heq]
  · have hneg_split : IntegrableOn (psiAbsSymbol f) (negSplitTwoPiBox (k' + 1)) volume := by
      refine (integrableOn_negSplit_equiv_iff (by omega) (shiftTwoPiEquiv (k' + 1))
        (measurePreserving_shiftTwoPiEquiv (k' + 1)) (preimage_shiftTwoPiEquiv_posPiBox (k' + 1))
        (fun θ ↦ (-‖periodicExtendBox f θ‖ : ℂ)) (psiAbsSymbol f) fun θ hθ ↦ ?_).mpr hpos_norm.neg
      exact psiAbsSymbol_of_mem_neg_ne_zero f
        (fun i ↦ by simpa [negClosedTwoPiBox] using hθ.1 i (Set.mem_univ i)) hθ.2
    rw [symmSplitBox_eq_negSplit_union]
    exact hneg_split.union hpos

private lemma integrableOn_comp_norm_of_integrableOn {k : ℕ} {f : (Fin k → ℝ) → ℂ}
    {D : Set (Fin k → ℝ)} (hD_top : volume D ≠ ⊤) (hf : IntegrableOn f D volume)
    {F : ℂ → ℂ} (hFc : Continuous F) (hFs : HasCompactSupport F) (s : ℝ) :
    IntegrableOn (fun θ ↦ F (s * ‖f θ‖ : ℂ)) D volume := by
  have : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hD_top.lt_top⟩
  obtain ⟨M, hM⟩ := hFs.exists_bound_of_continuous hFc
  have hcont : Continuous (fun z : ℂ ↦ F ((s : ℂ) * (‖z‖ : ℂ))) :=
    hFc.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_norm))
  have hae : AEStronglyMeasurable (fun θ ↦ F (s * ‖f θ‖ : ℂ)) (volume.restrict D) := by
    simpa [Function.comp_def] using hcont.comp_aestronglyMeasurable hf.aestronglyMeasurable
  exact Integrable.of_bound hae (max M 0) (Eventually.of_forall fun θ ↦
    (hM _).trans (le_max_left M 0))

/-- Integral split for `psiAbsSymbol f` over `symmSplitBox k`
(`k ≥ 1`). -/
theorem integral_symmSplitBox_comp_psiAbsSymbol {k : ℕ} (hk : 1 ≤ k) {f : (Fin k → ℝ) → ℂ}
    (hf : IntegrableOn f (symmPiBox k) volume) {F : ℂ → ℂ} (hFc : Continuous F)
    (hFs : HasCompactSupport F) :
    ∫ θ in symmSplitBox k, F (psiAbsSymbol f θ) =
        ∫ θ in posPiBox k,
          (F (‖periodicExtendBox f θ‖ : ℂ) + F (-(‖periodicExtendBox f θ‖ : ℂ))) ∧
      ∫ θ in posPiBox k,
          (F (‖periodicExtendBox f θ‖ : ℂ) + F (-(‖periodicExtendBox f θ‖ : ℂ))) =
        ∫ θ in symmPiBox k, (F (‖f θ‖ : ℂ) + F (-(‖f θ‖ : ℂ))) := by
  have hf_per_pos : IntegrableOn (periodicExtendBox f) (posPiBox k) volume :=
    integrableOn_periodicExtendBox_posPiBox hf
  have hpos_top : volume (posPiBox k) ≠ ⊤ := by
    rw [volume_posPiBox]; exact ENNReal.ofReal_ne_top
  have hF_pos : IntegrableOn (fun θ ↦ F (‖periodicExtendBox f θ‖ : ℂ)) (posPiBox k) volume := by
    simpa using integrableOn_comp_norm_of_integrableOn hpos_top hf_per_pos hFc hFs 1
  have hF_neg_pos :
      IntegrableOn (fun θ ↦ F (-(‖periodicExtendBox f θ‖ : ℂ))) (posPiBox k) volume := by
    simpa using integrableOn_comp_norm_of_integrableOn hpos_top hf_per_pos hFc hFs (-1)
  have heq_neg : Set.EqOn (fun θ ↦ F (psiAbsSymbol f θ))
      (fun θ ↦ F (-(‖periodicExtendBox f (shiftTwoPiEquiv k θ)‖ : ℂ)))
      (negSplitTwoPiBox k) := fun θ hθ ↦ by
    dsimp only
    rw [psiAbsSymbol_of_mem_neg_ne_zero f
      (fun i ↦ by simpa [negClosedTwoPiBox] using hθ.1 i (Set.mem_univ i)) hθ.2]
    rfl
  have hF_neg_box :
      IntegrableOn (fun θ ↦ F (psiAbsSymbol f θ)) (negSplitTwoPiBox k) volume :=
    (integrableOn_negSplit_equiv_iff hk (shiftTwoPiEquiv k) (measurePreserving_shiftTwoPiEquiv k)
      (preimage_shiftTwoPiEquiv_posPiBox k) (fun θ ↦ F (-(‖periodicExtendBox f θ‖ : ℂ)))
      (fun θ ↦ F (psiAbsSymbol f θ)) heq_neg).mpr hF_neg_pos
  have hF_pos_box : IntegrableOn (fun θ ↦ F (psiAbsSymbol f θ)) (posPiBox k) volume :=
    hF_pos.congr_fun (fun _ hθ ↦ by dsimp only; rw [psiAbsSymbol_of_mem_posPiBox f hθ])
      (measurableSet_posPiBox k)
  have hneg_int : ∫ θ in negSplitTwoPiBox k, F (psiAbsSymbol f θ) =
      ∫ θ in posPiBox k, F (-(‖periodicExtendBox f θ‖ : ℂ)) :=
    setIntegral_negSplit_equiv hk (shiftTwoPiEquiv k) (measurePreserving_shiftTwoPiEquiv k)
      (preimage_shiftTwoPiEquiv_posPiBox k) (fun θ ↦ F (-(‖periodicExtendBox f θ‖ : ℂ)))
      (fun θ ↦ F (psiAbsSymbol f θ)) heq_neg
  have hpos_int : ∫ θ in posPiBox k, F (psiAbsSymbol f θ) =
      ∫ θ in posPiBox k, F (‖periodicExtendBox f θ‖ : ℂ) :=
    setIntegral_congr_fun (measurableSet_posPiBox k) fun θ hθ ↦ by
      rw [psiAbsSymbol_of_mem_posPiBox f hθ]
  have hsplit : ∫ θ in symmSplitBox k, F (psiAbsSymbol f θ) =
      ∫ θ in posPiBox k,
        (F (‖periodicExtendBox f θ‖ : ℂ) + F (-(‖periodicExtendBox f θ‖ : ℂ))) := by
    rw [symmSplitBox_eq_negSplit_union,
      setIntegral_union (disjoint_negSplitTwoPiBox_posPiBox k) (measurableSet_posPiBox k)
        hF_neg_box hF_pos_box,
      hneg_int, hpos_int, add_comm, integral_add hF_pos hF_neg_pos]
  have hper : IsPeriodPi2 (fun θ ↦
      F (‖periodicExtendBox f θ‖ : ℂ) + F (-(‖periodicExtendBox f θ‖ : ℂ))) := fun x m ↦ by
    dsimp only
    rw [(isPeriodPi2_def (periodicExtendBox f)).mp (isPeriodPi2_periodicExtendBox f) x m]
  have hsymm : ∫ θ in posPiBox k,
        (F (‖periodicExtendBox f θ‖ : ℂ) + F (-(‖periodicExtendBox f θ‖ : ℂ))) =
      ∫ θ in symmPiBox k, (F (‖f θ‖ : ℂ) + F (-(‖f θ‖ : ℂ))) := by
    rw [integral_posPiBox_eq_symmPiBox hper]
    refine integral_congr_ae ((periodicExtendBox_ae_eq_on_symmPiBox f).mono fun θ hθ ↦ ?_)
    dsimp only; rw [hθ]
  exact ⟨hsplit, hsymm⟩

/-- Normalized symbol integral functional of `psiAbsSymbol f` over
`symmSplitBox k` (`k ≥ 1`). -/
theorem symbolIntegralFunctional_symmSplitBox_psiAbsSymbol {k : ℕ} (hk : 1 ≤ k)
    {f : (Fin k → ℝ) → ℂ} (hf : IntegrableOn f (symmPiBox k) volume) {F : ℂ → ℂ}
    (hFc : Continuous F) (hFs : HasCompactSupport F) :
    symbolIntegralFunctional (symmSplitBox k) (psiAbsSymbol f) F =
      (2 * (2 * Real.pi) ^ k : ℂ)⁻¹ *
        ∫ θ in symmPiBox k, (F (‖f θ‖ : ℂ) + F (-(‖f θ‖ : ℂ))) := by
  obtain ⟨h1, h2⟩ := integral_symmSplitBox_comp_psiAbsSymbol hk hf hFc hFs
  rw [symbolIntegralFunctional_apply, volume_real_symmSplitBox hk, h1, h2]
  push_cast; rfl

/-- $L^1$ Lipschitz bound for `psiAbsSymbol` on `symmSplitBox k`
(`1 ≤ k`): `∫_{symmSplitBox k} ‖ψ_{|f|} - ψ_{|g|}‖ ≤ 2 * ∫_{symmPiBox k} ‖f - g‖`. -/
theorem integral_symmSplitBox_norm_psiAbsSymbol_sub_le {k : ℕ} (hk : 1 ≤ k)
    {f g : (Fin k → ℝ) → ℂ} (hf : IntegrableOn f (symmPiBox k) volume)
    (hg : IntegrableOn g (symmPiBox k) volume) :
    ∫ θ in symmSplitBox k, ‖psiAbsSymbol f θ - psiAbsSymbol g θ‖ ≤
      2 * ∫ θ in symmPiBox k, ‖f θ - g θ‖ := by
  have hf_per := integrableOn_periodicExtendBox_posPiBox hf
  have hg_per := integrableOn_periodicExtendBox_posPiBox hg
  have hdiff_pos : IntegrableOn (fun θ ↦ |‖periodicExtendBox f θ‖ - ‖periodicExtendBox g θ‖|)
      (posPiBox k) volume := (hf_per.norm.sub hg_per.norm).abs
  have heq_pos : Set.EqOn (fun θ ↦ ‖psiAbsSymbol f θ - psiAbsSymbol g θ‖)
      (fun θ ↦ |‖periodicExtendBox f θ‖ - ‖periodicExtendBox g θ‖|) (posPiBox k) := fun θ hθ ↦ by
    dsimp only
    rw [psiAbsSymbol_of_mem_posPiBox f hθ, psiAbsSymbol_of_mem_posPiBox g hθ,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have heq_neg : Set.EqOn (fun θ ↦ ‖psiAbsSymbol f θ - psiAbsSymbol g θ‖)
      (fun θ ↦ |‖periodicExtendBox f (shiftTwoPiEquiv k θ)‖ -
        ‖periodicExtendBox g (shiftTwoPiEquiv k θ)‖|)
      (negSplitTwoPiBox k) := fun θ hθ ↦ by
    dsimp only
    have hmem : ∀ i : Fin k, -2 * Real.pi ≤ θ i ∧ θ i ≤ 0 :=
      fun i ↦ by simpa [negClosedTwoPiBox] using hθ.1 i (Set.mem_univ i)
    rw [psiAbsSymbol_of_mem_neg_ne_zero f hmem hθ.2, psiAbsSymbol_of_mem_neg_ne_zero g hmem hθ.2,
      ← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    simp only [shiftTwoPiEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, neg_sub_neg]
    rw [abs_sub_comm]
  have hpos_int : IntegrableOn (fun θ ↦ ‖psiAbsSymbol f θ - psiAbsSymbol g θ‖)
      (posPiBox k) volume := hdiff_pos.congr_fun heq_pos.symm (measurableSet_posPiBox k)
  have hneg_int : IntegrableOn (fun θ ↦ ‖psiAbsSymbol f θ - psiAbsSymbol g θ‖)
      (negSplitTwoPiBox k) volume :=
    (integrableOn_negSplit_equiv_iff hk (shiftTwoPiEquiv k) (measurePreserving_shiftTwoPiEquiv k)
      (preimage_shiftTwoPiEquiv_posPiBox k)
      (fun θ ↦ |‖periodicExtendBox f θ‖ - ‖periodicExtendBox g θ‖|)
      (fun θ ↦ ‖psiAbsSymbol f θ - psiAbsSymbol g θ‖) heq_neg).mpr hdiff_pos
  have hsplit_eq : ∫ θ in symmSplitBox k, ‖psiAbsSymbol f θ - psiAbsSymbol g θ‖ =
      2 * ∫ θ in posPiBox k, |‖periodicExtendBox f θ‖ - ‖periodicExtendBox g θ‖| := by
    rw [symmSplitBox_eq_negSplit_union,
      setIntegral_union (disjoint_negSplitTwoPiBox_posPiBox k) (measurableSet_posPiBox k)
        hneg_int hpos_int,
      setIntegral_negSplit_equiv hk (shiftTwoPiEquiv k) (measurePreserving_shiftTwoPiEquiv k)
        (preimage_shiftTwoPiEquiv_posPiBox k)
        (fun θ ↦ |‖periodicExtendBox f θ‖ - ‖periodicExtendBox g θ‖|) _ heq_neg,
      setIntegral_congr_fun (measurableSet_posPiBox k) heq_pos, two_mul]
  have hper_diff : IsPeriodPi2 (fun θ ↦
      ((|‖periodicExtendBox f θ‖ - ‖periodicExtendBox g θ‖| : ℝ) : ℂ)) := fun x m ↦ by
    dsimp only
    rw [(isPeriodPi2_def (periodicExtendBox f)).mp (isPeriodPi2_periodicExtendBox f) x m,
      (isPeriodPi2_def (periodicExtendBox g)).mp (isPeriodPi2_periodicExtendBox g) x m]
  have hsymm_eq : ∫ θ in posPiBox k, |‖periodicExtendBox f θ‖ - ‖periodicExtendBox g θ‖| =
      ∫ θ in symmPiBox k, |‖f θ‖ - ‖g θ‖| := by
    have hc := congrArg Complex.re (integral_posPiBox_eq_symmPiBox hper_diff)
    rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_re,
      Complex.ofReal_re] at hc
    rw [hc]
    refine integral_congr_ae ((periodicExtendBox_ae_eq_on_symmPiBox f).mp
      ((periodicExtendBox_ae_eq_on_symmPiBox g).mono fun θ hgθ hfθ ↦ ?_))
    dsimp only; rw [hfθ, hgθ]
  have hmono : ∫ θ in symmPiBox k, |‖f θ‖ - ‖g θ‖| ≤ ∫ θ in symmPiBox k, ‖f θ - g θ‖ := by
    refine setIntegral_mono_on (hf.norm.sub hg.norm).abs (hf.sub hg).norm
      (measurableSet_symmPiBox k) fun θ _ ↦ abs_norm_sub_norm_le (f θ) (g θ)
  rw [hsplit_eq, hsymm_eq]
  linarith

/-- Reflected multilevel signed extension `φ_g` matching `g θ` on `[0, 2\pi]^k` and `-g (-θ)`
elsewhere. -/
def phiMultilevel {k : ℕ} (g : (Fin k → ℝ) → ℝ) (θ : Fin k → ℝ) : ℝ :=
  @ite _ (θ ∈ posPiBox k) (Classical.propDecidable _) (g θ) (-g (-θ))

/-- Definitional formula for `phiMultilevel`. -/
theorem phiMultilevel_def {k : ℕ} (g : (Fin k → ℝ) → ℝ) :
    phiMultilevel g = fun θ ↦
      @ite _ (θ ∈ posPiBox k) (Classical.propDecidable _) (g θ) (-g (-θ)) := rfl

@[simp, grind =]
theorem phiMultilevel_apply {k : ℕ} (g : (Fin k → ℝ) → ℝ) (θ : Fin k → ℝ) :
    phiMultilevel g θ =
      @ite _ (θ ∈ posPiBox k) (Classical.propDecidable _) (g θ) (-g (-θ)) := rfl

/-- Evaluation of `phiMultilevel` on `MeasureTheory.posPiBox k`. -/
theorem phiMultilevel_of_mem_posPiBox {k : ℕ} (g : (Fin k → ℝ) → ℝ) {θ : Fin k → ℝ}
    (hθ : θ ∈ posPiBox k) : phiMultilevel g θ = g θ := by
  classical
  rw [phiMultilevel_apply]
  exact ite_eq_left_iff.mpr fun nh ↦ absurd hθ nh

/-- Evaluation of `phiMultilevel` outside `MeasureTheory.posPiBox k`. -/
theorem phiMultilevel_of_notMem_posPiBox {k : ℕ} (g : (Fin k → ℝ) → ℝ) {θ : Fin k → ℝ}
    (hθ : θ ∉ posPiBox k) : phiMultilevel g θ = -g (-θ) := by
  classical
  rw [phiMultilevel_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hθ

/-- Evaluation of `phiMultilevel` on `[-2\pi, 0]^k \ {0}`. -/
theorem phiMultilevel_of_mem_neg_ne_zero {k : ℕ} (g : (Fin k → ℝ) → ℝ) {θ : Fin k → ℝ}
    (hneg : ∀ i : Fin k, -2 * Real.pi ≤ θ i ∧ θ i ≤ 0) (hne : θ ≠ 0) :
    phiMultilevel g θ = -g (-θ) := by
  refine phiMultilevel_of_notMem_posPiBox g fun hpos ↦ hne ?_
  rw [mem_posPiBox_iff] at hpos
  ext i
  exact le_antisymm (hneg i).2 (hpos i).1

/-- `phiMultilevel` preserves measurability. -/
theorem measurable_phiMultilevel {k : ℕ} {g : (Fin k → ℝ) → ℝ} (hg : Measurable g) :
    Measurable (phiMultilevel g) := by
  classical
  rw [phiMultilevel_def]
  exact Measurable.ite (measurableSet_posPiBox k) hg (hg.comp measurable_neg).neg

/-- Complex-valued reflected multilevel symmetrized Toeplitz spectral symbol `φ_{|f|}` built
from `MeasureTheory.periodicExtendBox f`. -/
def phiAbsSymbol {k : ℕ} (f : (Fin k → ℝ) → ℂ) (θ : Fin k → ℝ) : ℂ :=
  (phiMultilevel (fun x ↦ ‖periodicExtendBox f x‖) θ : ℂ)

/-- Definitional formula for `phiAbsSymbol`. -/
theorem phiAbsSymbol_def {k : ℕ} (f : (Fin k → ℝ) → ℂ) :
    phiAbsSymbol f = fun θ ↦ (phiMultilevel (fun x ↦ ‖periodicExtendBox f x‖) θ : ℂ) := rfl

@[simp, grind =]
theorem phiAbsSymbol_apply {k : ℕ} (f : (Fin k → ℝ) → ℂ) (θ : Fin k → ℝ) :
    phiAbsSymbol f θ = (phiMultilevel (fun x ↦ ‖periodicExtendBox f x‖) θ : ℂ) := rfl

/-- `phiAbsSymbol f` is real-valued everywhere on `Fin k → ℝ`. -/
theorem phiAbsSymbol_im_eq_zero {k : ℕ} (f : (Fin k → ℝ) → ℂ) (θ : Fin k → ℝ) :
    (phiAbsSymbol f θ).im = 0 := by
  rw [phiAbsSymbol_apply, Complex.ofReal_im]

/-- When `f` is already `(2\pi)`-periodic in each coordinate, `phiAbsSymbol f`
simplifies to `(phiMultilevel (fun x ↦ ‖f x‖) θ : ℂ)` without periodic extension. -/
theorem phiAbsSymbol_eq_of_isPeriodPi2 {k : ℕ} {f : (Fin k → ℝ) → ℂ} (hf : IsPeriodPi2 f)
    (θ : Fin k → ℝ) :
    phiAbsSymbol f θ = (phiMultilevel (fun x ↦ ‖f x‖) θ : ℂ) := by
  rw [phiAbsSymbol_apply, periodicExtendBox_eq_of_isPeriodPi2 hf]

/-- For `k ≥ 1`, `psiMultilevel g` and `phiMultilevel g` are
equidistributed on `symmSplitBox k` for every `g : (Fin k → ℝ) → ℝ`. -/
theorem areEquidistributed_psiMultilevel_phiMultilevel {k : ℕ} (hk : 1 ≤ k)
    (g : (Fin k → ℝ) → ℝ) :
    AreEquidistributed (symmSplitBox k) (fun θ ↦ (psiMultilevel g θ : ℂ))
      (symmSplitBox k) (fun θ ↦ (phiMultilevel g θ : ℂ)) := by
  intro F _ _
  let Hψ : (Fin k → ℝ) → ℂ := fun θ ↦ F (psiMultilevel g θ : ℂ)
  let Hφ : (Fin k → ℝ) → ℂ := fun θ ↦ F (phiMultilevel g θ : ℂ)
  let Kp : (Fin k → ℝ) → ℂ := fun θ ↦ F (g θ : ℂ)
  let Km : (Fin k → ℝ) → ℂ := fun θ ↦ F (-g θ : ℂ)
  have hpos_ψ : Set.EqOn Hψ Kp (posPiBox k) := fun θ hθ ↦ by
    dsimp only [Hψ, Kp]; rw [psiMultilevel_of_mem_posPiBox g hθ]
  have hpos_φ : Set.EqOn Hφ Kp (posPiBox k) := fun θ hθ ↦ by
    dsimp only [Hφ, Kp]; rw [phiMultilevel_of_mem_posPiBox g hθ]
  have hneg_ψ : Set.EqOn Hψ (fun θ ↦ Km (shiftTwoPiEquiv k θ)) (negSplitTwoPiBox k) :=
    fun θ hθ ↦ by
      dsimp only [Hψ, Km, shiftTwoPiEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [psiMultilevel_of_mem_neg_ne_zero g
        (fun i ↦ by simpa [negClosedTwoPiBox] using hθ.1 i (Set.mem_univ i)) hθ.2]
      push_cast; rfl
  have hneg_φ : Set.EqOn Hφ (fun θ ↦ Km (negPiEquiv k θ)) (negSplitTwoPiBox k) :=
    fun θ hθ ↦ by
      dsimp only [Hφ, Km, negPiEquiv, MeasurableEquiv.neg_apply]
      rw [phiMultilevel_of_mem_neg_ne_zero g
        (fun i ↦ by simpa [negClosedTwoPiBox] using hθ.1 i (Set.mem_univ i)) hθ.2]
      push_cast; rfl
  have hint_pos_iff :
      IntegrableOn Hψ (posPiBox k) volume ↔ IntegrableOn Kp (posPiBox k) volume :=
    integrableOn_congr_fun hpos_ψ (measurableSet_posPiBox k)
  have hint_pos_φ_iff :
      IntegrableOn Hφ (posPiBox k) volume ↔ IntegrableOn Kp (posPiBox k) volume :=
    integrableOn_congr_fun hpos_φ (measurableSet_posPiBox k)
  have hint_neg_ψ_iff :
      IntegrableOn Hψ (negSplitTwoPiBox k) volume ↔ IntegrableOn Km (posPiBox k) volume :=
    integrableOn_negSplit_equiv_iff hk (shiftTwoPiEquiv k)
      (measurePreserving_shiftTwoPiEquiv k) (preimage_shiftTwoPiEquiv_posPiBox k) Km Hψ hneg_ψ
  have hint_neg_φ_iff :
      IntegrableOn Hφ (negSplitTwoPiBox k) volume ↔ IntegrableOn Km (posPiBox k) volume :=
    integrableOn_negSplit_equiv_iff hk (negPiEquiv k)
      (measurePreserving_negPiEquiv k) (preimage_negPiEquiv_posPiBox k) Km Hφ hneg_φ
  rw [symbolIntegralFunctional_apply, symbolIntegralFunctional_apply]
  congr 1
  by_cases hKp : IntegrableOn Kp (posPiBox k) volume
  · by_cases hKm : IntegrableOn Km (posPiBox k) volume
    · have hψ_n := hint_neg_ψ_iff.mpr hKm
      have hψ_p := hint_pos_iff.mpr hKp
      have hφ_n := hint_neg_φ_iff.mpr hKm
      have hφ_p := hint_pos_φ_iff.mpr hKp
      rw [symmSplitBox_eq_negSplit_union,
        setIntegral_union (disjoint_negSplitTwoPiBox_posPiBox k) (measurableSet_posPiBox k)
          hψ_n hψ_p,
        setIntegral_union (disjoint_negSplitTwoPiBox_posPiBox k) (measurableSet_posPiBox k)
          hφ_n hφ_p,
        setIntegral_negSplit_equiv hk (shiftTwoPiEquiv k) (measurePreserving_shiftTwoPiEquiv k)
          (preimage_shiftTwoPiEquiv_posPiBox k) Km Hψ hneg_ψ,
        setIntegral_negSplit_equiv hk (negPiEquiv k) (measurePreserving_negPiEquiv k)
          (preimage_negPiEquiv_posPiBox k) Km Hφ hneg_φ,
        setIntegral_congr_fun (measurableSet_posPiBox k) hpos_ψ,
        setIntegral_congr_fun (measurableSet_posPiBox k) hpos_φ]
    · have hnot_ψ : ¬ IntegrableOn Hψ (symmSplitBox k) volume := fun h ↦ by
        rw [symmSplitBox_eq_negSplit_union, integrableOn_union] at h
        exact hKm (hint_neg_ψ_iff.mp h.1)
      have hnot_φ : ¬ IntegrableOn Hφ (symmSplitBox k) volume := fun h ↦ by
        rw [symmSplitBox_eq_negSplit_union, integrableOn_union] at h
        exact hKm (hint_neg_φ_iff.mp h.1)
      rw [integral_undef hnot_ψ, integral_undef hnot_φ]
  · have hnot_ψ : ¬ IntegrableOn Hψ (symmSplitBox k) volume := fun h ↦ by
      rw [symmSplitBox_eq_negSplit_union, integrableOn_union] at h
      exact hKp (hint_pos_iff.mp h.2)
    have hnot_φ : ¬ IntegrableOn Hφ (symmSplitBox k) volume := fun h ↦ by
      rw [symmSplitBox_eq_negSplit_union, integrableOn_union] at h
      exact hKp (hint_pos_φ_iff.mp h.2)
    rw [integral_undef hnot_ψ, integral_undef hnot_φ]

/-- For `k ≥ 1`, `psiAbsSymbol f` and `phiAbsSymbol f` are
equidistributed on `symmSplitBox k` for every `f : (Fin k → ℝ) → ℂ`. -/
theorem areEquidistributed_psiAbsSymbol_phiAbsSymbol {k : ℕ} (hk : 1 ≤ k)
    (f : (Fin k → ℝ) → ℂ) :
    AreEquidistributed (symmSplitBox k) (psiAbsSymbol f)
      (symmSplitBox k) (phiAbsSymbol f) :=
  areEquidistributed_psiMultilevel_phiMultilevel hk (fun x ↦ ‖periodicExtendBox f x‖)

/-- In dimension `1`, `psiAbsSymbol` on `symmSplitBox 1` is equidistributed with
`psiUnilevelSymbol` on `[-2\pi, 2\pi]^1`. -/
theorem areEquidistributed_psiAbsSymbol_psiUnilevelSymbol (f : ℝ → ℂ) :
    AreEquidistributed (symmSplitBox 1) (psiAbsSymbol fun x : Fin 1 → ℝ ↦ f (x 0))
      (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (-2 * Real.pi) (2 * Real.pi))
      (fun θ : Fin 1 → ℝ ↦ psiUnilevelSymbol f (θ 0)) := by
  intro F _ _
  rw [symmSplitBox_fin_one, symbolIntegralFunctional_apply, symbolIntegralFunctional_apply]
  congr 1
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun θ hθ ↦ ?_
  simp only [Set.mem_univ_pi, Set.mem_Icc] at hθ
  have hθ0 := hθ 0
  congr 1
  by_cases hnonneg : 0 ≤ θ 0
  · have hmem : θ ∈ posPiBox 1 :=
      mem_posPiBox_iff.mpr (Fin.forall_fin_one.mpr ⟨hnonneg, hθ0.2⟩)
    rw [psiAbsSymbol_of_mem_posPiBox _ hmem, periodicExtendBox_fin_one,
      psiUnilevelSymbol_apply, psiUnilevel_of_nonneg _ hnonneg]
  · have hlt : θ 0 < 0 := lt_of_not_ge hnonneg
    have hnot : θ ∉ posPiBox 1 := fun hmem ↦ hnonneg (mem_posPiBox_iff.mp hmem 0).1
    rw [psiAbsSymbol_apply, psiMultilevel_of_notMem_posPiBox _ hnot,
      periodicExtendBox_fin_one, psiUnilevelSymbol_apply, psiUnilevel_of_neg _ hlt]

end PsiAndPhiSymbols

end Papers.arxiv_2011_10835
