/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Nikolaou, Henry Reeve, Gavin
   Brown, "Margin Maximization as Lossless Maximal Compression", arXiv:2001.10318 (v1),
   https://arxiv.org/abs/2001.10318v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_10318.Definitions
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

import Mathlib.Analysis.Real.Cardinality

/-!
# Noiseless Characterization: Risk Minimization, LMC, and Margin Maximization

Formalizes the main theorems of Sections 3.1, 3.2, and Appendix A of Nikolaou, Reeve, and Brown,
*Margin Maximization as Lossless Maximal Compression* (`arXiv:2001.10318v1`):
- `entropyPhi` (`entropyPhiPropertiesLemma`),
- `isNoiseless_iff_risk_eq_zero` / `isNoiseless_empiricalDist_iff_risk_eq_zero`
  (`noiselessIFFZeroRiskLemma`, `noiselessIFFZeroRiskLemmaP`),
- `isLossless_iff_exists_bijective_risk_eq` / empirical specialization
  (`losslessIFFARiskMinimiserUpToInvertibleTransformationLemma`,
   `losslessIFFARiskMinimiserUpToInvertibleTransformationLemmaP`),
- `isLMC_iff_mutualInfo_eq` / empirical specialization (`thm:lmc`, `thm:lmcP`),
- `isMarginMaximizer_iff_pointwise`, `isLMC_iff_exists_bijective_isMarginMaximizer`, and
  empirical specialization (`thm:margin_max_lmc`, `thm:margin_max_lmcP`).

## Main declarations

- `Papers.arxiv_2001_10318.entropyPhi`: nonnegative entropy density $\phi(z) = -z \log z$.
- `Papers.arxiv_2001_10318.isNoiseless_iff_risk_eq_zero`: $P$ is noiseless iff
  `risk P (bayesRiskMinimizer P) = 0`.
- `Papers.arxiv_2001_10318.isLossless_iff_exists_bijective_risk_eq`: on noiseless `P`, a model
  `f` is lossless iff `∃ g : Set.Icc (-1 : ℝ) 1 → ℝ, Function.Bijective g ∧ ...`.
- `Papers.arxiv_2001_10318.isLMC_iff_mutualInfo_eq`: LMC chain-equality characterization.
- `Papers.arxiv_2001_10318.isMarginMaximizer_iff_pointwise`: pointwise `±1` characterization
  of margin maximizers on finitely supported distributions.
- `Papers.arxiv_2001_10318.isLMC_iff_exists_bijective_isMarginMaximizer`: equivalence between
  LMC and margin maximization up to an invertible transformation $g : [-1, 1] \to \mathbb{R}$.

## Source correspondence

- Appendix A (`entropyPhiPropertiesLemma`, `L681–682`): `entropyPhi`, `entropyPhi_nonneg`,
  `entropyPhi_eq_zero_iff`.
- Section 3.1 (`noiselessIFFZeroRiskLemma`, `L254–256`) & Appendix A (`noiselessIFFZeroRiskLemmaP`,
  `L686–688`): `isNoiseless_iff_risk_eq_zero`, `isNoiseless_empiricalDist_iff_risk_eq_zero`.
- Section 3.1 (`losslessIFFARiskMinimiserUpToInvertibleTransformationLemma`, `L274–276`) &
  Appendix A (`losslessIFFARiskMinimiserUpToInvertibleTransformationLemmaP`, `L711–713`):
  `isLossless_iff_exists_bijective_risk_eq`,
  `isLossless_empiricalDist_iff_exists_bijective_risk_eq`.
- Section 3.1 (`thm:lmc`, `L317–323`) & Appendix A (`thm:lmcP`, `L747–753`):
  `isLMC_iff_mutualInfo_eq`, `isLMC_empiricalDist_iff_mutualInfo_eq`.
- Section 3.2 (`thm:margin_max_lmc`, `L403–405`) & Appendix A (`thm:margin_max_lmcP`, `L759–761`):
  `isMarginMaximizer_iff_pointwise`, `isLMC_iff_exists_bijective_isMarginMaximizer`,
  `isLMC_empiricalDist_iff_exists_bijective_isMarginMaximizer`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2001_10318

section EntropyPhiAndBijectionExtension

/-- Entropy contribution functional $\phi(z) = -z \log z$ (`Real.negMulLog z`), satisfying
$\phi(0) = 0$ and $\phi(z) = z \log(1/z)$ on $(0, 1]$. -/
@[expose] noncomputable def entropyPhi (z : ℝ) : ℝ :=
  Real.negMulLog z

/-- Definitional unfolding of `entropyPhi`. -/
lemma entropyPhi_def (z : ℝ) : entropyPhi z = Real.negMulLog z :=
  rfl

/-- Evaluation of `entropyPhi` at `0`. -/
@[simp]
lemma entropyPhi_zero : entropyPhi 0 = 0 := by
  rw [entropyPhi_def, Real.negMulLog_zero]

/-- Evaluation of `entropyPhi` at `1`. -/
@[simp]
lemma entropyPhi_one : entropyPhi 1 = 0 := by
  rw [entropyPhi_def, Real.negMulLog_one]

/-- Formula $\phi(z) = z \log(1/z)$ on `z ∈ ℝ`. -/
theorem entropyPhi_eq_mul_log_inv (z : ℝ) : entropyPhi z = z * Real.log (1 / z) := by
  rw [entropyPhi_def, Real.negMulLog_def, one_div, Real.log_inv]
  ring

/-- Nonnegativity of $\phi(z)$ on `[0, 1]`. -/
theorem entropyPhi_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : 0 ≤ entropyPhi z := by
  rw [entropyPhi_def]
  exact Real.negMulLog_nonneg hz0 hz1

/-- Strict positivity of $\phi(z)$ on `(0, 1)`. -/
theorem entropyPhi_pos {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : 0 < entropyPhi z := by
  rw [entropyPhi_def, Real.negMulLog_eq_neg, Left.neg_pos_iff]
  exact Real.mul_log_neg hz0 hz1

/-- Vanishing criterion for $\phi(z)$ on `[0, 1]`: $\phi(z) = 0$ iff $z = 0 \lor z = 1$. -/
theorem entropyPhi_eq_zero_iff {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    entropyPhi z = 0 ↔ z = 0 ∨ z = 1 := by
  constructor
  · intro hz
    by_contra hne
    push Not at hne
    have hlt0 : 0 < z := lt_of_le_of_ne hz0 (Ne.symm hne.1)
    have hlt1 : z < 1 := lt_of_le_of_ne hz1 hne.2
    exact (entropyPhi_pos hlt0 hlt1).ne' hz
  · rintro (rfl | rfl)
    · exact entropyPhi_zero
    · exact entropyPhi_one

private lemma exists_bij_Icc_real : Nonempty (Set.Icc (-1 : ℝ) 1 ≃ ℝ) := by
  refine Cardinal.eq.mp ?_
  rw [Cardinal.mk_Icc_real (by norm_num : (-1 : ℝ) < 1), Cardinal.mk_real]

private lemma exists_perm_prescribed_list :
    ∀ (l : List (ℝ × ℝ)), (l.map Prod.fst).Nodup → (l.map Prod.snd).Nodup →
      ∃ σ : Equiv.Perm ℝ, ∀ p ∈ l, σ p.1 = p.2 := by
  classical
  intro l hfst hsnd
  induction l with
  | nil =>
    exact ⟨Equiv.refl ℝ, fun _ hp ↦ False.elim (List.not_mem_nil hp)⟩
  | @cons q rest ih =>
    rcases q with ⟨a, b⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, not_exists, not_and]
      at hfst hsnd
    obtain ⟨σ, hσ⟩ := ih hfst.2 hsnd.2
    let τ : Equiv.Perm ℝ := Equiv.swap (σ a) b
    refine ⟨σ.trans τ, fun p hp ↦ ?_⟩
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp [τ]
    · have hpa : p.1 ≠ a := fun h ↦ hfst.1 p.1 p.2 hp h
      have hpb : p.2 ≠ b := fun h ↦ hsnd.1 p.1 p.2 hp h
      have hσp : σ p.1 = p.2 := hσ p hp
      have hσa : σ p.1 ≠ σ a := fun heq ↦ hpa (σ.injective heq)
      have hne_b : σ p.1 ≠ b := hσp ▸ hpb
      have hτ : τ (σ p.1) = σ p.1 := Equiv.swap_apply_of_ne_of_ne hσa hne_b
      simpa [Equiv.trans_apply, τ] using hτ.trans hσp

/-- Any injection defined on a finite subset `S ⊆ Set.Icc (-1 : ℝ) 1` into `ℝ` extends to a
bijection `g : Set.Icc (-1 : ℝ) 1 → ℝ`. -/
private lemma exists_bijective_extension_of_injOn {S : Finset (Set.Icc (-1 : ℝ) 1)}
    (v : Set.Icc (-1 : ℝ) 1 → ℝ) (hv : ∀ x ∈ S, ∀ y ∈ S, v x = v y → x = y) :
    ∃ g : Set.Icc (-1 : ℝ) 1 → ℝ, Function.Bijective g ∧ ∀ x ∈ S, g x = v x := by
  classical
  obtain ⟨e⟩ := exists_bij_Icc_real
  let l : List (ℝ × ℝ) := S.toList.map fun s ↦ (e s, v s)
  have hl_fst : (l.map Prod.fst).Nodup := by
    rw [List.map_map]
    exact S.nodup_toList.map e.injective
  have hl_snd : (l.map Prod.snd).Nodup := by
    rw [List.map_map]
    refine S.nodup_toList.map_on fun s₁ hs₁ s₂ hs₂ h ↦ ?_
    exact hv s₁ (Finset.mem_toList.mp hs₁) s₂ (Finset.mem_toList.mp hs₂) h
  obtain ⟨σ, hσ⟩ := exists_perm_prescribed_list l hl_fst hl_snd
  refine ⟨fun s ↦ σ (e s), σ.bijective.comp e.bijective, fun s hs ↦ ?_⟩
  refine hσ (e s, v s) ?_
  simp only [l, List.mem_map]
  exact ⟨s, Finset.mem_toList.mpr hs, rfl⟩

end EntropyPhiAndBijectionExtension

section NoiselessAndLossless

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

private lemma aemeasurable_fst (P : Measure (X × Bool)) (hP : IsFinitelySupported P) :
    AEMeasurable (Prod.fst : X × Bool → X) P :=
  hP.aemeasurable Prod.fst

private lemma aemeasurable_snd (P : Measure (X × Bool)) (hP : IsFinitelySupported P) :
    AEMeasurable (Prod.snd : X × Bool → Bool) P :=
  hP.aemeasurable Prod.snd

private lemma aemeasurable_model (P : Measure (X × Bool)) (hP : IsFinitelySupported P)
    {β : Type*} [MeasurableSpace β] (f : X → β) :
    AEMeasurable (fun p : X × Bool ↦ f p.1) P :=
  hP.aemeasurable (fun p ↦ f p.1)

private lemma isFinitelySupported_pair_snd_fst (P : Measure (X × Bool))
    (hP : IsFinitelySupported P) :
    IsFinitelySupported (P.map fun p : X × Bool ↦ (p.2, p.1)) :=
  hP.map Prod.swap

omit [MeasurableSingletonClass X] in
private lemma isFinitelySupported_pair_fst_snd (P : Measure (X × Bool))
    (hP : IsFinitelySupported P) :
    IsFinitelySupported (P.map fun p : X × Bool ↦ (p.1, p.2)) := by
  simpa using hP

private lemma isFinitelySupported_pair_model_snd {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] (P : Measure (X × Bool)) (hP : IsFinitelySupported P)
    (f : X → β) :
    IsFinitelySupported (P.map fun p : X × Bool ↦ (f p.1, p.2)) :=
  hP.map (fun p : X × Bool ↦ (f p.1, p.2))

private lemma isFinitelySupported_pair_snd_model {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] (P : Measure (X × Bool)) (hP : IsFinitelySupported P)
    (f : X → β) :
    IsFinitelySupported (P.map fun p : X × Bool ↦ (p.2, f p.1)) :=
  hP.map (fun p : X × Bool ↦ (p.2, f p.1))

private lemma isFinitelySupported_pair_model_fst {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] (P : Measure (X × Bool)) (hP : IsFinitelySupported P)
    (f : X → β) :
    IsFinitelySupported (P.map fun p : X × Bool ↦ (f p.1, p.1)) :=
  hP.map (fun p : X × Bool ↦ (f p.1, p.1))

omit [MeasurableSingletonClass X] in
private lemma support_prod_finset_of_isFinitelySupported (P : Measure (X × Bool))
    (hP : IsFinitelySupported P) :
    ∃ SX : Finset X,
      P ((SX ×ˢ (Finset.univ : Finset Bool) : Finset (X × Bool)) : Set (X × Bool))ᶜ = 0 := by
  classical
  obtain ⟨S, hS⟩ := hP
  refine ⟨S.image Prod.fst, ?_⟩
  refine measure_mono_null (fun p hp ↦ ?_) hS
  intro hmem
  apply hp
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true]
  exact Finset.mem_image_of_mem Prod.fst hmem

private lemma real_preimage_fst_singleton (P : Measure (X × Bool)) (x : X) :
    P.real ((Prod.fst : X × Bool → X) ⁻¹' {x}) = P.fst.real {x} := by
  rw [Measure.real, Measure.real, Measure.fst_apply (measurableSet_singleton x)]

omit [MeasurableSingletonClass X] in
private lemma real_preimage_snd_inter_fst (P : Measure (X × Bool)) (x : X) (y : Bool) :
    P.real ((Prod.snd : X × Bool → Bool) ⁻¹' {y} ∩ (Prod.fst : X × Bool → X) ⁻¹' {x}) =
      P.real {(x, y)} := by
  congr 1
  ext ⟨a, b⟩
  simp [and_comm]

private lemma real_fst_eq_add_bool (P : Measure (X × Bool)) [IsFiniteMeasure P] (x : X) :
    P.fst.real {x} = P.real {(x, true)} + P.real {(x, false)} := by
  have hpre :
      (Prod.fst : X × Bool → X) ⁻¹' {x} = ({(x, true)} : Set (X × Bool)) ∪ {(x, false)} := by
    ext ⟨a, b⟩
    cases b <;> simp
  rw [Measure.real, Measure.fst_apply (measurableSet_singleton x), hpre,
    measure_union (by simp) (measurableSet_singleton _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), Measure.real, Measure.real]

private lemma real_true_eq_zero_of_fst_zero {P : Measure (X × Bool)} [IsFiniteMeasure P] {x : X}
    (hx0 : P.fst.real {x} = 0) : P.real {(x, true)} = 0 := by
  have hle : P.real {(x, true)} ≤ P.fst.real {x} := by
    rw [real_fst_eq_add_bool]; exact le_add_of_nonneg_right measureReal_nonneg
  exact le_antisymm (hle.trans_eq hx0) measureReal_nonneg

private lemma real_false_eq_zero_of_fst_zero {P : Measure (X × Bool)} [IsFiniteMeasure P] {x : X}
    (hx0 : P.fst.real {x} = 0) : P.real {(x, false)} = 0 := by
  have hle : P.real {(x, false)} ≤ P.fst.real {x} := by
    rw [real_fst_eq_add_bool]; exact le_add_of_nonneg_left measureReal_nonneg
  exact le_antisymm (hle.trans_eq hx0) measureReal_nonneg

private lemma mem_support_of_fst_real_ne_zero {P : Measure (X × Bool)} [IsFiniteMeasure P]
    {SX : Finset X}
    (hSX : P ((SX ×ˢ (Finset.univ : Finset Bool) : Finset (X × Bool)) : Set (X × Bool))ᶜ = 0)
    {x : X} (hx0 : P.fst.real {x} ≠ 0) : x ∈ SX := by
  by_contra hnot
  have ht0 : P.real {(x, true)} = 0 :=
    measureReal_singleton_eq_zero_of_compl_null (x := (x, true)) hSX (by simp [hnot])
  have hf0 : P.real {(x, false)} = 0 :=
    measureReal_singleton_eq_zero_of_compl_null (x := (x, false)) hSX (by simp [hnot])
  exact hx0 (by rw [real_fst_eq_add_bool, ht0, hf0, add_zero])

/-- A finitely supported probability distribution `P` on `X × Bool` is noiseless if and only if
its Bayes risk `risk P (bayesRiskMinimizer P)` vanishes. -/
theorem isNoiseless_iff_risk_eq_zero (P : Measure (X × Bool)) [IsProbabilityMeasure P]
    (hP : IsFinitelySupported P) :
    IsNoiseless P ↔ risk P (fun x ↦ (bayesRiskMinimizer P x : ℝ)) = 0 := by
  classical
  obtain ⟨SX, hSX⟩ := support_prod_finset_of_isFinitelySupported P hP
  rw [isNoiseless_def,
    condEntropyRVSupport_eq_zero_iff (aemeasurable_snd P hP) (aemeasurable_fst P hP)
      (isFinitelySupported_pair_snd_fst P hP),
    risk_eq_sum_of_isFinitelySupported hSX]
  have hnonneg : ∀ x ∈ SX,
      0 ≤ ∑ y : Bool, if Real.sign (bayesRiskMinimizer P x : ℝ) ≠ labelVal y then P.real {(x, y)}
        else 0 :=
    fun x _ ↦ Finset.sum_nonneg fun y _ ↦ by split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  simp_rw [real_preimage_fst_singleton P, real_preimage_snd_inter_fst]
  have hneg1 : Real.sign (-1 : ℝ) = -1 := Real.sign_of_neg (by norm_num)
  constructor
  · intro h x hxSX
    simp only [Fintype.sum_bool, labelVal_true, labelVal_false]
    by_cases hx0 : P.fst.real {x} = 0
    · have hle_true : P.real {(x, true)} ≤ P.fst.real {x} := by
        rw [real_fst_eq_add_bool]; exact le_add_of_nonneg_right measureReal_nonneg
      have hle_false : P.real {(x, false)} ≤ P.fst.real {x} := by
        rw [real_fst_eq_add_bool]; exact le_add_of_nonneg_left measureReal_nonneg
      have htrue0 : P.real {(x, true)} = 0 := le_antisymm (hle_true.trans_eq hx0) measureReal_nonneg
      have hfalse0 : P.real {(x, false)} = 0 :=
        le_antisymm (hle_false.trans_eq hx0) measureReal_nonneg
      simp [htrue0, hfalse0]
    · obtain ⟨y, hy⟩ := h x hx0
      cases y
      · have htrue0 : P.real {(x, true)} = 0 := by
          linarith [real_fst_eq_add_bool P x, hy]
        have hfalse_pos : 0 < P.fst.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hx0)
        have hnot_le : P.real {(x, true)} < P.real {(x, false)} := by linarith
        have hb : (bayesRiskMinimizer P x : ℝ) = -1 := bayesRiskMinimizer_coe_of_lt hnot_le
        rw [hb, hneg1]
        have h1 : (-1 : ℝ) ≠ 1 := by norm_num
        have h2 : ¬ ((-1 : ℝ) ≠ -1) := by norm_num
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
          htrue0, add_zero]
      · have hfalse0 : P.real {(x, false)} = 0 := by
          linarith [real_fst_eq_add_bool P x, hy]
        have hle : P.real {(x, false)} ≤ P.real {(x, true)} := by
          rw [hfalse0]; exact measureReal_nonneg
        have hb : (bayesRiskMinimizer P x : ℝ) = 1 := bayesRiskMinimizer_coe_of_le hle
        rw [hb, Real.sign_one]
        have h1 : ¬ ((1 : ℝ) ≠ 1) := by norm_num
        have h2 : (1 : ℝ) ≠ -1 := by norm_num
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
          hfalse0, zero_add]
  · intro h x hx0
    by_cases hxSX : x ∈ SX
    · have hxsum := h x hxSX
      simp only [Fintype.sum_bool, labelVal_true, labelVal_false] at hxsum
      have hterm1 : (if Real.sign (bayesRiskMinimizer P x : ℝ) ≠ 1 then P.real {(x, true)} else 0) =
          0 := by
        have hnn :
            0 ≤ if Real.sign (bayesRiskMinimizer P x : ℝ) ≠ -1 then P.real {(x, false)} else 0 := by
          split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
        have hnn1 :
            0 ≤ if Real.sign (bayesRiskMinimizer P x : ℝ) ≠ 1 then P.real {(x, true)} else 0 := by
          split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
        linarith
      have hterm2 :
          (if Real.sign (bayesRiskMinimizer P x : ℝ) ≠ -1 then P.real {(x, false)} else 0) =
            0 := by
        linarith
      by_cases hle : P.real {(x, false)} ≤ P.real {(x, true)}
      · have hb : (bayesRiskMinimizer P x : ℝ) = 1 := bayesRiskMinimizer_coe_of_le hle
        rw [hb, Real.sign_one] at hterm2
        have h2 : (1 : ℝ) ≠ -1 := by norm_num
        rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hterm2
        refine ⟨true, ?_⟩
        rw [real_fst_eq_add_bool, hterm2, add_zero]
      · have hb : (bayesRiskMinimizer P x : ℝ) = -1 :=
          bayesRiskMinimizer_coe_of_lt (lt_of_not_ge hle)
        rw [hb, hneg1] at hterm1
        have h1 : (-1 : ℝ) ≠ 1 := by norm_num
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hterm1
        refine ⟨false, ?_⟩
        rw [real_fst_eq_add_bool, hterm1, zero_add]
    · have htrue0 : P.real {(x, true)} = 0 :=
        measureReal_singleton_eq_zero_of_compl_null hSX (by simp [hxSX])
      have hfalse0 : P.real {(x, false)} = 0 :=
        measureReal_singleton_eq_zero_of_compl_null hSX (by simp [hxSX])
      have hfst0 : P.fst.real {x} = 0 := by rw [real_fst_eq_add_bool, htrue0, hfalse0, add_zero]
      exact False.elim (hx0 hfst0)

/-- Empirical-measure specialization of `isNoiseless_iff_risk_eq_zero`. -/
theorem isNoiseless_empiricalDist_iff_risk_eq_zero {n : ℕ} [NeZero n]
    (S : Fin n → X × Bool) :
    IsNoiseless (empiricalDist S) ↔
      risk (empiricalDist S) (fun x ↦ (bayesRiskMinimizer (empiricalDist S) x : ℝ)) = 0 :=
  isNoiseless_iff_risk_eq_zero (empiricalDist S) (isFinitelySupported_empiricalDist S)

private lemma risk_eq_zero_iff_fiber_det {P : Measure (X × Bool)} [IsProbabilityMeasure P]
    (hP : IsFinitelySupported P) (h : X → ℝ) :
    risk P h = 0 ↔ ∀ x : X, P.fst.real {x} ≠ 0 →
      (Real.sign (h x) = 1 → P.real {(x, true)} = P.fst.real {x}) ∧
      (Real.sign (h x) = -1 → P.real {(x, false)} = P.fst.real {x}) ∧
      Real.sign (h x) ≠ 0 := by
  classical
  obtain ⟨SX, hSX⟩ := support_prod_finset_of_isFinitelySupported P hP
  rw [risk_eq_sum_of_isFinitelySupported hSX]
  have hnonneg : ∀ x ∈ SX,
      0 ≤ ∑ y : Bool, if Real.sign (h x) ≠ labelVal y then P.real {(x, y)} else 0 :=
    fun x _ ↦ Finset.sum_nonneg fun y _ ↦ by split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  simp_rw [Fintype.sum_bool, labelVal_true, labelVal_false]
  constructor
  · intro hall x hx0
    have hxSX : x ∈ SX := by
      by_contra hnot
      have ht0 : P.real {(x, true)} = 0 :=
        measureReal_singleton_eq_zero_of_compl_null hSX (by simp [hnot])
      have hf0 : P.real {(x, false)} = 0 :=
        measureReal_singleton_eq_zero_of_compl_null hSX (by simp [hnot])
      exact hx0 (by rw [real_fst_eq_add_bool, ht0, hf0, add_zero])
    have hxsum := hall x hxSX
    have hnn1 : 0 ≤ if Real.sign (h x) ≠ 1 then P.real {(x, true)} else 0 := by
      split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
    have hnn2 : 0 ≤ if Real.sign (h x) ≠ -1 then P.real {(x, false)} else 0 := by
      split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
    have ht0 : (if Real.sign (h x) ≠ 1 then P.real {(x, true)} else 0) = 0 := by linarith
    have hf0 : (if Real.sign (h x) ≠ -1 then P.real {(x, false)} else 0) = 0 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · intro hs1
      have hne : Real.sign (h x) ≠ -1 := by rw [hs1]; norm_num
      rw [ite_eq_left_of_eq_true _ _ (eq_true hne)] at hf0
      rw [real_fst_eq_add_bool, hf0, add_zero]
    · intro hsm1
      have hne : Real.sign (h x) ≠ 1 := by rw [hsm1]; norm_num
      rw [ite_eq_left_of_eq_true _ _ (eq_true hne)] at ht0
      rw [real_fst_eq_add_bool, ht0, zero_add]
    · intro hs0
      have hne1 : Real.sign (h x) ≠ 1 := by rw [hs0]; norm_num
      have hne2 : Real.sign (h x) ≠ -1 := by rw [hs0]; norm_num
      rw [ite_eq_left_of_eq_true _ _ (eq_true hne1)] at ht0
      rw [ite_eq_left_of_eq_true _ _ (eq_true hne2)] at hf0
      exact hx0 (by rw [real_fst_eq_add_bool, ht0, hf0, add_zero])
  · intro hdet x hxSX
    by_cases hx0 : P.fst.real {x} = 0
    · simp [real_true_eq_zero_of_fst_zero hx0, real_false_eq_zero_of_fst_zero hx0]
    · obtain ⟨hs1, hsm1, hs0⟩ := hdet x hx0
      rcases lt_trichotomy (h x) 0 with hlt | heq | hgt
      · have hsign : Real.sign (h x) = -1 := Real.sign_of_neg hlt
        have hfalse := hsm1 hsign
        have htrue0 : P.real {(x, true)} = 0 := by linarith [real_fst_eq_add_bool P x]
        rw [hsign]
        have h1 : (-1 : ℝ) ≠ 1 := by norm_num
        have h2 : ¬ ((-1 : ℝ) ≠ -1) := by norm_num
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
          htrue0, add_zero]
      · exact False.elim (hs0 (by rw [heq, Real.sign_zero]))
      · have hsign : Real.sign (h x) = 1 := Real.sign_of_pos hgt
        have htrue := hs1 hsign
        have hfalse0 : P.real {(x, false)} = 0 := by linarith [real_fst_eq_add_bool P x]
        rw [hsign]
        have h1 : ¬ ((1 : ℝ) ≠ 1) := by norm_num
        have h2 : (1 : ℝ) ≠ -1 := by norm_num
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
          hfalse0, zero_add]

private lemma isLossless_iff_condEntropyRVSupport_eq_condEntropy {P : Measure (X × Bool)}
    [IsProbabilityMeasure P] (hP : IsFinitelySupported P) (f : X → Set.Icc (-1 : ℝ) 1) :
    IsLossless P f ↔
      condEntropyRVSupport (Prod.snd : X × Bool → Bool) (fun p : X × Bool ↦ f p.1) P =
        condEntropyRVSupport (Prod.snd : X × Bool → Bool) Prod.fst P := by
  rw [isLossless_def]
  have hf_meas := aemeasurable_model P hP f
  have hfst_meas := aemeasurable_fst P hP
  have hsnd_meas := aemeasurable_snd P hP
  have hpairF := isFinitelySupported_pair_snd_model P hP f
  have hpairX := isFinitelySupported_pair_snd_fst P hP
  have hpairF' := isFinitelySupported_pair_model_snd P hP f
  have hpairX' := isFinitelySupported_pair_fst_snd P hP
  rw [← ENNReal.toReal_eq_toReal_iff'
    (mutualInfoRV_ne_top_of_isFinitelySupported hf_meas hsnd_meas hpairF')
    (mutualInfoRV_ne_top_of_isFinitelySupported hfst_meas hsnd_meas hpairX'),
    mutualInfoRV_comm hf_meas hsnd_meas, mutualInfoRV_comm hfst_meas hsnd_meas,
    toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hsnd_meas hf_meas hpairF,
    toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hsnd_meas hfst_meas hpairX]
  constructor
  · intro h; linarith
  · intro h; linarith

private lemma real_preimage_model_eq_sum_of_support {P : Measure (X × Bool)} [IsFiniteMeasure P]
    {SX : Finset X}
    (hSX : P ((SX ×ˢ (Finset.univ : Finset Bool) : Finset (X × Bool)) : Set (X × Bool))ᶜ = 0)
    (f : X → Set.Icc (-1 : ℝ) 1) (s : Set.Icc (-1 : ℝ) 1) :
    P.real ((fun p : X × Bool ↦ f p.1) ⁻¹' {s}) =
      ∑ x ∈ SX, if f x = s then P.fst.real {x} else 0 := by
  classical
  rw [IsFinitelySupported.measureReal_eq_sum hSX _, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Fintype.sum_bool]
  rw [real_fst_eq_add_bool]
  by_cases hfx : f x = s
  · simp [hfx]
  · simp [hfx]

private lemma real_preimage_snd_inter_model_eq_sum {P : Measure (X × Bool)} [IsFiniteMeasure P]
    {SX : Finset X}
    (hSX : P ((SX ×ˢ (Finset.univ : Finset Bool) : Finset (X × Bool)) : Set (X × Bool))ᶜ = 0)
    (f : X → Set.Icc (-1 : ℝ) 1) (s : Set.Icc (-1 : ℝ) 1) (y : Bool) :
    P.real ((Prod.snd : X × Bool → Bool) ⁻¹' {y} ∩ (fun p : X × Bool ↦ f p.1) ⁻¹' {s}) =
      ∑ x ∈ SX, if f x = s then P.real {(x, y)} else 0 := by
  classical
  rw [IsFinitelySupported.measureReal_eq_sum hSX _, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  cases y
  · rw [Fintype.sum_bool]
    by_cases hfx : f x = s <;> simp [hfx]
  · rw [Fintype.sum_bool]
    by_cases hfx : f x = s <;> simp [hfx]

private lemma condEntropy_model_eq_zero_iff_fiber_det {P : Measure (X × Bool)}
    [IsProbabilityMeasure P] (hP : IsFinitelySupported P)
    (hNoiseless : IsNoiseless P) {SX : Finset X}
    (hSX : P ((SX ×ˢ (Finset.univ : Finset Bool) : Finset (X × Bool)) : Set (X × Bool))ᶜ = 0)
    (f : X → Set.Icc (-1 : ℝ) 1) :
    condEntropyRVSupport (Prod.snd : X × Bool → Bool) (fun p : X × Bool ↦ f p.1) P = 0 ↔
      ∀ x₁ ∈ SX, P.fst.real {x₁} ≠ 0 → ∀ x₂ ∈ SX, P.fst.real {x₂} ≠ 0 →
        f x₁ = f x₂ →
          (P.real {(x₁, true)} = 0 ↔ P.real {(x₂, true)} = 0) ∧
          (P.real {(x₁, false)} = 0 ↔ P.real {(x₂, false)} = 0) := by
  classical
  have hf_meas := aemeasurable_model P hP f
  have hsnd_meas := aemeasurable_snd P hP
  have hpairF := isFinitelySupported_pair_snd_model P hP f
  rw [condEntropyRVSupport_eq_zero_iff hsnd_meas hf_meas hpairF]
  have hdet_X : ∀ x : X, P.fst.real {x} ≠ 0 → P.real {(x, true)} = 0 ∨ P.real {(x, false)} = 0 := by
    have hce := hNoiseless
    rw [isNoiseless_def, condEntropyRVSupport_eq_zero_iff hsnd_meas (aemeasurable_fst P hP)
      (isFinitelySupported_pair_snd_fst P hP)] at hce
    intro x hx0
    have hx0' : P.real ((Prod.fst : X × Bool → X) ⁻¹' {x}) ≠ 0 := by
      rwa [real_preimage_fst_singleton P]
    obtain ⟨y, hy⟩ := hce x hx0'
    rw [real_preimage_snd_inter_fst, real_preimage_fst_singleton P] at hy
    cases y
    · exact Or.inl (by linarith [real_fst_eq_add_bool P x])
    · exact Or.inr (by linarith [real_fst_eq_add_bool P x])
  constructor
  · intro h x₁ hx₁ hx₁_pos x₂ hx₂ hx₂_pos hfeq
    have hs_pos : P.real ((fun p : X × Bool ↦ f p.1) ⁻¹' {f x₁}) ≠ 0 := by
      rw [real_preimage_model_eq_sum_of_support hSX f (f x₁)]
      have hterm : 0 < P.fst.real {x₁} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hx₁_pos)
      have hnn : ∀ x ∈ SX, 0 ≤ if f x = f x₁ then P.fst.real {x} else 0 := fun x _ ↦ by
        split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
      have hle : (if f x₁ = f x₁ then P.fst.real {x₁} else 0) ≤
          ∑ x ∈ SX, if f x = f x₁ then P.fst.real {x} else 0 :=
        Finset.single_le_sum hnn hx₁
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hle
      exact (lt_of_lt_of_le hterm hle).ne'
    obtain ⟨y, hy⟩ := h (f x₁) hs_pos
    have hy0 :
        P.real ((Prod.snd : X × Bool → Bool) ⁻¹' {!y} ∩ (fun p : X × Bool ↦ f p.1) ⁻¹' {f x₁}) =
          0 := by
      have hsum_bool :
          P.real ((Prod.snd : X × Bool → Bool) ⁻¹' {true} ∩
            (fun p : X × Bool ↦ f p.1) ⁻¹' {f x₁}) +
          P.real ((Prod.snd : X × Bool → Bool) ⁻¹' {false} ∩
            (fun p : X × Bool ↦ f p.1) ⁻¹' {f x₁}) =
            P.real ((fun p : X × Bool ↦ f p.1) ⁻¹' {f x₁}) := by
        rw [real_preimage_snd_inter_model_eq_sum hSX, real_preimage_snd_inter_model_eq_sum hSX,
          real_preimage_model_eq_sum_of_support hSX, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hfx : f x = f x₁
        · simp [hfx, real_fst_eq_add_bool]
        · simp [hfx]
      cases y
      · rw [Bool.not_false]
        linarith
      · rw [Bool.not_true]
        linarith
    rw [real_preimage_snd_inter_model_eq_sum hSX] at hy0
    have hnonneg : ∀ x ∈ SX, 0 ≤ if f x = f x₁ then P.real {(x, !y)} else 0 :=
      fun x _ ↦ by split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
    rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg] at hy0
    have h1 : P.real {(x₁, !y)} = 0 := by
      have h := hy0 x₁ hx₁
      simpa using h
    have h2 : P.real {(x₂, !y)} = 0 := by
      have h := hy0 x₂ hx₂
      simpa [hfeq] using h
    cases y
    · have ht1 : P.real {(x₁, true)} = 0 := h1
      have ht2 : P.real {(x₂, true)} = 0 := h2
      have hf1 : P.real {(x₁, false)} ≠ 0 := fun h0 ↦
        hx₁_pos (by rw [real_fst_eq_add_bool, ht1, h0, add_zero])
      have hf2 : P.real {(x₂, false)} ≠ 0 := fun h0 ↦
        hx₂_pos (by rw [real_fst_eq_add_bool, ht2, h0, add_zero])
      exact ⟨by simp [ht1, ht2], by simp [hf1, hf2]⟩
    · have hf1 : P.real {(x₁, false)} = 0 := h1
      have hf2 : P.real {(x₂, false)} = 0 := h2
      have ht1 : P.real {(x₁, true)} ≠ 0 := fun h0 ↦
        hx₁_pos (by rw [real_fst_eq_add_bool, h0, hf1, add_zero])
      have ht2 : P.real {(x₂, true)} ≠ 0 := fun h0 ↦
        hx₂_pos (by rw [real_fst_eq_add_bool, h0, hf2, add_zero])
      exact ⟨by simp [ht1, ht2], by simp [hf1, hf2]⟩
  · intro hfib s hs_pos
    rw [real_preimage_model_eq_sum_of_support hSX] at hs_pos
    have hex : ∃ x₀ ∈ SX, f x₀ = s ∧ P.fst.real {x₀} ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hsum0 : (∑ x ∈ SX, if f x = s then P.fst.real {x} else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          by_cases hfx : f x = s
          · simp [hfx, hnone x hx hfx]
          · simp [hfx]
      exact hs_pos hsum0
    obtain ⟨x₀, hx₀, hfx₀, hx₀_pos⟩ := hex
    rcases hdet_X x₀ hx₀_pos with ht0 | hf0
    · refine ⟨false, ?_⟩
      rw [real_preimage_snd_inter_model_eq_sum hSX, real_preimage_model_eq_sum_of_support hSX]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      by_cases hfx : f x = s
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hfx),
          ite_eq_left_of_eq_true _ _ (eq_true hfx)]
        by_cases hx_pos : P.fst.real {x} = 0
        · have hle : P.real {(x, false)} ≤ P.fst.real {x} := by
            rw [real_fst_eq_add_bool]; exact le_add_of_nonneg_left measureReal_nonneg
          rw [le_antisymm (hle.trans_eq hx_pos) measureReal_nonneg, hx_pos]
        · have htrue0 : P.real {(x, true)} = 0 :=
            (hfib x₀ hx₀ hx₀_pos x hx hx_pos (hfx₀.trans hfx.symm)).1.mp ht0
          rw [real_fst_eq_add_bool, htrue0, zero_add]
      · simp [hfx]
    · refine ⟨true, ?_⟩
      rw [real_preimage_snd_inter_model_eq_sum hSX, real_preimage_model_eq_sum_of_support hSX]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      by_cases hfx : f x = s
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hfx),
          ite_eq_left_of_eq_true _ _ (eq_true hfx)]
        by_cases hx_pos : P.fst.real {x} = 0
        · have hle : P.real {(x, true)} ≤ P.fst.real {x} := by
            rw [real_fst_eq_add_bool]; exact le_add_of_nonneg_right measureReal_nonneg
          rw [le_antisymm (hle.trans_eq hx_pos) measureReal_nonneg, hx_pos]
        · have hfalse0 : P.real {(x, false)} = 0 :=
            (hfib x₀ hx₀ hx₀_pos x hx hx_pos (hfx₀.trans hfx.symm)).2.mp hf0
          rw [real_fst_eq_add_bool, hfalse0, add_zero]
      · simp [hfx]

/-- Under noiselessness of a finitely supported probability distribution `P`, a model
`f : X → Set.Icc (-1 : ℝ) 1` is lossless if and only if there exists a bijection
`g : Set.Icc (-1 : ℝ) 1 → ℝ` achieving minimal risk. -/
theorem isLossless_iff_exists_bijective_risk_eq (P : Measure (X × Bool)) [IsProbabilityMeasure P]
    (hP : IsFinitelySupported P) (hNoiseless : IsNoiseless P) (f : X → Set.Icc (-1 : ℝ) 1) :
    IsLossless P f ↔
      ∃ g : Set.Icc (-1 : ℝ) 1 → ℝ, Function.Bijective g ∧
        risk P (fun x ↦ g (f x)) = risk P (fun x ↦ (bayesRiskMinimizer P x : ℝ)) := by
  classical
  have hrisk0 : risk P (fun x ↦ (bayesRiskMinimizer P x : ℝ)) = 0 :=
    (isNoiseless_iff_risk_eq_zero P hP).1 hNoiseless
  rw [hrisk0, isLossless_iff_condEntropyRVSupport_eq_condEntropy hP f,
    (isNoiseless_def P).mp hNoiseless]
  obtain ⟨SX, hSX⟩ := support_prod_finset_of_isFinitelySupported P hP
  rw [condEntropy_model_eq_zero_iff_fiber_det hP hNoiseless hSX f]
  constructor
  · intro hfib
    let SXpos := SX.filter fun x ↦ P.fst.real {x} ≠ 0
    let S := SXpos.image f
    let v : Set.Icc (-1 : ℝ) 1 → ℝ := fun s ↦
      if ∃ x ∈ SXpos, f x = s ∧ P.real {(x, true)} ≠ 0
      then (s.1 + 2) / 3
      else -((s.1 + 2) / 3)
    have hs_pos : ∀ s : Set.Icc (-1 : ℝ) 1, 0 < (s.1 + 2) / 3 := fun s ↦ by
      have hs1 : -1 ≤ s.1 := s.2.1
      linarith
    have hv_inj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, v s₁ = v s₂ → s₁ = s₂ := by
      intro s₁ _ s₂ _ hveq
      dsimp only [v] at hveq
      split_ifs at hveq with h1 h2 h2
      · apply Subtype.ext; linarith
      · have hp1 := hs_pos s₁; have hp2 := hs_pos s₂; linarith
      · have hp1 := hs_pos s₁; have hp2 := hs_pos s₂; linarith
      · apply Subtype.ext; linarith
    obtain ⟨g, hgbij, hgeq⟩ := exists_bijective_extension_of_injOn (S := S) v hv_inj
    refine ⟨g, hgbij, (risk_eq_zero_iff_fiber_det hP (fun x ↦ g (f x))).2 fun x hx0 ↦ ?_⟩
    have hxSX : x ∈ SX := mem_support_of_fst_real_ne_zero hSX hx0
    have hxpos : x ∈ SXpos := Finset.mem_filter.mpr ⟨hxSX, hx0⟩
    have hfxS : f x ∈ S := Finset.mem_image_of_mem f hxpos
    rw [hgeq (f x) hfxS]
    dsimp only [v]
    by_cases ht_pos : P.real {(x, true)} ≠ 0
    · have hex : ∃ x' ∈ SXpos, f x' = f x ∧ P.real {(x', true)} ≠ 0 := ⟨x, hxpos, rfl, ht_pos⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hex)]
      have hpos_val : 0 < ((f x).1 + 2) / 3 := hs_pos (f x)
      have hsign : Real.sign (((f x).1 + 2) / 3) = 1 := Real.sign_of_pos hpos_val
      have hf0 : P.real {(x, false)} = 0 := by
        have hce := hNoiseless
        rw [isNoiseless_def, condEntropyRVSupport_eq_zero_iff (aemeasurable_snd P hP)
          (aemeasurable_fst P hP) (isFinitelySupported_pair_snd_fst P hP)] at hce
        have hx0' : P.real ((Prod.fst : X × Bool → X) ⁻¹' {x}) ≠ 0 := by
          rwa [real_preimage_fst_singleton P]
        obtain ⟨y, hy⟩ := hce x hx0'
        rw [real_preimage_snd_inter_fst, real_preimage_fst_singleton P] at hy
        cases y
        · exfalso; apply ht_pos; linarith [real_fst_eq_add_bool P x]
        · linarith [real_fst_eq_add_bool P x]
      refine ⟨fun _ ↦ by rw [real_fst_eq_add_bool, hf0, add_zero],
        fun hneg ↦ False.elim (by linarith [hsign, hneg]), by rw [hsign]; norm_num⟩
    · push Not at ht_pos
      have hf_pos : P.real {(x, false)} ≠ 0 := fun h0 ↦
        hx0 (by rw [real_fst_eq_add_bool, ht_pos, h0, add_zero])
      have hnot_ex : ¬ ∃ x' ∈ SXpos, f x' = f x ∧ P.real {(x', true)} ≠ 0 := by
        rintro ⟨x', hx'pos, hfx', ht'⟩
        have hx'SX := (Finset.mem_filter.mp hx'pos).1
        have hx'_pos := (Finset.mem_filter.mp hx'pos).2
        have hiff := (hfib x' hx'SX hx'_pos x hxSX hx0 hfx').1
        exact ht' (hiff.mpr ht_pos)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_ex)]
      have hneg_val : -(((f x).1 + 2) / 3) < 0 := by linarith [hs_pos (f x)]
      have hsign : Real.sign (-(((f x).1 + 2) / 3)) = -1 := Real.sign_of_neg hneg_val
      refine ⟨fun h1 ↦ False.elim (by linarith [hsign, h1]),
        fun _ ↦ by rw [real_fst_eq_add_bool, ht_pos, zero_add], by rw [hsign]; norm_num⟩
  · rintro ⟨g, _, hrisk⟩ x₁ hx₁ hx₁_pos x₂ hx₂ hx₂_pos hfeq
    have hdet := (risk_eq_zero_iff_fiber_det hP (fun x ↦ g (f x))).1 hrisk
    obtain ⟨hs1_1, hsm1_1, hs0_1⟩ := hdet x₁ hx₁_pos
    obtain ⟨hs1_2, hsm1_2, _⟩ := hdet x₂ hx₂_pos
    rw [hfeq] at hs1_1 hsm1_1 hs0_1
    rcases lt_trichotomy (g (f x₂)) 0 with hlt | heq | hgt
    · have hs : Real.sign (g (f x₂)) = -1 := Real.sign_of_neg hlt
      have hf1 := hsm1_1 hs
      have hf2 := hsm1_2 hs
      have ht1 : P.real {(x₁, true)} = 0 := by linarith [real_fst_eq_add_bool P x₁]
      have ht2 : P.real {(x₂, true)} = 0 := by linarith [real_fst_eq_add_bool P x₂]
      exact ⟨by simp [ht1, ht2], by simp [hf1, hf2, hx₁_pos, hx₂_pos]⟩
    · exact False.elim (hs0_1 (by rw [heq, Real.sign_zero]))
    · have hs : Real.sign (g (f x₂)) = 1 := Real.sign_of_pos hgt
      have ht1 := hs1_1 hs
      have ht2 := hs1_2 hs
      have hf1 : P.real {(x₁, false)} = 0 := by linarith [real_fst_eq_add_bool P x₁]
      have hf2 : P.real {(x₂, false)} = 0 := by linarith [real_fst_eq_add_bool P x₂]
      exact ⟨by simp [ht1, ht2, hx₁_pos, hx₂_pos], by simp [hf1, hf2]⟩

/-- Empirical-measure specialization of `isLossless_iff_exists_bijective_risk_eq`. -/
theorem isLossless_empiricalDist_iff_exists_bijective_risk_eq {n : ℕ} [NeZero n]
    (S : Fin n → X × Bool) (hNoiseless : IsNoiseless (empiricalDist S))
    (f : X → Set.Icc (-1 : ℝ) 1) :
    IsLossless (empiricalDist S) f ↔
      ∃ g : Set.Icc (-1 : ℝ) 1 → ℝ, Function.Bijective g ∧
        risk (empiricalDist S) (fun x ↦ g (f x)) =
          risk (empiricalDist S) (fun x ↦ (bayesRiskMinimizer (empiricalDist S) x : ℝ)) :=
  isLossless_iff_exists_bijective_risk_eq (empiricalDist S) (isFinitelySupported_empiricalDist S)
    hNoiseless f

end NoiselessAndLossless

section LMCAndMarginMaximization

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

omit [MeasurableSingletonClass X] in
/-- A model `f` is an LMC of `P` if and only if $I_P(F; X) = I_P(F; Y) = I_P(Y; X)$. -/
theorem isLMC_iff_mutualInfo_eq (P : Measure (X × Bool)) (f : X → Set.Icc (-1 : ℝ) 1) :
    IsLMC P f ↔
      mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.fst P =
          mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P ∧
        mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P =
          mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P := by
  rw [isLMC_def, isLossless_def, isMaximalCompressor_def, and_comm]

omit [MeasurableSingletonClass X] in
/-- Empirical-measure specialization of `isLMC_iff_mutualInfo_eq`. -/
theorem isLMC_empiricalDist_iff_mutualInfo_eq {n : ℕ} [NeZero n] (S : Fin n → X × Bool)
    (f : X → Set.Icc (-1 : ℝ) 1) :
    IsLMC (empiricalDist S) f ↔
      mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.fst (empiricalDist S) =
          mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd (empiricalDist S) ∧
        mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd (empiricalDist S) =
          mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd (empiricalDist S) :=
  isLMC_iff_mutualInfo_eq (empiricalDist S) f

/-- Pointwise characterization of margin maximizers on any finitely supported probability
distribution `P`: `h : X → ℝ` is a margin maximizer iff for every support feature `x`
(`P.fst.real {x} ≠ 0`), `h x ∈ [-1, 1]`, `h x = 1` when `P.real {(x, false)} < P.real {(x, true)}`,
and `h x = -1` when `P.real {(x, true)} < P.real {(x, false)}`. -/
theorem isMarginMaximizer_iff_pointwise (P : Measure (X × Bool)) [IsProbabilityMeasure P]
    (hP : IsFinitelySupported P) (h : X → ℝ) :
    IsMarginMaximizer P h ↔
      (∀ x : X, P.fst {x} ≠ 0 → h x ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ x : X, P.fst.real {x} ≠ 0 →
        (P.real {(x, false)} < P.real {(x, true)} → h x = 1) ∧
        (P.real {(x, true)} < P.real {(x, false)} → h x = -1) := by
  classical
  obtain ⟨SX, hSX⟩ := support_prod_finset_of_isFinitelySupported P hP
  rw [isMarginMaximizer_def]
  refine and_congr_right fun hrange ↦ ?_
  let hBest : X → Set.Icc (-1 : ℝ) 1 := bayesRiskMinimizer P
  have hmem_iff : ∀ x : X, P.fst.real {x} ≠ 0 → h x ∈ Set.Icc (-1 : ℝ) 1 := fun x hx ↦
    hrange x fun h0 ↦ hx (by simp [Measure.real, h0])
  have hterm_le : ∀ x : X, ∀ c : ℝ, c ∈ Set.Icc (-1 : ℝ) 1 →
      P.real {(x, true)} * (1 * c) + P.real {(x, false)} * (-1 * c) ≤
        |P.real {(x, true)} - P.real {(x, false)}| := by
    intro x c hc
    have heq : P.real {(x, true)} * (1 * c) + P.real {(x, false)} * (-1 * c) =
        (P.real {(x, true)} - P.real {(x, false)}) * c := by ring
    rw [heq]
    calc
      (P.real {(x, true)} - P.real {(x, false)}) * c
        ≤ |(P.real {(x, true)} - P.real {(x, false)}) * c| := le_abs_self _
      _ = |P.real {(x, true)} - P.real {(x, false)}| * |c| := abs_mul _ _
      _ ≤ |P.real {(x, true)} - P.real {(x, false)}| * 1 :=
        mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hc.1, hc.2⟩) (abs_nonneg _)
      _ = |P.real {(x, true)} - P.real {(x, false)}| := mul_one _
  have hbest_eq : ∀ x : X,
      P.real {(x, true)} * (1 * (hBest x : ℝ)) + P.real {(x, false)} * (-1 * (hBest x : ℝ)) =
        |P.real {(x, true)} - P.real {(x, false)}| := by
    intro x
    by_cases hle : P.real {(x, false)} ≤ P.real {(x, true)}
    · have hb : (hBest x : ℝ) = 1 := bayesRiskMinimizer_coe_of_le hle
      rw [hb, abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
    · have hlt : P.real {(x, true)} < P.real {(x, false)} := lt_of_not_ge hle
      have hb : (hBest x : ℝ) = -1 := bayesRiskMinimizer_coe_of_lt hlt
      rw [hb, abs_of_neg (sub_neg.mpr hlt)]
      ring
  constructor
  · intro hmax x hx0
    have hle := hmax hBest
    rw [expectedMargin_eq_sum_of_isFinitelySupported hSX,
      expectedMargin_eq_sum_of_isFinitelySupported hSX] at hle
    have hterm : ∀ z ∈ SX,
        ∑ y : Bool, P.real {(z, y)} * (labelVal y * h z) ≤
          ∑ y : Bool, P.real {(z, y)} * (labelVal y * (hBest z : ℝ)) := by
      intro z hz
      simp only [Fintype.sum_bool, labelVal_true, labelVal_false, hbest_eq z]
      by_cases hz0 : P.fst.real {z} = 0
      · simp [real_true_eq_zero_of_fst_zero hz0, real_false_eq_zero_of_fst_zero hz0]
      · exact hterm_le z (h z) (hmem_iff z hz0)
    have hxSX : x ∈ SX := mem_support_of_fst_real_ne_zero hSX hx0
    have heq_x : ∑ y : Bool, P.real {(x, y)} * (labelVal y * h x) =
        ∑ y : Bool, P.real {(x, y)} * (labelVal y * (hBest x : ℝ)) := by
      have hdiff_le : ∀ z ∈ SX,
          0 ≤ (∑ y : Bool, P.real {(z, y)} * (labelVal y * (hBest z : ℝ))) -
            (∑ y : Bool, P.real {(z, y)} * (labelVal y * h z)) :=
        fun z hz ↦ sub_nonneg.mpr (hterm z hz)
      have hsum_diff :
          ∑ z ∈ SX, ((∑ y : Bool, P.real {(z, y)} * (labelVal y * (hBest z : ℝ))) -
            (∑ y : Bool, P.real {(z, y)} * (labelVal y * h z))) = 0 := by
        have hsum_nonneg :
            0 ≤ ∑ z ∈ SX, ((∑ y : Bool, P.real {(z, y)} * (labelVal y * (hBest z : ℝ))) -
              (∑ y : Bool, P.real {(z, y)} * (labelVal y * h z))) :=
          Finset.sum_nonneg hdiff_le
        have hsum_nonpos :
            ∑ z ∈ SX, ((∑ y : Bool, P.real {(z, y)} * (labelVal y * (hBest z : ℝ))) -
              (∑ y : Bool, P.real {(z, y)} * (labelVal y * h z))) ≤ 0 := by
          rw [Finset.sum_sub_distrib]
          linarith
        exact le_antisymm hsum_nonpos hsum_nonneg
      rw [Finset.sum_eq_zero_iff_of_nonneg hdiff_le] at hsum_diff
      linarith [hsum_diff x hxSX]
    simp only [Fintype.sum_bool, labelVal_true, labelVal_false, hbest_eq x] at heq_x
    have hprod : (P.real {(x, true)} - P.real {(x, false)}) * h x =
        |P.real {(x, true)} - P.real {(x, false)}| := by linarith
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · have hpos : 0 < P.real {(x, true)} - P.real {(x, false)} := sub_pos.mpr hlt
      rw [abs_of_pos hpos] at hprod
      nlinarith
    · have hneg : P.real {(x, true)} - P.real {(x, false)} < 0 := sub_neg.mpr hlt
      rw [abs_of_neg hneg] at hprod
      nlinarith
  · intro hpt h'
    rw [expectedMargin_eq_sum_of_isFinitelySupported hSX,
      expectedMargin_eq_sum_of_isFinitelySupported hSX]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    simp only [Fintype.sum_bool, labelVal_true, labelVal_false]
    by_cases hx0 : P.fst.real {x} = 0
    · simp [real_true_eq_zero_of_fst_zero hx0, real_false_eq_zero_of_fst_zero hx0]
    · have hle_abs := hterm_le x (h' x : ℝ) (h' x).2
      have h_eq : P.real {(x, true)} * (1 * h x) + P.real {(x, false)} * (-1 * h x) =
          |P.real {(x, true)} - P.real {(x, false)}| := by
        rcases lt_trichotomy (P.real {(x, false)}) (P.real {(x, true)}) with hlt | heq | hgt
        · rw [(hpt x hx0).1 hlt, abs_of_pos (sub_pos.mpr hlt)]
          ring
        · rw [heq, sub_self, abs_zero]
          ring
        · rw [(hpt x hx0).2 hgt, abs_of_neg (sub_neg.mpr hgt)]
          ring
      linarith

private lemma condEntropy_model_snd_eq_zero_iff_const_on_classes {P : Measure (X × Bool)}
    [IsProbabilityMeasure P] (hP : IsFinitelySupported P)
    {SX : Finset X}
    (hSX : P ((SX ×ˢ (Finset.univ : Finset Bool) : Finset (X × Bool)) : Set (X × Bool))ᶜ = 0)
    (f : X → Set.Icc (-1 : ℝ) 1) :
    condEntropyRVSupport (fun p : X × Bool ↦ f p.1) Prod.snd P = 0 ↔
      ∀ y : Bool, P.snd.real {y} ≠ 0 →
        ∃ s : Set.Icc (-1 : ℝ) 1, ∀ x ∈ SX, P.real {(x, y)} ≠ 0 → f x = s := by
  classical
  have hf_meas := aemeasurable_model P hP f
  have hsnd_meas := aemeasurable_snd P hP
  have hpair := isFinitelySupported_pair_model_snd P hP f
  rw [condEntropyRVSupport_eq_zero_iff hf_meas hsnd_meas hpair]
  have hsnd_eq : ∀ y : Bool, P.real ((Prod.snd : X × Bool → Bool) ⁻¹' {y}) = P.snd.real {y} :=
    fun y ↦ by rw [Measure.real, Measure.real, Measure.snd_apply (measurableSet_singleton y)]
  have hinter_eq : ∀ s y,
      P.real ((fun p : X × Bool ↦ f p.1) ⁻¹' {s} ∩ (Prod.snd : X × Bool → Bool) ⁻¹' {y}) =
        ∑ x ∈ SX, if f x = s then P.real {(x, y)} else 0 := fun s y ↦ by
    rw [Set.inter_comm, real_preimage_snd_inter_model_eq_sum hSX]
  have hsnd_sum : ∀ y : Bool, P.snd.real {y} = ∑ x ∈ SX, P.real {(x, y)} := fun y ↦ by
    rw [← hsnd_eq y, IsFinitelySupported.measureReal_eq_sum hSX _, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases y <;> simp [Set.indicator_apply]
  constructor
  · intro h y hy
    have hy' : P.real ((Prod.snd : X × Bool → Bool) ⁻¹' {y}) ≠ 0 := by rwa [hsnd_eq]
    obtain ⟨s, hs⟩ := h y hy'
    rw [hinter_eq s y, hsnd_eq y, hsnd_sum y] at hs
    refine ⟨s, fun x hx hxy ↦ ?_⟩
    by_contra hne
    have hdiff : ∑ z ∈ SX, (P.real {(z, y)} - if f z = s then P.real {(z, y)} else 0) = 0 := by
      rw [Finset.sum_sub_distrib, hs, sub_self]
    have hnn : ∀ z ∈ SX, 0 ≤ P.real {(z, y)} - if f z = s then P.real {(z, y)} else 0 :=
      fun z _ ↦ by
        split_ifs
        · simp
        · rw [sub_zero]; exact measureReal_nonneg
    rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hdiff
    have hx0 := hdiff x hx
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), sub_zero] at hx0
    exact hxy hx0
  · intro h y hy
    rw [hsnd_eq] at hy
    obtain ⟨s, hs⟩ := h y hy
    refine ⟨s, ?_⟩
    rw [hinter_eq s y, hsnd_eq, hsnd_sum y]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    by_cases hxy : P.real {(x, y)} = 0
    · simp [hxy]
    · simp [hs x hx hxy]

/-- A model `f` on a noiseless finitely supported probability distribution `P` is an LMC if and
only if there exists a bijection `g : Set.Icc (-1 : ℝ) 1 → ℝ` such that `g ∘ f` is a margin
maximizer with respect to `P`. -/
theorem isLMC_iff_exists_bijective_isMarginMaximizer (P : Measure (X × Bool))
    [IsProbabilityMeasure P] (hP : IsFinitelySupported P) (hNoiseless : IsNoiseless P)
    (f : X → Set.Icc (-1 : ℝ) 1) :
    IsLMC P f ↔
      ∃ g : Set.Icc (-1 : ℝ) 1 → ℝ, Function.Bijective g ∧
        IsMarginMaximizer P (fun x ↦ g (f x)) := by
  classical
  obtain ⟨SX, hSX⟩ := support_prod_finset_of_isFinitelySupported P hP
  have hf_meas := aemeasurable_model P hP f
  have hfst_meas := aemeasurable_fst P hP
  have hsnd_meas := aemeasurable_snd P hP
  have hpairFX := isFinitelySupported_pair_model_fst P hP f
  have hpairFY := isFinitelySupported_pair_model_snd P hP f
  have hI_FX : (mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.fst P).toReal =
      (shannonEntropyRV (fun p : X × Bool ↦ f p.1) P).toReal := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hf_meas hfst_meas hpairFX,
      show (fun p : X × Bool ↦ f p.1) = f ∘ Prod.fst from rfl,
      condEntropyRVSupport_comp_self f hfst_meas hP.fst, sub_zero]
  have hI_FY : (mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P).toReal =
      (shannonEntropyRV (fun p : X × Bool ↦ f p.1) P).toReal -
        condEntropyRVSupport (fun p : X × Bool ↦ f p.1) Prod.snd P :=
    toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hf_meas hsnd_meas hpairFY
  have hmax_iff : IsMaximalCompressor P f ↔
      condEntropyRVSupport (fun p : X × Bool ↦ f p.1) Prod.snd P = 0 := by
    rw [isMaximalCompressor_def,
      ← ENNReal.toReal_eq_toReal_iff'
        (mutualInfoRV_ne_top_of_isFinitelySupported hf_meas hfst_meas hpairFX)
        (mutualInfoRV_ne_top_of_isFinitelySupported hf_meas hsnd_meas hpairFY),
      hI_FX, hI_FY]
    constructor
    · intro h; linarith
    · intro h; linarith
  have hdet_X : ∀ x : X, P.fst.real {x} ≠ 0 → P.real {(x, true)} = 0 ∨ P.real {(x, false)} = 0 := by
    have hce := hNoiseless
    rw [isNoiseless_def, condEntropyRVSupport_eq_zero_iff hsnd_meas hfst_meas
      (isFinitelySupported_pair_snd_fst P hP)] at hce
    intro x hx0
    have hx0' : P.real ((Prod.fst : X × Bool → X) ⁻¹' {x}) ≠ 0 := by
      rwa [real_preimage_fst_singleton P]
    obtain ⟨y, hy⟩ := hce x hx0'
    rw [real_preimage_snd_inter_fst, real_preimage_fst_singleton P] at hy
    cases y
    · exact Or.inl (by linarith [real_fst_eq_add_bool P x])
    · exact Or.inr (by linarith [real_fst_eq_add_bool P x])
  have hsnd_sum : ∀ y : Bool, P.snd.real {y} = ∑ x ∈ SX, P.real {(x, y)} := fun y ↦ by
    have hsnd_eq : P.real ((Prod.snd : X × Bool → Bool) ⁻¹' {y}) = P.snd.real {y} := by
      rw [Measure.real, Measure.real, Measure.snd_apply (measurableSet_singleton y)]
    rw [← hsnd_eq, IsFinitelySupported.measureReal_eq_sum hSX _, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases y <;> simp [Set.indicator_apply]
  constructor
  · rintro ⟨hloss, hmax⟩
    have hdetF := (condEntropy_model_snd_eq_zero_iff_const_on_classes hP hSX f).1 (hmax_iff.1 hmax)
    have hfib := (condEntropy_model_eq_zero_iff_fiber_det hP hNoiseless hSX f).1 <| by
      rw [← (isNoiseless_def P).mp hNoiseless]
      exact (isLossless_iff_condEntropyRVSupport_eq_condEntropy hP f).1 hloss
    have hconst_pos : ∃ sPlus : Set.Icc (-1 : ℝ) 1,
        ∀ x ∈ SX, P.real {(x, true)} ≠ 0 → f x = sPlus := by
      by_cases ht : P.snd.real {true} = 0
      · refine ⟨⟨1, by norm_num⟩, fun x hx hxy ↦ False.elim ?_⟩
        rw [hsnd_sum] at ht
        have ht0 : P.real {(x, true)} = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ measureReal_nonneg)).mp ht x hx
        exact hxy ht0
      · exact hdetF true ht
    have hconst_neg : ∃ sMinus : Set.Icc (-1 : ℝ) 1,
        ∀ x ∈ SX, P.real {(x, false)} ≠ 0 → f x = sMinus := by
      by_cases hf : P.snd.real {false} = 0
      · refine ⟨⟨-1, by norm_num⟩, fun x hx hxy ↦ False.elim ?_⟩
        rw [hsnd_sum] at hf
        have hf0 : P.real {(x, false)} = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ measureReal_nonneg)).mp hf x hx
        exact hxy hf0
      · exact hdetF false hf
    obtain ⟨sPlus, hsPlus⟩ := hconst_pos
    obtain ⟨sMinus, hsMinus⟩ := hconst_neg
    have hdisj :
        (∃ x ∈ SX, P.real {(x, true)} ≠ 0) → (∃ x ∈ SX, P.real {(x, false)} ≠ 0) →
          sPlus ≠ sMinus := by
      rintro ⟨x₁, hx₁, ht₁⟩ ⟨x₂, hx₂, hf₂⟩ heq
      have hx₁_pos : P.fst.real {x₁} ≠ 0 := fun h0 ↦
        ht₁ (real_true_eq_zero_of_fst_zero h0)
      have hx₂_pos : P.fst.real {x₂} ≠ 0 := fun h0 ↦
        hf₂ (real_false_eq_zero_of_fst_zero h0)
      have hfx₁ := hsPlus x₁ hx₁ ht₁
      have hfx₂ := hsMinus x₂ hx₂ hf₂
      have hfeq : f x₁ = f x₂ := hfx₁.trans (heq.trans hfx₂.symm)
      have ht₂ : P.real {(x₂, true)} = 0 := by
        rcases hdet_X x₂ hx₂_pos with h | h
        · exact h
        · exact False.elim (hf₂ h)
      have hiff := (hfib x₁ hx₁ hx₁_pos x₂ hx₂ hx₂_pos hfeq).1
      exact ht₁ (hiff.mpr ht₂)
    by_cases hExPos : ∃ x ∈ SX, P.real {(x, true)} ≠ 0
    · by_cases hExNeg : ∃ x ∈ SX, P.real {(x, false)} ≠ 0
      · have hne : sPlus ≠ sMinus := hdisj hExPos hExNeg
        let S : Finset (Set.Icc (-1 : ℝ) 1) := {sPlus, sMinus}
        let v : Set.Icc (-1 : ℝ) 1 → ℝ := fun s ↦ if s = sPlus then 1 else -1
        have hv_inj : ∀ a ∈ S, ∀ b ∈ S, v a = v b → a = b := by
          intro a ha b hb hveq
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · rfl
          · dsimp only [v] at hveq
            rw [ite_eq_left_of_eq_true _ _ (eq_true rfl),
              ite_eq_right_of_eq_false _ _ (eq_false hne.symm)] at hveq
            norm_num at hveq
          · dsimp only [v] at hveq
            rw [ite_eq_right_of_eq_false _ _ (eq_false hne.symm),
              ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hveq
            norm_num at hveq
          · rfl
        obtain ⟨g, hgbij, hgeq⟩ := exists_bijective_extension_of_injOn (S := S) v hv_inj
        refine ⟨g, hgbij, (isMarginMaximizer_iff_pointwise P hP _).2 ⟨?_, ?_⟩⟩
        · intro x hx0
          have hx0r : P.fst.real {x} ≠ 0 := by
            rw [Measure.real]
            exact ENNReal.toReal_ne_zero.mpr ⟨hx0, measure_ne_top _ _⟩
          have hxSX : x ∈ SX := mem_support_of_fst_real_ne_zero hSX hx0r
          rcases hdet_X x hx0r with ht0 | hf0
          · have hf_pos : P.real {(x, false)} ≠ 0 := fun h0 ↦
              hx0r (by rw [real_fst_eq_add_bool, ht0, h0, add_zero])
            rw [hsMinus x hxSX hf_pos, hgeq sMinus (by simp [S])]
            simp [v, hne.symm]
          · have ht_pos : P.real {(x, true)} ≠ 0 := fun h0 ↦
              hx0r (by rw [real_fst_eq_add_bool, h0, hf0, add_zero])
            rw [hsPlus x hxSX ht_pos, hgeq sPlus (by simp [S])]
            simp [v]
        · intro x hx0
          have hxSX : x ∈ SX := mem_support_of_fst_real_ne_zero hSX hx0
          refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
          · have ht_pos : P.real {(x, true)} ≠ 0 := by
              linarith [measureReal_nonneg (μ := P) (s := {(x, false)})]
            rw [hsPlus x hxSX ht_pos, hgeq sPlus (by simp [S])]
            simp [v]
          · have hf_pos : P.real {(x, false)} ≠ 0 := by
              linarith [measureReal_nonneg (μ := P) (s := {(x, true)})]
            rw [hsMinus x hxSX hf_pos, hgeq sMinus (by simp [S])]
            simp [v, hne.symm]
      · push Not at hExNeg
        let S : Finset (Set.Icc (-1 : ℝ) 1) := {sPlus}
        let v : Set.Icc (-1 : ℝ) 1 → ℝ := fun _ ↦ 1
        have hv_inj : ∀ a ∈ S, ∀ b ∈ S, v a = v b → a = b := by
          intro a ha b hb _
          simp only [S, Finset.mem_singleton] at ha hb
          exact ha.trans hb.symm
        obtain ⟨g, hgbij, hgeq⟩ := exists_bijective_extension_of_injOn (S := S) v hv_inj
        refine ⟨g, hgbij, (isMarginMaximizer_iff_pointwise P hP _).2 ⟨?_, ?_⟩⟩
        · intro x hx0
          have hx0r : P.fst.real {x} ≠ 0 := by
            rw [Measure.real]
            exact ENNReal.toReal_ne_zero.mpr ⟨hx0, measure_ne_top _ _⟩
          have hxSX : x ∈ SX := mem_support_of_fst_real_ne_zero hSX hx0r
          have hf0 : P.real {(x, false)} = 0 := hExNeg x hxSX
          have ht_pos : P.real {(x, true)} ≠ 0 := fun h0 ↦
            hx0r (by rw [real_fst_eq_add_bool, h0, hf0, add_zero])
          rw [hsPlus x hxSX ht_pos, hgeq sPlus (Finset.mem_singleton_self sPlus)]
          norm_num [v]
        · intro x hx0
          have hxSX : x ∈ SX := mem_support_of_fst_real_ne_zero hSX hx0
          refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
          · have ht_pos : P.real {(x, true)} ≠ 0 := by
              linarith [measureReal_nonneg (μ := P) (s := {(x, false)})]
            rw [hsPlus x hxSX ht_pos, hgeq sPlus (Finset.mem_singleton_self sPlus)]
          · exfalso; linarith [hExNeg x hxSX, measureReal_nonneg (μ := P) (s := {(x, true)})]
    · push Not at hExPos
      let S : Finset (Set.Icc (-1 : ℝ) 1) := {sMinus}
      let v : Set.Icc (-1 : ℝ) 1 → ℝ := fun _ ↦ -1
      have hv_inj : ∀ a ∈ S, ∀ b ∈ S, v a = v b → a = b := by
        intro a ha b hb _
        simp only [S, Finset.mem_singleton] at ha hb
        exact ha.trans hb.symm
      obtain ⟨g, hgbij, hgeq⟩ := exists_bijective_extension_of_injOn (S := S) v hv_inj
      refine ⟨g, hgbij, (isMarginMaximizer_iff_pointwise P hP _).2 ⟨?_, ?_⟩⟩
      · intro x hx0
        have hx0r : P.fst.real {x} ≠ 0 := by
          rw [Measure.real]
          exact ENNReal.toReal_ne_zero.mpr ⟨hx0, measure_ne_top _ _⟩
        have hxSX : x ∈ SX := mem_support_of_fst_real_ne_zero hSX hx0r
        have ht0 : P.real {(x, true)} = 0 := hExPos x hxSX
        have hf_pos : P.real {(x, false)} ≠ 0 := fun h0 ↦
          hx0r (by rw [real_fst_eq_add_bool, ht0, h0, add_zero])
        rw [hsMinus x hxSX hf_pos, hgeq sMinus (Finset.mem_singleton_self sMinus)]
        norm_num [v]
      · intro x hx0
        have hxSX : x ∈ SX := mem_support_of_fst_real_ne_zero hSX hx0
        refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
        · exfalso; linarith [hExPos x hxSX, measureReal_nonneg (μ := P) (s := {(x, false)})]
        · have hf_pos : P.real {(x, false)} ≠ 0 := by
            linarith [measureReal_nonneg (μ := P) (s := {(x, true)})]
          rw [hsMinus x hxSX hf_pos, hgeq sMinus (Finset.mem_singleton_self sMinus)]
  · rintro ⟨g, hgbij, hmax⟩
    have hpt := ((isMarginMaximizer_iff_pointwise P hP (fun x ↦ g (f x))).1 hmax).2
    have hrisk0 : risk P (fun x ↦ g (f x)) = 0 := by
      refine (risk_eq_zero_iff_fiber_det hP (fun x ↦ g (f x))).2 fun x hx0 ↦ ?_
      rcases hdet_X x hx0 with ht0 | hf0
      · have hf_pos : 0 < P.real {(x, false)} := by
          have : 0 ≤ P.real {(x, false)} := measureReal_nonneg
          have hne : P.real {(x, false)} ≠ 0 := fun h0 ↦
            hx0 (by rw [real_fst_eq_add_bool, ht0, h0, add_zero])
          exact lt_of_le_of_ne this (Ne.symm hne)
        have hg_eq : g (f x) = -1 := (hpt x hx0).2 (by linarith)
        have hsign : Real.sign (g (f x)) = -1 := by rw [hg_eq]; exact Real.sign_of_neg (by norm_num)
        refine ⟨fun h1 ↦ False.elim (by linarith [hsign, h1]),
          fun _ ↦ by rw [real_fst_eq_add_bool, ht0, zero_add], by rw [hsign]; norm_num⟩
      · have ht_pos : 0 < P.real {(x, true)} := by
          have : 0 ≤ P.real {(x, true)} := measureReal_nonneg
          have hne : P.real {(x, true)} ≠ 0 := fun h0 ↦
            hx0 (by rw [real_fst_eq_add_bool, h0, hf0, add_zero])
          exact lt_of_le_of_ne this (Ne.symm hne)
        have hg_eq : g (f x) = 1 := (hpt x hx0).1 (by linarith)
        have hsign : Real.sign (g (f x)) = 1 := by rw [hg_eq, Real.sign_one]
        refine ⟨fun _ ↦ by rw [real_fst_eq_add_bool, hf0, add_zero],
          fun hm1 ↦ False.elim (by linarith [hsign, hm1]), by rw [hsign]; norm_num⟩
    have hloss : IsLossless P f := (isLossless_iff_exists_bijective_risk_eq P hP hNoiseless f).2
      ⟨g, hgbij, hrisk0.trans ((isNoiseless_iff_risk_eq_zero P hP).1 hNoiseless).symm⟩
    have hmax_comp : IsMaximalCompressor P f := by
      rw [hmax_iff, condEntropy_model_snd_eq_zero_iff_const_on_classes hP hSX f]
      let e : Set.Icc (-1 : ℝ) 1 ≃ ℝ := Equiv.ofBijective g hgbij
      have hginv : ∀ a b : Set.Icc (-1 : ℝ) 1, g a = g b → a = b := hgbij.injective
      intro y hy
      cases y
      · refine ⟨e.symm (-1), fun x _ hxy ↦ hginv (f x) (e.symm (-1)) ?_⟩
        have hx0 : P.fst.real {x} ≠ 0 := fun h0 ↦
          hxy (real_false_eq_zero_of_fst_zero h0)
        have ht0 : P.real {(x, true)} = 0 := by
          rcases hdet_X x hx0 with h | h
          · exact h
          · exact False.elim (hxy h)
        have hlt : P.real {(x, true)} < P.real {(x, false)} :=
          lt_of_eq_of_lt ht0 (lt_of_le_of_ne measureReal_nonneg (Ne.symm hxy))
        have hg_eq : g (f x) = -1 := (hpt x hx0).2 hlt
        have he_eq : g (e.symm (-1)) = -1 := Equiv.apply_symm_apply e (-1)
        exact hg_eq.trans he_eq.symm
      · refine ⟨e.symm 1, fun x _ hxy ↦ hginv (f x) (e.symm 1) ?_⟩
        have hx0 : P.fst.real {x} ≠ 0 := fun h0 ↦
          hxy (real_true_eq_zero_of_fst_zero h0)
        have hf0 : P.real {(x, false)} = 0 := by
          rcases hdet_X x hx0 with h | h
          · exact False.elim (hxy h)
          · exact h
        have hlt : P.real {(x, false)} < P.real {(x, true)} :=
          lt_of_eq_of_lt hf0 (lt_of_le_of_ne measureReal_nonneg (Ne.symm hxy))
        have hg_eq : g (f x) = 1 := (hpt x hx0).1 hlt
        have he_eq : g (e.symm 1) = 1 := Equiv.apply_symm_apply e 1
        exact hg_eq.trans he_eq.symm
    exact ⟨hloss, hmax_comp⟩

/-- Empirical-measure specialization of `isLMC_iff_exists_bijective_isMarginMaximizer`. -/
theorem isLMC_empiricalDist_iff_exists_bijective_isMarginMaximizer {n : ℕ} [NeZero n]
    (S : Fin n → X × Bool) (hNoiseless : IsNoiseless (empiricalDist S))
    (f : X → Set.Icc (-1 : ℝ) 1) :
    IsLMC (empiricalDist S) f ↔
      ∃ g : Set.Icc (-1 : ℝ) 1 → ℝ, Function.Bijective g ∧
        IsMarginMaximizer (empiricalDist S) (fun x ↦ g (f x)) :=
  isLMC_iff_exists_bijective_isMarginMaximizer (empiricalDist S)
    (isFinitelySupported_empiricalDist S) hNoiseless f

end LMCAndMarginMaximization

end Papers.arxiv_2001_10318
