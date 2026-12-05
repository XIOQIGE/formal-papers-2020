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

public import Papers.arxiv_2001_10318.NoisyAnalysis

/-!
# Information-Theoretic Regime Bounds, Risk-Minimizer Corollaries, and Minimal Compression

Formalizes the information-theoretic identities and inequalities of Sections 2.2, 3.1, and 3.3,
arbitrary risk-minimizer formulations of the noiseless characterizations, the noiseless and noisy
comparison claims of Table 2 (`tab:noisy_vs_noiseless`), and the complete regime inequalities of
Table 1 (`tab:FXY_Table`) in Nikolaou, Reeve, and Brown, *Margin Maximization as Lossless Maximal
Compression* (`arXiv:2001.10318v1`).

## Main declarations

- `Papers.arxiv_2001_10318.condEntropyRVSupport_eq_zero_iff_mutualInfoRV_eq`:
  $H_P(B \mid A) = 0 \leftrightarrow I_P(A; B) = H_P(B)$, together with $H_P(B) \le H_P(A)$.
- `Papers.arxiv_2001_10318.mutualInfoRV_comp_injective`: invariance $I_P(G(A); B) = I_P(A; B)$
  under any injective transformation $G$.
- `Papers.arxiv_2001_10318.not_isNoiseless_iff_condEntropy_pos`,
  `Papers.arxiv_2001_10318.not_isLossless_iff_lt`,
  `Papers.arxiv_2001_10318.not_isMaximalCompressor_iff_lt`: strict-inequality characterizations
  of noisy distributions, lossy models, and undercompressed models.
- `Papers.arxiv_2001_10318.IsRiskMinimizer.risk_eq_bayesRiskMinimizer`,
  `Papers.arxiv_2001_10318.isNoiseless_iff_risk_eq_zero_of_isRiskMinimizer`,
  `Papers.arxiv_2001_10318.isLossless_iff_exists_bijective_risk_eq_of_isRiskMinimizer`:
  characterizations stated for an arbitrary risk minimizer $f^*_P$.
- `Papers.arxiv_2001_10318.isLossless_of_isRiskMinimizer_of_isNoiseless`,
  `Papers.arxiv_2001_10318.isLMC_of_isMarginMaximizer_of_isNoiseless`: noiseless Table 2
  implications that every risk minimizer is lossless and every margin maximizer is an LMC.
- `Papers.arxiv_2001_10318.not_isLossless_of_isMarginMaximizer_coe_pos`,
  `Papers.arxiv_2001_10318.not_isLossless_of_isMarginMaximizer_coe_neg`,
  `Papers.arxiv_2001_10318.exists_isRiskMinimizer_not_isLossless_of_pos_condProbTrue`,
  `Papers.arxiv_2001_10318.not_isLMC_of_not_isNoiseless_of_mutualInfo_ne_zero`,
  `Papers.arxiv_2001_10318.mutualInfoRV_model_fst_le_of_isLossless_of_condProbTrue_inj`,
  `Papers.arxiv_2001_10318.exists_isRiskMinimizer_isLossless_and_minimal_mutualInfo`:
  noisy-regime properties of margin maximizers, risk minimizers, non-existence of LMCs when
  $I_P(X; Y) > 0$, and minimal $I_P(F; X)$ among lossless models via injective encodings of
  $x \mapsto \mathbb{P}(Y = +1 \mid X = x)$.
- `Papers.arxiv_2001_10318.mutualInfoRV_model_snd_le`,
  `Papers.arxiv_2001_10318.mutualInfoRV_fst_snd_le_shannonEntropyRV_snd`,
  `Papers.arxiv_2001_10318.mutualInfoRV_fst_snd_eq_shannonEntropyRV_snd_iff`,
  `Papers.arxiv_2001_10318.mutualInfoRV_model_snd_le_mutualInfoRV_model_fst`,
  `Papers.arxiv_2001_10318.mutualInfoRV_model_fst_eq_shannonEntropyRV_model`,
  `Papers.arxiv_2001_10318.mutualInfoRV_model_fst_lt_mutualInfoRV_fst_snd_of_lossy_max`,
  `Papers.arxiv_2001_10318.mutualInfoRV_chain_of_noiseless_lossless_undercompressed`,
  `Papers.arxiv_2001_10318.mutualInfoRV_chain_of_noiseless_isLMC`,
  `Papers.arxiv_2001_10318.mutualInfoRV_chain_of_noisy_lossless_undercompressed`:
  universal and regime-specific information-theoretic chains.

## Source correspondence

- Section 2.2 (`L182`): `condEntropyRVSupport_eq_zero_iff_mutualInfoRV_eq`,
  `shannonEntropyRV_le_of_condEntropyRVSupport_eq_zero`, `mutualInfoRV_comp_injective`.
- Section 3.1 (`def:noiselessness` `L241`, `noiselessIFFZeroRiskLemma` `L254–256`,
  `def:losslessness` `L267`, `losslessIFFARiskMinimiserUpToInvertibleTransformationLemma`
  `L274–276`, `def:max_comp` `L303`, `L234`) & Table 1 (`tab:FXY_Table`, `L337–367`):
  strict-inequality negations, arbitrary risk-minimizer lemmas, and Table 1 chains.
- Section 3.3 (`L421–450`) & Table 2 (`tab:noisy_vs_noiseless`, `L453–463`):
  `isLossless_of_isRiskMinimizer_of_isNoiseless`, `isLMC_of_isMarginMaximizer_of_isNoiseless`,
  `not_isLMC_of_not_isNoiseless_of_mutualInfo_ne_zero`,
  `mutualInfoRV_model_fst_le_of_isLossless_of_condProbTrue_inj`,
  `exists_isRiskMinimizer_isLossless_and_minimal_mutualInfo`.

## Formalization Notes

See `README.md#formalization-notes` and `TableErrata.lean` for counterexamples to unqualified
claims in Section 3.3 and Tables 1–2.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2001_10318

section InformationIdentities

variable {Ω A B C : Type*} [MeasurableSpace Ω]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]
  [MeasurableSpace C] [MeasurableSingletonClass C]

/-- For finitely supported random variables `U` and `V`, conditional entropy $H_P(V \mid U)$
vanishes if and only if $I_P(U; V) = H_P(V)$. -/
theorem condEntropyRVSupport_eq_zero_iff_mutualInfoRV_eq (P : Measure Ω) [IsProbabilityMeasure P]
    {U : Ω → A} {V : Ω → B} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hUV : IsFinitelySupported (P.map fun ω ↦ (U ω, V ω))) :
    condEntropyRVSupport V U P = 0 ↔ mutualInfoRV U V P = shannonEntropyRV V P := by
  have hVU : IsFinitelySupported (P.map fun ω ↦ (V ω, U ω)) := by
    have hswap : (P.map fun ω ↦ (V ω, U ω)) = (P.map fun ω ↦ (U ω, V ω)).map Prod.swap := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hU.prodMk hV)]
      rfl
    rw [hswap]
    exact hUV.map Prod.swap
  have hV_supp : IsFinitelySupported (P.map V) := by
    rw [← Measure.snd_map_prodMk₀ hU hV]
    exact hUV.snd
  have hneI : mutualInfoRV U V P ≠ ⊤ := mutualInfoRV_ne_top_of_isFinitelySupported hU hV hUV
  have hneH : shannonEntropyRV V P ≠ ⊤ := shannonEntropyRV_ne_top_of_isFinitelySupported hV hV_supp
  rw [← ENNReal.toReal_eq_toReal_iff' hneI hneH, mutualInfoRV_comm hU hV,
    toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hV hU hVU]
  constructor <;> intro h <;> linarith

/-- Whenever $H_P(V \mid U) = 0$ for finitely supported random variables, $H_P(V) \le H_P(U)$. -/
theorem shannonEntropyRV_le_of_condEntropyRVSupport_eq_zero (P : Measure Ω) [IsProbabilityMeasure P]
    {U : Ω → A} {V : Ω → B} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hUV : IsFinitelySupported (P.map fun ω ↦ (U ω, V ω)))
    (hzero : condEntropyRVSupport V U P = 0) :
    shannonEntropyRV V P ≤ shannonEntropyRV U P := by
  have hU_supp : IsFinitelySupported (P.map U) := by
    rw [← Measure.fst_map_prodMk₀ hU hV]
    exact hUV.fst
  have hV_supp : IsFinitelySupported (P.map V) := by
    rw [← Measure.snd_map_prodMk₀ hU hV]
    exact hUV.snd
  have heq := (condEntropyRVSupport_eq_zero_iff_mutualInfoRV_eq P hU hV hUV).1 hzero
  rw [← heq]
  have hneI : mutualInfoRV U V P ≠ ⊤ := mutualInfoRV_ne_top_of_isFinitelySupported hU hV hUV
  have hneU : shannonEntropyRV U P ≠ ⊤ := shannonEntropyRV_ne_top_of_isFinitelySupported hU hU_supp
  rw [← ENNReal.toReal_le_toReal hneI hneU,
    toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hU hV hUV]
  exact sub_le_self _ (condEntropyRVSupport_nonneg hU hV hUV)

/-- Mutual information is invariant under any injective transformation of either variable:
$I_P(G(U); V) = I_P(U; V)$. -/
theorem mutualInfoRV_comp_injective (P : Measure Ω) [IsProbabilityMeasure P]
    {U : Ω → A} {V : Ω → B} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hUV : IsFinitelySupported (P.map fun ω ↦ (U ω, V ω)))
    {G : A → C} (hG : Function.Injective G) :
    mutualInfoRV (G ∘ U) V P = mutualInfoRV U V P := by
  classical
  refine le_antisymm (mutualInfoRV_comp_le_of_isFinitelySupported hU hV hUV G) ?_
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  let a₀ : A := U ω₀
  let GInv : C → A := fun c ↦ if h : ∃ a : A, G a = c then Classical.choose h else a₀
  have hleft : ∀ a : A, GInv (G a) = a := fun a ↦ by
    have hex : ∃ x : A, G x = G a := ⟨a, rfl⟩
    dsimp only [GInv]
    rw [dite_eq_left hex]
    exact hG (Classical.choose_spec hex)
  have hcomp : GInv ∘ (G ∘ U) = U := funext fun ω ↦ hleft (U ω)
  have hU_supp : IsFinitelySupported (P.map U) := by
    rw [← Measure.fst_map_prodMk₀ hU hV]
    exact hUV.fst
  have hGU_meas : AEMeasurable (G ∘ U) P := (hU_supp.aemeasurable G).comp_aemeasurable hU
  have hGUV : IsFinitelySupported (P.map fun ω ↦ ((G ∘ U) ω, V ω)) := by
    have hmap : (P.map fun ω ↦ ((G ∘ U) ω, V ω)) =
        (P.map fun ω ↦ (U ω, V ω)).map (Prod.map G id) := by
      rw [AEMeasurable.map_map_of_aemeasurable (hUV.aemeasurable (Prod.map G id))
        (hU.prodMk hV)]
      rfl
    rw [hmap]
    exact hUV.map (Prod.map G id)
  have hle := mutualInfoRV_comp_le_of_isFinitelySupported hGU_meas hV hGUV GInv
  rwa [hcomp] at hle

end InformationIdentities

section GeneralTableInequalities

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

private lemma aemeas_fst_ib (P : Measure (X × Bool)) (hP : IsFinitelySupported P) :
    AEMeasurable (Prod.fst : X × Bool → X) P :=
  hP.aemeasurable Prod.fst

private lemma aemeas_snd_ib (P : Measure (X × Bool)) (hP : IsFinitelySupported P) :
    AEMeasurable (Prod.snd : X × Bool → Bool) P :=
  hP.aemeasurable Prod.snd

private lemma aemeas_model_ib (P : Measure (X × Bool)) (hP : IsFinitelySupported P)
    (f : X → Set.Icc (-1 : ℝ) 1) :
    AEMeasurable (fun p : X × Bool ↦ f p.1) P :=
  hP.aemeasurable (fun p ↦ f p.1)

omit [MeasurableSingletonClass X] in
private lemma supp_fst_snd_ib (P : Measure (X × Bool)) (hP : IsFinitelySupported P) :
    IsFinitelySupported (P.map fun p : X × Bool ↦ (p.1, p.2)) := by
  simpa using hP

private lemma supp_snd_fst_ib (P : Measure (X × Bool)) (hP : IsFinitelySupported P) :
    IsFinitelySupported (P.map fun p : X × Bool ↦ (p.2, p.1)) :=
  hP.map Prod.swap

private lemma supp_model_snd_ib (P : Measure (X × Bool)) (hP : IsFinitelySupported P)
    (f : X → Set.Icc (-1 : ℝ) 1) :
    IsFinitelySupported (P.map fun p : X × Bool ↦ (f p.1, p.2)) :=
  hP.map (fun p : X × Bool ↦ (f p.1, p.2))

private lemma supp_model_fst_ib (P : Measure (X × Bool)) (hP : IsFinitelySupported P)
    (f : X → Set.Icc (-1 : ℝ) 1) :
    IsFinitelySupported (P.map fun p : X × Bool ↦ (f p.1, p.1)) :=
  hP.map (fun p : X × Bool ↦ (f p.1, p.1))

/-- Data-processing inequality $I_P(f(X); Y) \le I_P(X; Y)$ for any model
`f : X → Set.Icc (-1 : ℝ) 1`. -/
theorem mutualInfoRV_model_snd_le (P : Measure (X × Bool)) [IsProbabilityMeasure P]
    (hP : IsFinitelySupported P) (f : X → Set.Icc (-1 : ℝ) 1) :
    mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P ≤
      mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P :=
  mutualInfoRV_comp_le_of_isFinitelySupported (aemeas_fst_ib P hP) (aemeas_snd_ib P hP)
    (supp_fst_snd_ib P hP) f

/-- Mutual information is bounded by target entropy: $I_P(X; Y) \le H_P(Y)$. -/
theorem mutualInfoRV_fst_snd_le_shannonEntropyRV_snd (P : Measure (X × Bool))
    [IsProbabilityMeasure P] (hP : IsFinitelySupported P) :
    mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P ≤
      shannonEntropyRV (Prod.snd : X × Bool → Bool) P := by
  have hfst := aemeas_fst_ib P hP
  have hsnd := aemeas_snd_ib P hP
  have hneI : mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P ≠ ⊤ :=
    mutualInfoRV_ne_top_of_isFinitelySupported hfst hsnd (supp_fst_snd_ib P hP)
  have hneH : shannonEntropyRV (Prod.snd : X × Bool → Bool) P ≠ ⊤ :=
    shannonEntropyRV_ne_top_of_isFinitelySupported hsnd hP.snd
  rw [← ENNReal.toReal_le_toReal hneI hneH, mutualInfoRV_comm hfst hsnd,
    toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hsnd hfst (supp_snd_fst_ib P hP)]
  exact sub_le_self _ (condEntropyRVSupport_nonneg hsnd hfst (supp_snd_fst_ib P hP))

/-- Equality $I_P(X; Y) = H_P(Y)$ holds if and only if `P` is noiseless ($H_P(Y \mid X) = 0$). -/
theorem mutualInfoRV_fst_snd_eq_shannonEntropyRV_snd_iff (P : Measure (X × Bool))
    [IsProbabilityMeasure P] (hP : IsFinitelySupported P) :
    mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P =
        shannonEntropyRV (Prod.snd : X × Bool → Bool) P ↔ IsNoiseless P := by
  have hfst := aemeas_fst_ib P hP
  have hsnd := aemeas_snd_ib P hP
  have hneI : mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P ≠ ⊤ :=
    mutualInfoRV_ne_top_of_isFinitelySupported hfst hsnd (supp_fst_snd_ib P hP)
  have hneH : shannonEntropyRV (Prod.snd : X × Bool → Bool) P ≠ ⊤ :=
    shannonEntropyRV_ne_top_of_isFinitelySupported hsnd hP.snd
  rw [← ENNReal.toReal_eq_toReal_iff' hneI hneH, mutualInfoRV_comm hfst hsnd,
    toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hsnd hfst (supp_snd_fst_ib P hP),
    isNoiseless_def]
  constructor <;> intro h <;> linarith

/-- Deterministic function inequality $I_P(f(X); Y) \le I_P(f(X); X)$. -/
theorem mutualInfoRV_model_snd_le_mutualInfoRV_model_fst (P : Measure (X × Bool))
    [IsProbabilityMeasure P] (hP : IsFinitelySupported P) (f : X → Set.Icc (-1 : ℝ) 1) :
    mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P ≤
      mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.fst P := by
  have hf := aemeas_model_ib P hP f
  have hfst := aemeas_fst_ib P hP
  have hsnd := aemeas_snd_ib P hP
  have hneFX : mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.fst P ≠ ⊤ :=
    mutualInfoRV_ne_top_of_isFinitelySupported hf hfst (supp_model_fst_ib P hP f)
  have hneFY : mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P ≠ ⊤ :=
    mutualInfoRV_ne_top_of_isFinitelySupported hf hsnd (supp_model_snd_ib P hP f)
  rw [← ENNReal.toReal_le_toReal hneFY hneFX,
    toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hf hfst (supp_model_fst_ib P hP f),
    toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hf hsnd (supp_model_snd_ib P hP f),
    show (fun p : X × Bool ↦ f p.1) = f ∘ Prod.fst from rfl,
    condEntropyRVSupport_comp_self f hfst hP.fst, sub_zero]
  exact sub_le_self _ (condEntropyRVSupport_nonneg hf hsnd (supp_model_snd_ib P hP f))

/-- Since $F = f(X)$ is a deterministic function of $X$, $I_P(f(X); X) = H_P(f(X)) \le H_P(X)$. -/
theorem mutualInfoRV_model_fst_eq_shannonEntropyRV_model (P : Measure (X × Bool))
    [IsProbabilityMeasure P] (hP : IsFinitelySupported P) (f : X → Set.Icc (-1 : ℝ) 1) :
    mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.fst P =
      shannonEntropyRV (fun p : X × Bool ↦ f p.1) P ∧
    shannonEntropyRV (fun p : X × Bool ↦ f p.1) P ≤
      shannonEntropyRV (Prod.fst : X × Bool → X) P := by
  have hf := aemeas_model_ib P hP f
  have hfst := aemeas_fst_ib P hP
  have hneFX : mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.fst P ≠ ⊤ :=
    mutualInfoRV_ne_top_of_isFinitelySupported hf hfst (supp_model_fst_ib P hP f)
  have hneHF : shannonEntropyRV (fun p : X × Bool ↦ f p.1) P ≠ ⊤ :=
    shannonEntropyRV_ne_top_of_isFinitelySupported hf (hP.map (fun p ↦ f p.1))
  refine ⟨?_, ?_⟩
  · rw [← ENNReal.toReal_eq_toReal_iff' hneFX hneHF,
      toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hf hfst (supp_model_fst_ib P hP f),
      show (fun p : X × Bool ↦ f p.1) = f ∘ Prod.fst from rfl,
      condEntropyRVSupport_comp_self f hfst hP.fst, sub_zero]
  · exact shannonEntropyRV_comp_le_of_isFinitelySupported hfst hP.fst f

/-- A finitely supported probability distribution `P` is noisy (`¬ IsNoiseless P`) if and only if
$H_P(Y \mid X) > 0$, equivalently $I_P(X; Y) < H_P(Y)$. -/
theorem not_isNoiseless_iff_condEntropy_pos (P : Measure (X × Bool)) [IsProbabilityMeasure P]
    (hP : IsFinitelySupported P) :
    ¬ IsNoiseless P ↔
      0 < condEntropyRVSupport (Prod.snd : X × Bool → Bool) Prod.fst P := by
  rw [isNoiseless_def]
  have hnn := condEntropyRVSupport_nonneg (aemeas_snd_ib P hP) (aemeas_fst_ib P hP)
    (supp_snd_fst_ib P hP)
  exact ⟨fun hne ↦ lt_of_le_of_ne hnn (Ne.symm hne), fun hpos ↦ hpos.ne'⟩

/-- A finitely supported probability distribution `P` is noisy (`¬ IsNoiseless P`) if and only if
$I_P(X; Y) < H_P(Y)$. -/
theorem not_isNoiseless_iff_mutualInfoRV_lt (P : Measure (X × Bool)) [IsProbabilityMeasure P]
    (hP : IsFinitelySupported P) :
    ¬ IsNoiseless P ↔
      mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P <
        shannonEntropyRV (Prod.snd : X × Bool → Bool) P := by
  rw [← mutualInfoRV_fst_snd_eq_shannonEntropyRV_snd_iff P hP]
  have hle := mutualInfoRV_fst_snd_le_shannonEntropyRV_snd P hP
  exact ⟨fun hne ↦ lt_of_le_of_ne hle hne, fun hlt ↦ hlt.ne⟩

/-- A model `f` on a finitely supported probability distribution `P` is lossy (`¬ IsLossless P f`)
if and only if $I_P(f(X); Y) < I_P(X; Y)$. -/
theorem not_isLossless_iff_lt (P : Measure (X × Bool)) [IsProbabilityMeasure P]
    (hP : IsFinitelySupported P) (f : X → Set.Icc (-1 : ℝ) 1) :
    ¬ IsLossless P f ↔
      mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P <
        mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P := by
  rw [isLossless_def]
  have hle := mutualInfoRV_model_snd_le P hP f
  exact ⟨fun hne ↦ lt_of_le_of_ne hle hne, fun hlt ↦ hlt.ne⟩

/-- A model `f` on a finitely supported probability distribution `P` is undercompressed
(`¬ IsMaximalCompressor P f`) if and only if $I_P(f(X); Y) < I_P(f(X); X)$. -/
theorem not_isMaximalCompressor_iff_lt (P : Measure (X × Bool)) [IsProbabilityMeasure P]
    (hP : IsFinitelySupported P) (f : X → Set.Icc (-1 : ℝ) 1) :
    ¬ IsMaximalCompressor P f ↔
      mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P <
        mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.fst P := by
  rw [isMaximalCompressor_def, eq_comm]
  have hle := mutualInfoRV_model_snd_le_mutualInfoRV_model_fst P hP f
  exact ⟨fun hne ↦ lt_of_le_of_ne hle hne, fun hlt ↦ hlt.ne⟩

/-- If a model `f` on a finitely supported probability distribution `P` is both lossy
(`¬ IsLossless P f`) and a maximal compressor (`IsMaximalCompressor P f`), then
$I_P(f(X); X) = I_P(f(X); Y) < I_P(X; Y)$. -/
theorem mutualInfoRV_model_fst_lt_mutualInfoRV_fst_snd_of_lossy_max
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] (hP : IsFinitelySupported P)
    {f : X → Set.Icc (-1 : ℝ) 1} (hLossy : ¬ IsLossless P f)
    (hMax : IsMaximalCompressor P f) :
    mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.fst P =
        mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P ∧
      mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P <
        mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P :=
  ⟨(isMaximalCompressor_def P f).1 hMax, (not_isLossless_iff_lt P hP f).1 hLossy⟩

/-- For a lossless, undercompressed model `f` on a noiseless finitely supported probability
distribution `P`, $I_P(f(X); Y) = I_P(X; Y) = H_P(Y) < I_P(f(X); X) = H_P(f(X)) \le H_P(X)$. -/
theorem mutualInfoRV_chain_of_noiseless_lossless_undercompressed
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] (hP : IsFinitelySupported P)
    (hNoiseless : IsNoiseless P) {f : X → Set.Icc (-1 : ℝ) 1} (hLossless : IsLossless P f)
    (hUnder : ¬ IsMaximalCompressor P f) :
    mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P =
        mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P ∧
      mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P =
        shannonEntropyRV (Prod.snd : X × Bool → Bool) P ∧
      shannonEntropyRV (Prod.snd : X × Bool → Bool) P <
        mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.fst P ∧
      mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.fst P =
        shannonEntropyRV (fun p : X × Bool ↦ f p.1) P ∧
      shannonEntropyRV (fun p : X × Bool ↦ f p.1) P ≤
        shannonEntropyRV (Prod.fst : X × Bool → X) P := by
  have h1 : mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P =
      mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P := (isLossless_def P f).1 hLossless
  have h2 := (mutualInfoRV_fst_snd_eq_shannonEntropyRV_snd_iff P hP).2 hNoiseless
  have hlt := (not_isMaximalCompressor_iff_lt P hP f).1 hUnder
  rw [h1, h2] at hlt
  have h45 := mutualInfoRV_model_fst_eq_shannonEntropyRV_model P hP f
  exact ⟨h1, h2, hlt, h45.1, h45.2⟩

/-- For a lossless maximal compressor `f` on a noiseless finitely supported probability
distribution `P`, $I_P(f(X); Y) = I_P(X; Y) = H_P(Y) = I_P(f(X); X) = H_P(f(X)) \le H_P(X)$. -/
theorem mutualInfoRV_chain_of_noiseless_isLMC
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] (hP : IsFinitelySupported P)
    (hNoiseless : IsNoiseless P) {f : X → Set.Icc (-1 : ℝ) 1} (hLMC : IsLMC P f) :
    mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P =
        mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P ∧
      mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P =
        shannonEntropyRV (Prod.snd : X × Bool → Bool) P ∧
      shannonEntropyRV (Prod.snd : X × Bool → Bool) P =
        mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.fst P ∧
      mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.fst P =
        shannonEntropyRV (fun p : X × Bool ↦ f p.1) P ∧
      shannonEntropyRV (fun p : X × Bool ↦ f p.1) P ≤
        shannonEntropyRV (Prod.fst : X × Bool → X) P := by
  have h1 : mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P =
      mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P := (isLossless_def P f).1 hLMC.1
  have h2 := (mutualInfoRV_fst_snd_eq_shannonEntropyRV_snd_iff P hP).2 hNoiseless
  have hmax := (isMaximalCompressor_def P f).1 hLMC.2
  have h45 := mutualInfoRV_model_fst_eq_shannonEntropyRV_model P hP f
  exact ⟨h1, h2, h2.symm.trans (h1.symm.trans hmax.symm), h45.1, h45.2⟩

/-- For a lossless, undercompressed model `f` on a noisy finitely supported probability
distribution `P`, $I_P(f(X); Y) = I_P(X; Y) < H_P(Y)$ and
$I_P(X; Y) < I_P(f(X); X) = H_P(f(X)) \le H_P(X)$. -/
theorem mutualInfoRV_chain_of_noisy_lossless_undercompressed
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] (hP : IsFinitelySupported P)
    (hNoisy : ¬ IsNoiseless P) {f : X → Set.Icc (-1 : ℝ) 1} (hLossless : IsLossless P f)
    (hUnder : ¬ IsMaximalCompressor P f) :
    mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P =
        mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P ∧
      mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P <
        shannonEntropyRV (Prod.snd : X × Bool → Bool) P ∧
      mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P <
        mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.fst P ∧
      mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.fst P =
        shannonEntropyRV (fun p : X × Bool ↦ f p.1) P ∧
      shannonEntropyRV (fun p : X × Bool ↦ f p.1) P ≤
        shannonEntropyRV (Prod.fst : X × Bool → X) P := by
  have h1 : mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P =
      mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P := (isLossless_def P f).1 hLossless
  have h2 := (not_isNoiseless_iff_mutualInfoRV_lt P hP).1 hNoisy
  have hlt := (not_isMaximalCompressor_iff_lt P hP f).1 hUnder
  rw [h1] at hlt
  have h45 := mutualInfoRV_model_fst_eq_shannonEntropyRV_model P hP f
  exact ⟨h1, h2, hlt, h45.1, h45.2⟩

end GeneralTableInequalities

section RiskMinimizerAndTable2Analysis

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Every risk minimizer `fStar` on a finitely supported finite measure `P` has the same risk as
`bayesRiskMinimizer P`. -/
theorem IsRiskMinimizer.risk_eq_bayesRiskMinimizer {P : Measure (X × Bool)} [IsFiniteMeasure P]
    (hP : IsFinitelySupported P) {fStar : X → Set.Icc (-1 : ℝ) 1}
    (hfStar : IsRiskMinimizer P fStar) :
    risk P (fun x ↦ (fStar x : ℝ)) = risk P (fun x ↦ (bayesRiskMinimizer P x : ℝ)) :=
  le_antisymm (hfStar (bayesRiskMinimizer P)) (isRiskMinimizer_bayesRiskMinimizer P hP fStar)

/-- For any risk minimizer `fStar` of a finitely supported probability distribution `P`, `P` is
noiseless if and only if `risk P fStar = 0`. -/
theorem isNoiseless_iff_risk_eq_zero_of_isRiskMinimizer (P : Measure (X × Bool))
    [IsProbabilityMeasure P] (hP : IsFinitelySupported P) {fStar : X → Set.Icc (-1 : ℝ) 1}
    (hfStar : IsRiskMinimizer P fStar) :
    IsNoiseless P ↔ risk P (fun x ↦ (fStar x : ℝ)) = 0 := by
  rw [hfStar.risk_eq_bayesRiskMinimizer hP]
  exact isNoiseless_iff_risk_eq_zero P hP

/-- For any risk minimizer `fStar` of a noiseless finitely supported probability distribution `P`,
a model `f` is lossless if and only if `g ∘ f` achieves the minimal risk `risk P fStar` for some
bijection `g : Set.Icc (-1 : ℝ) 1 → ℝ`. -/
theorem isLossless_iff_exists_bijective_risk_eq_of_isRiskMinimizer (P : Measure (X × Bool))
    [IsProbabilityMeasure P] (hP : IsFinitelySupported P) (hNoiseless : IsNoiseless P)
    {fStar : X → Set.Icc (-1 : ℝ) 1} (hfStar : IsRiskMinimizer P fStar)
    (f : X → Set.Icc (-1 : ℝ) 1) :
    IsLossless P f ↔
      ∃ g : Set.Icc (-1 : ℝ) 1 → ℝ, Function.Bijective g ∧
        risk P (fun x ↦ g (f x)) = risk P (fun x ↦ (fStar x : ℝ)) := by
  rw [hfStar.risk_eq_bayesRiskMinimizer hP]
  exact isLossless_iff_exists_bijective_risk_eq P hP hNoiseless f

private lemma fst_real_eq_add_ib (P : Measure (X × Bool)) [IsFiniteMeasure P] (x : X) :
    P.fst.real {x} = P.real {(x, true)} + P.real {(x, false)} := by
  have hpre :
      (Prod.fst : X × Bool → X) ⁻¹' {x} = ({(x, true)} : Set (X × Bool)) ∪ {(x, false)} := by
    ext ⟨a, b⟩
    cases b <;> simp
  rw [Measure.real, Measure.fst_apply (measurableSet_singleton x), hpre,
    measure_union (by simp) (measurableSet_singleton _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), Measure.real, Measure.real]

omit [MeasurableSingletonClass X] in
private lemma exists_fst_finset_support_ib {P : Measure (X × Bool)} (hP : IsFinitelySupported P) :
    ∃ SX : Finset X,
      P ((SX ×ˢ (Finset.univ : Finset Bool) : Finset (X × Bool)) : Set (X × Bool))ᶜ = 0 := by
  classical
  obtain ⟨S, hS⟩ := hP
  refine ⟨S.image Prod.fst, measure_mono_null (fun p hp ↦ ?_) hS⟩
  intro hmem
  apply hp
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true]
  exact Finset.mem_image_of_mem Prod.fst hmem

/-- On a noiseless finitely supported probability distribution `P`, every risk minimizer is
lossless. -/
theorem isLossless_of_isRiskMinimizer_of_isNoiseless (P : Measure (X × Bool))
    [IsProbabilityMeasure P] (hP : IsFinitelySupported P) (hNoiseless : IsNoiseless P)
    {f : X → Set.Icc (-1 : ℝ) 1} (hf : IsRiskMinimizer P f) :
    IsLossless P f := by
  classical
  obtain ⟨SX, hSX⟩ := exists_fst_finset_support_ib hP
  have hrisk0 : risk P (fun x ↦ (f x : ℝ)) = 0 :=
    (isNoiseless_iff_risk_eq_zero_of_isRiskMinimizer P hP hf).1 hNoiseless
  rw [risk_eq_sum_of_isFinitelySupported hSX] at hrisk0
  have hnonneg : ∀ x ∈ SX,
      0 ≤ ∑ y : Bool, if Real.sign (f x : ℝ) ≠ labelVal y then P.real {(x, y)} else 0 :=
    fun x _ ↦ Finset.sum_nonneg fun y _ ↦ by split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg] at hrisk0
  have hmem_SX : ∀ x : X, P.fst.real {x} ≠ 0 → x ∈ SX := fun x hx0 ↦ by
    by_contra hnot
    have ht0 := measureReal_singleton_eq_zero_of_compl_null (x := (x, true)) hSX (by simp [hnot])
    have hf0 := measureReal_singleton_eq_zero_of_compl_null (x := (x, false)) hSX (by simp [hnot])
    exact hx0 (by rw [fst_real_eq_add_ib, ht0, hf0, add_zero])
  have hcp_val : ∀ x : X, P.fst {x} ≠ 0 →
      ((0 : ℝ) < (f x : ℝ) ∧ condProbTrue P x = 1) ∨
      ((f x : ℝ) < 0 ∧ condProbTrue P x = 0) := by
    intro x hx
    have hxr : P.fst.real {x} ≠ 0 := by
      rw [Measure.real]; exact ENNReal.toReal_ne_zero.mpr ⟨hx, measure_ne_top _ _⟩
    have hxsum := hrisk0 x (hmem_SX x hxr)
    simp only [Fintype.sum_bool, labelVal_true, labelVal_false] at hxsum
    have hnn1 : 0 ≤ if Real.sign (f x : ℝ) ≠ 1 then P.real {(x, true)} else 0 := by
      split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
    have hnn2 : 0 ≤ if Real.sign (f x : ℝ) ≠ -1 then P.real {(x, false)} else 0 := by
      split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
    have ht_if : (if Real.sign (f x : ℝ) ≠ 1 then P.real {(x, true)} else 0) = 0 := by linarith
    have hf_if : (if Real.sign (f x : ℝ) ≠ -1 then P.real {(x, false)} else 0) = 0 := by linarith
    rcases lt_trichotomy (f x : ℝ) 0 with hlt | heq | hgt
    · right
      rw [Real.sign_of_neg hlt] at ht_if
      have h1 : (-1 : ℝ) ≠ 1 := by norm_num
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at ht_if
      exact ⟨hlt, by rw [condProbTrue_def, ht_if, zero_div]⟩
    · exfalso
      rw [heq, Real.sign_zero] at ht_if hf_if
      have h1 : (0 : ℝ) ≠ 1 := by norm_num
      have h2 : (0 : ℝ) ≠ -1 := by norm_num
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at ht_if
      rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hf_if
      exact hxr (by rw [fst_real_eq_add_ib, ht_if, hf_if, add_zero])
    · left
      rw [Real.sign_of_pos hgt] at hf_if
      have h2 : (1 : ℝ) ≠ -1 := by norm_num
      rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hf_if
      have htr : P.real {(x, true)} = P.fst.real {x} := by
        rw [fst_real_eq_add_ib, hf_if, add_zero]
      exact ⟨hgt, by rw [condProbTrue_def, htr, div_self hxr]⟩
  rw [isLossless_iff_condProbTrue_const_on_fibers P hP f]
  intro x₁ x₂ hx₁ hx₂ hfeq
  rcases hcp_val x₁ hx₁ with ⟨hpos1, hc1⟩ | ⟨hneg1, hc1⟩ <;>
    rcases hcp_val x₂ hx₂ with ⟨hpos2, hc2⟩ | ⟨hneg2, hc2⟩
  · exact hc1.trans hc2.symm
  · exfalso; rw [hfeq] at hpos1; linarith
  · exfalso; rw [hfeq] at hneg1; linarith
  · exact hc1.trans hc2.symm

/-- On a noiseless finitely supported probability distribution `P`, every `[-1, 1]`-valued margin
maximizer is a lossless maximal compressor (`IsLMC`). -/
theorem isLMC_of_isMarginMaximizer_of_isNoiseless (P : Measure (X × Bool))
    [IsProbabilityMeasure P] (hP : IsFinitelySupported P) (hNoiseless : IsNoiseless P)
    {f : X → Set.Icc (-1 : ℝ) 1} (hf : IsMarginMaximizer P (fun x ↦ (f x : ℝ))) :
    IsLMC P f := by
  have hpt := ((isMarginMaximizer_iff_pointwise P hP (fun x ↦ (f x : ℝ))).1 hf).2
  have hdet : ∀ x : X, P.fst.real {x} ≠ 0 →
      P.real {(x, true)} = 0 ∨ P.real {(x, false)} = 0 := by
    have hce := hNoiseless
    rw [isNoiseless_def, condEntropyRVSupport_eq_zero_iff (aemeas_snd_ib P hP)
      (aemeas_fst_ib P hP) (supp_snd_fst_ib P hP)] at hce
    intro x hx0
    have hx0' : P.real ((Prod.fst : X × Bool → X) ⁻¹' {x}) ≠ 0 := by
      rwa [Measure.real, Measure.fst_apply (measurableSet_singleton x), ← Measure.real] at hx0
    obtain ⟨y, hy⟩ := hce x hx0'
    have hinter :
        P.real ((Prod.snd : X × Bool → Bool) ⁻¹' {y} ∩ (Prod.fst : X × Bool → X) ⁻¹' {x}) =
          P.real {(x, y)} := by
      congr 1; ext ⟨a, b⟩; simp [and_comm]
    have hfst_eq : P.real ((Prod.fst : X × Bool → X) ⁻¹' {x}) = P.fst.real {x} := by
      rw [Measure.real, Measure.real, Measure.fst_apply (measurableSet_singleton x)]
    rw [hinter, hfst_eq] at hy
    cases y
    · exact Or.inl (by linarith [fst_real_eq_add_ib P x])
    · exact Or.inr (by linarith [fst_real_eq_add_ib P x])
  have hloss : IsLossless P f := by
    rw [isLossless_iff_condProbTrue_const_on_fibers P hP f]
    intro x₁ x₂ hx₁ hx₂ hfeq
    have hx₁r : P.fst.real {x₁} ≠ 0 := by
      rw [Measure.real]; exact ENNReal.toReal_ne_zero.mpr ⟨hx₁, measure_ne_top _ _⟩
    have hx₂r : P.fst.real {x₂} ≠ 0 := by
      rw [Measure.real]; exact ENNReal.toReal_ne_zero.mpr ⟨hx₂, measure_ne_top _ _⟩
    have hval1 : ((f x₁ : ℝ) = -1 ∧ condProbTrue P x₁ = 0) ∨
        ((f x₁ : ℝ) = 1 ∧ condProbTrue P x₁ = 1) := by
      rcases hdet x₁ hx₁r with ht0 | hf0
      · left
        have hfpos : 0 < P.real {(x₁, false)} := by
          have hne : P.real {(x₁, false)} ≠ 0 := fun h0 ↦
            hx₁r (by rw [fst_real_eq_add_ib, ht0, h0, add_zero])
          exact lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
        exact ⟨(hpt x₁ hx₁r).2 (by linarith), by rw [condProbTrue_def, ht0, zero_div]⟩
      · right
        have htpos : 0 < P.real {(x₁, true)} := by
          have hne : P.real {(x₁, true)} ≠ 0 := fun h0 ↦
            hx₁r (by rw [fst_real_eq_add_ib, h0, hf0, add_zero])
          exact lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
        have htr : P.real {(x₁, true)} = P.fst.real {x₁} := by
          rw [fst_real_eq_add_ib, hf0, add_zero]
        exact ⟨(hpt x₁ hx₁r).1 (by linarith), by rw [condProbTrue_def, htr, div_self hx₁r]⟩
    have hval2 : ((f x₂ : ℝ) = -1 ∧ condProbTrue P x₂ = 0) ∨
        ((f x₂ : ℝ) = 1 ∧ condProbTrue P x₂ = 1) := by
      rcases hdet x₂ hx₂r with ht0 | hf0
      · left
        have hfpos : 0 < P.real {(x₂, false)} := by
          have hne : P.real {(x₂, false)} ≠ 0 := fun h0 ↦
            hx₂r (by rw [fst_real_eq_add_ib, ht0, h0, add_zero])
          exact lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
        exact ⟨(hpt x₂ hx₂r).2 (by linarith), by rw [condProbTrue_def, ht0, zero_div]⟩
      · right
        have htpos : 0 < P.real {(x₂, true)} := by
          have hne : P.real {(x₂, true)} ≠ 0 := fun h0 ↦
            hx₂r (by rw [fst_real_eq_add_ib, h0, hf0, add_zero])
          exact lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
        have htr : P.real {(x₂, true)} = P.fst.real {x₂} := by
          rw [fst_real_eq_add_ib, hf0, add_zero]
        exact ⟨(hpt x₂ hx₂r).1 (by linarith), by rw [condProbTrue_def, htr, div_self hx₂r]⟩
    have hcoe : (f x₁ : ℝ) = (f x₂ : ℝ) := congrArg Subtype.val hfeq
    rcases hval1 with ⟨hv1, hc1⟩ | ⟨hv1, hc1⟩ <;>
      rcases hval2 with ⟨hv2, hc2⟩ | ⟨hv2, hc2⟩
    · exact hc1.trans hc2.symm
    · linarith
    · linarith
    · exact hc1.trans hc2.symm
  have hmax : IsMaximalCompressor P f := by
    have hf_meas := aemeas_model_ib P hP f
    have hfst := aemeas_fst_ib P hP
    have hsnd := aemeas_snd_ib P hP
    rw [isMaximalCompressor_def,
      ← ENNReal.toReal_eq_toReal_iff'
        (mutualInfoRV_ne_top_of_isFinitelySupported hf_meas hfst (supp_model_fst_ib P hP f))
        (mutualInfoRV_ne_top_of_isFinitelySupported hf_meas hsnd (supp_model_snd_ib P hP f)),
      toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hf_meas hfst (supp_model_fst_ib P hP f),
      toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hf_meas hsnd (supp_model_snd_ib P hP f)]
    have hcomp_zero : condEntropyRVSupport (fun p : X × Bool ↦ f p.1) Prod.fst P = 0 :=
      condEntropyRVSupport_comp_self f hfst hP.fst
    rw [hcomp_zero, sub_zero]
    suffices h0 : condEntropyRVSupport (fun p : X × Bool ↦ f p.1) Prod.snd P = 0 by
      rw [h0, sub_zero]
    rw [condEntropyRVSupport_eq_zero_iff hf_meas hsnd (supp_model_snd_ib P hP f)]
    classical
    obtain ⟨S, hS⟩ := hP
    let SX : Finset X := S.image Prod.fst
    have hSX :
        P ((SX ×ˢ (Finset.univ : Finset Bool) : Finset (X × Bool)) : Set (X × Bool))ᶜ = 0 := by
      refine measure_mono_null (fun p hp ↦ ?_) hS
      intro hmem
      apply hp
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true]
      exact Finset.mem_image_of_mem Prod.fst hmem
    intro y _
    cases y
    · refine ⟨⟨-1, by norm_num⟩, ?_⟩
      rw [IsFinitelySupported.measureReal_eq_sum hSX _,
        IsFinitelySupported.measureReal_eq_sum hSX _, Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      cases b
      · by_cases hxf : P.real {(x, false)} = 0
        · simp [Set.indicator_apply, hxf]
        · have hxr : P.fst.real {x} ≠ 0 := fun h0 ↦
            hxf (le_antisymm
              ((le_add_of_nonneg_left measureReal_nonneg).trans_eq
                ((fst_real_eq_add_ib P x).symm.trans h0))
              measureReal_nonneg)
          have ht0 : P.real {(x, true)} = 0 := by
            rcases hdet x hxr with h | h
            · exact h
            · exact False.elim (hxf h)
          have hlt : P.real {(x, true)} < P.real {(x, false)} :=
            lt_of_eq_of_lt ht0 (lt_of_le_of_ne measureReal_nonneg (Ne.symm hxf))
          have hfx : f x = ⟨-1, by norm_num⟩ := Subtype.ext ((hpt x hxr).2 hlt)
          simp [hfx]
      · simp
    · refine ⟨⟨1, by norm_num⟩, ?_⟩
      rw [IsFinitelySupported.measureReal_eq_sum hSX _,
        IsFinitelySupported.measureReal_eq_sum hSX _, Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      cases b
      · simp
      · by_cases hxt : P.real {(x, true)} = 0
        · simp [Set.indicator_apply, hxt]
        · have hxr : P.fst.real {x} ≠ 0 := fun h0 ↦
            hxt (le_antisymm
              ((le_add_of_nonneg_right measureReal_nonneg).trans_eq
                ((fst_real_eq_add_ib P x).symm.trans h0))
              measureReal_nonneg)
          have hf0 : P.real {(x, false)} = 0 := by
            rcases hdet x hxr with h | h
            · exact False.elim (hxt h)
            · exact h
          have hlt : P.real {(x, false)} < P.real {(x, true)} :=
            lt_of_eq_of_lt hf0 (lt_of_le_of_ne measureReal_nonneg (Ne.symm hxt))
          have hfx : f x = ⟨1, by norm_num⟩ := Subtype.ext ((hpt x hxr).1 hlt)
          simp [hfx]
  exact ⟨hloss, hmax⟩

/-- Direct `[-1, 1]`-model version: if two positive-mass features lie on the positive majority side
with distinct conditional positive-class probabilities, no margin-maximizing model `f` is
lossless. -/
theorem not_isLossless_of_isMarginMaximizer_coe_pos
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] (hP : IsFinitelySupported P)
    {f : X → Set.Icc (-1 : ℝ) 1} (hf : IsMarginMaximizer P (fun x ↦ (f x : ℝ)))
    {x₁ x₂ : X} (hx₁ : P.fst {x₁} ≠ 0) (hx₂ : P.fst {x₂} ≠ 0)
    (hp₁ : (1 / 2 : ℝ) < condProbTrue P x₁) (hp₂ : (1 / 2 : ℝ) < condProbTrue P x₂)
    (hne : condProbTrue P x₁ ≠ condProbTrue P x₂) :
    ¬ IsLossless P f :=
  not_isLossless_of_isMarginMaximizer_of_distinct_pos_condProbTrue P hP hf (fun x ↦ (f x).2)
    hx₁ hx₂ hp₁ hp₂ hne

/-- Direct `[-1, 1]`-model dual criterion on the negative majority side. -/
theorem not_isLossless_of_isMarginMaximizer_coe_neg
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] (hP : IsFinitelySupported P)
    {f : X → Set.Icc (-1 : ℝ) 1} (hf : IsMarginMaximizer P (fun x ↦ (f x : ℝ)))
    {x₁ x₂ : X} (hx₁ : P.fst {x₁} ≠ 0) (hx₂ : P.fst {x₂} ≠ 0)
    (hp₁ : condProbTrue P x₁ < (1 / 2 : ℝ)) (hp₂ : condProbTrue P x₂ < (1 / 2 : ℝ))
    (hne : condProbTrue P x₁ ≠ condProbTrue P x₂) :
    ¬ IsLossless P f :=
  not_isLossless_of_isMarginMaximizer_of_distinct_neg_condProbTrue P hP hf (fun x ↦ (f x).2)
    hx₁ hx₂ hp₁ hp₂ hne

/-- Whenever two positive-mass features lie on the positive majority side with distinct conditional
probabilities, there exists a risk minimizer (namely `bayesRiskMinimizer P`) that is lossy. -/
theorem exists_isRiskMinimizer_not_isLossless_of_pos_condProbTrue
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] (hP : IsFinitelySupported P)
    {x₁ x₂ : X} (hx₁ : P.fst {x₁} ≠ 0) (hx₂ : P.fst {x₂} ≠ 0)
    (hp₁ : (1 / 2 : ℝ) < condProbTrue P x₁) (hp₂ : (1 / 2 : ℝ) < condProbTrue P x₂)
    (hne : condProbTrue P x₁ ≠ condProbTrue P x₂) :
    ∃ f : X → Set.Icc (-1 : ℝ) 1, IsRiskMinimizer P f ∧ ¬ IsLossless P f := by
  refine ⟨bayesRiskMinimizer P, isRiskMinimizer_bayesRiskMinimizer P hP, ?_⟩
  have hmax : IsMarginMaximizer P (fun x ↦ (bayesRiskMinimizer P x : ℝ)) := by
    refine (isMarginMaximizer_iff_pointwise P hP _).2 ⟨fun x _ ↦ (bayesRiskMinimizer P x).2, ?_⟩
    intro x _
    exact ⟨fun hlt ↦ bayesRiskMinimizer_coe_of_le hlt.le,
      fun hlt ↦ bayesRiskMinimizer_coe_of_lt hlt⟩
  exact not_isLossless_of_isMarginMaximizer_coe_pos P hP hmax hx₁ hx₂ hp₁ hp₂ hne

/-- On any noisy (`¬ IsNoiseless P`) finitely supported probability distribution `P` whose features
and labels have nonzero mutual information (`mutualInfoRV Prod.fst Prod.snd P ≠ 0`), no lossless
maximal compressor (`IsLMC`) exists. -/
theorem not_isLMC_of_not_isNoiseless_of_mutualInfo_ne_zero
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] (hP : IsFinitelySupported P)
    (hNoisy : ¬ IsNoiseless P)
    (hMI : mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P ≠ 0)
    (f : X → Set.Icc (-1 : ℝ) 1) :
    ¬ IsLMC P f := by
  rintro ⟨hLoss, hMax⟩
  classical
  have hP' : IsFinitelySupported P := hP
  obtain ⟨SX, hSX⟩ := exists_fst_finset_support_ib hP
  have hf_meas := aemeas_model_ib P hP' f
  have hfst := aemeas_fst_ib P hP'
  have hsnd := aemeas_snd_ib P hP'
  have hex_noisy : ∃ x₀ ∈ SX, P.real {(x₀, true)} ≠ 0 ∧ P.real {(x₀, false)} ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hNoisy
    rw [isNoiseless_def, condEntropyRVSupport_eq_zero_iff hsnd hfst (supp_snd_fst_ib P hP')]
    intro x hx0
    have hxr : P.fst.real {x} ≠ 0 := by
      rwa [Measure.real, Measure.fst_apply (measurableSet_singleton x), ← Measure.real]
    have hxSX : x ∈ SX := by
      by_contra hnot
      have ht0 := measureReal_singleton_eq_zero_of_compl_null (x := (x, true)) hSX (by simp [hnot])
      have hf0 := measureReal_singleton_eq_zero_of_compl_null (x := (x, false)) hSX (by simp [hnot])
      exact hxr (by rw [fst_real_eq_add_ib, ht0, hf0, add_zero])
    by_cases ht : P.real {(x, true)} = 0
    · refine ⟨false, ?_⟩
      have hinter :
          P.real ((Prod.snd : X × Bool → Bool) ⁻¹' {false} ∩ (Prod.fst : X × Bool → X) ⁻¹' {x}) =
            P.real {(x, false)} := by congr 1; ext ⟨a, b⟩; simp [and_comm]
      have hfst_eq : P.real ((Prod.fst : X × Bool → X) ⁻¹' {x}) = P.fst.real {x} := by
        rw [Measure.real, Measure.real, Measure.fst_apply (measurableSet_singleton x)]
      rw [hinter, hfst_eq, fst_real_eq_add_ib, ht, zero_add]
    · have hf0 := hnone x hxSX ht
      refine ⟨true, ?_⟩
      have hinter :
          P.real ((Prod.snd : X × Bool → Bool) ⁻¹' {true} ∩ (Prod.fst : X × Bool → X) ⁻¹' {x}) =
            P.real {(x, true)} := by congr 1; ext ⟨a, b⟩; simp [and_comm]
      have hfst_eq : P.real ((Prod.fst : X × Bool → X) ⁻¹' {x}) = P.fst.real {x} := by
        rw [Measure.real, Measure.real, Measure.fst_apply (measurableSet_singleton x)]
      rw [hinter, hfst_eq, fst_real_eq_add_ib, hf0, add_zero]
  obtain ⟨x₀, hx₀SX, hxt₀, hxf₀⟩ := hex_noisy
  have hce_FY : condEntropyRVSupport (fun p : X × Bool ↦ f p.1) Prod.snd P = 0 := by
    have h1 := (isMaximalCompressor_def P f).1 hMax
    have htr := congrArg ENNReal.toReal h1
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hf_meas hfst (supp_model_fst_ib P hP' f),
      toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hf_meas hsnd (supp_model_snd_ib P hP' f)]
      at htr
    have hcomp_zero : condEntropyRVSupport (fun p : X × Bool ↦ f p.1) Prod.fst P = 0 :=
      condEntropyRVSupport_comp_self f hfst hP'.fst
    rw [hcomp_zero, sub_zero] at htr
    linarith
  rw [condEntropyRVSupport_eq_zero_iff hf_meas hsnd (supp_model_snd_ib P hP' f)] at hce_FY
  have hconst_y : ∀ y : Bool, P.real {(x₀, y)} ≠ 0 →
      ∀ x ∈ SX, P.real {(x, y)} ≠ 0 → f x = f x₀ := by
    intro y hy₀
    have hy_pos : P.real ((Prod.snd : X × Bool → Bool) ⁻¹' {y}) ≠ 0 := by
      have hle : P.real {(x₀, y)} ≤ P.real ((Prod.snd : X × Bool → Bool) ⁻¹' {y}) :=
        measureReal_mono (fun ⟨a, b⟩ h ↦ by
          simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
          simp [h.2]) (measure_ne_top _ _)
      have h0 : 0 < P.real {(x₀, y)} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hy₀)
      exact (lt_of_lt_of_le h0 hle).ne'
    obtain ⟨s, hs⟩ := hce_FY y hy_pos
    have hsum_eq :
        ∑ z ∈ SX, (P.real {(z, y)} - if f z = s then P.real {(z, y)} else 0) = 0 := by
      have hinter :
          P.real ((fun p : X × Bool ↦ f p.1) ⁻¹' {s} ∩ (Prod.snd : X × Bool → Bool) ⁻¹' {y}) =
            ∑ z ∈ SX, if f z = s then P.real {(z, y)} else 0 := by
        rw [IsFinitelySupported.measureReal_eq_sum hSX _, Finset.sum_product]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        cases y <;>
          (simp only [Fintype.sum_bool, Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_singleton_iff]; by_cases hfz : f z = s <;> simp [hfz])
      have hsnd_sum : P.real ((Prod.snd : X × Bool → Bool) ⁻¹' {y}) =
          ∑ z ∈ SX, P.real {(z, y)} := by
        rw [IsFinitelySupported.measureReal_eq_sum hSX _, Finset.sum_product]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        cases y <;> simp [Set.indicator_apply]
      rw [hinter, hsnd_sum] at hs
      rw [Finset.sum_sub_distrib, hs, sub_self]
    have hnn : ∀ z ∈ SX, 0 ≤ P.real {(z, y)} - if f z = s then P.real {(z, y)} else 0 :=
      fun z _ ↦ by
        split_ifs
        · simp
        · rw [sub_zero]; exact measureReal_nonneg
    rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hsum_eq
    have h_at : ∀ z ∈ SX, P.real {(z, y)} ≠ 0 → f z = s := fun z hz hzy ↦ by
      by_contra hne
      have hz0 := hsum_eq z hz
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), sub_zero] at hz0
      exact hzy hz0
    intro x hx hxy
    exact (h_at x hx hxy).trans (h_at x₀ hx₀SX hy₀).symm
  let T : Finset (Set.Icc (-1 : ℝ) 1) := {f x₀}
  have hT_supp : (P.map fun p : X × Bool ↦ f p.1) (T : Set (Set.Icc (-1 : ℝ) 1))ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hf_meas T.measurableSet.compl]
    have hreal0 : P.real ((fun p : X × Bool ↦ f p.1) ⁻¹'
        (T : Set (Set.Icc (-1 : ℝ) 1))ᶜ) = 0 := by
      rw [IsFinitelySupported.measureReal_eq_sum hSX _, Finset.sum_product]
      refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hxy : P.real {(x, y)} = 0
      · simp [Set.indicator_apply, hxy]
      · have hfx : f x = f x₀ := by
          cases y
          · exact hconst_y false hxf₀ x hx hxy
          · exact hconst_y true hxt₀ x hx hxy
        simp [T, hfx]
    exact ((ENNReal.toReal_eq_zero_iff _).mp hreal0).resolve_right (measure_ne_top _ _)
  have hHF0 : (shannonEntropyRV (fun p : X × Bool ↦ f p.1) P).toReal = 0 := by
    rw [toReal_shannonEntropyRV_eq_sum hf_meas hT_supp, Finset.sum_singleton]
    have hprob : IsProbabilityMeasure (P.map fun p : X × Bool ↦ f p.1) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hf_meas MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    have h1 : (P.map fun p : X × Bool ↦ f p.1).real {f x₀} = 1 := by
      have huniv : (P.map fun p : X × Bool ↦ f p.1).real Set.univ = 1 := by
        simp [Measure.real]
      rw [IsFinitelySupported.measureReal_eq_sum hT_supp Set.univ, Finset.sum_singleton,
        Set.indicator_univ] at huniv
      exact huniv
    rw [h1, Real.negMulLog_one]
  have hHF_zero : shannonEntropyRV (fun p : X × Bool ↦ f p.1) P = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hHF0).resolve_right
      (shannonEntropyRV_ne_top_of_isFinitelySupported hf_meas (hP'.map fun p ↦ f p.1))
  have hFX_zero : mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.fst P = 0 := by
    rw [(mutualInfoRV_model_fst_eq_shannonEntropyRV_model P hP' f).1, hHF_zero]
  have hFY_zero : mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P = 0 :=
    le_antisymm ((mutualInfoRV_model_snd_le_mutualInfoRV_model_fst P hP' f).trans_eq hFX_zero)
      bot_le
  exact hMI (((isLossless_def P f).1 hLoss).symm.trans hFY_zero)

/-- Any lossless model `f` that separates only distinct conditional positive-class probabilities
(`condProbTrue P x₁ = condProbTrue P x₂ → f x₁ = f x₂` on `supp(P.fst)`) achieves the minimum
feature-representation mutual information $I_P(F; X) = H_P(F)$ over all lossless models `g`. -/
theorem mutualInfoRV_model_fst_le_of_isLossless_of_condProbTrue_inj
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] (hP : IsFinitelySupported P)
    {f g : X → Set.Icc (-1 : ℝ) 1}
    (hf_inj : ∀ x₁ x₂ : X, P.fst {x₁} ≠ 0 → P.fst {x₂} ≠ 0 →
      condProbTrue P x₁ = condProbTrue P x₂ → f x₁ = f x₂)
    (hg : IsLossless P g) :
    mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.fst P ≤
      mutualInfoRV (fun p : X × Bool ↦ g p.1) Prod.fst P := by
  classical
  have hP' : IsFinitelySupported P := hP
  rw [(mutualInfoRV_model_fst_eq_shannonEntropyRV_model P hP f).1,
    (mutualInfoRV_model_fst_eq_shannonEntropyRV_model P hP g).1]
  let ψ : Set.Icc (-1 : ℝ) 1 → Set.Icc (-1 : ℝ) 1 := fun z ↦
    if h : ∃ x : X, P.fst {x} ≠ 0 ∧ g x = z then f (Classical.choose h) else ⟨0, by norm_num⟩
  obtain ⟨SX, hSX⟩ := exists_fst_finset_support_ib hP
  have hg_fib := (isLossless_iff_condProbTrue_const_on_fibers P hP' g).1 hg
  have hae : (fun p : X × Bool ↦ f p.1) =ᵐ[P] (ψ ∘ fun p : X × Bool ↦ g p.1) := by
    rw [Filter.EventuallyEq, ae_iff]
    have hreal0 : P.real {p : X × Bool | f p.1 ≠ ψ (g p.1)} = 0 := by
      rw [IsFinitelySupported.measureReal_eq_sum hSX _, Finset.sum_product]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hx0 : P.fst {x} = 0
      · have hxy0 : P.real {(x, y)} = 0 := by
          have hsub : ({(x, y)} : Set (X × Bool)) ⊆ (Prod.fst : X × Bool → X) ⁻¹' {x} :=
            fun ⟨a, _⟩ h ↦ by
              simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
              simp [h.1]
          have hm0 : P {(x, y)} = 0 :=
            measure_mono_null hsub (by rwa [Measure.fst_apply (measurableSet_singleton x)] at hx0)
          simp [Measure.real, hm0]
        simp [Set.indicator_apply, hxy0]
      · have hex : ∃ x' : X, P.fst {x'} ≠ 0 ∧ g x' = g x := ⟨x, hx0, rfl⟩
        have hspec := Classical.choose_spec hex
        have hψ : ψ (g x) = f (Classical.choose hex) := dite_eq_left hex
        have hcp := hg_fib x (Classical.choose hex) hx0 hspec.1 hspec.2.symm
        have hfeq : f x = ψ (g x) := (hf_inj x (Classical.choose hex) hx0 hspec.1 hcp).trans hψ.symm
        simp [hfeq]
    exact ((ENNReal.toReal_eq_zero_iff _).mp hreal0).resolve_right (measure_ne_top _ _)
  have hg_meas := aemeas_model_ib P hP' g
  have hmap_eq : P.map (fun p : X × Bool ↦ f p.1) = P.map (ψ ∘ fun p : X × Bool ↦ g p.1) :=
    Measure.map_congr hae
  have hent_eq : shannonEntropyRV (fun p : X × Bool ↦ f p.1) P =
      shannonEntropyRV (ψ ∘ fun p : X × Bool ↦ g p.1) P := by
    rw [shannonEntropyRV_def, shannonEntropyRV_def, hmap_eq]
  rw [hent_eq]
  exact shannonEntropyRV_comp_le_of_isFinitelySupported hg_meas (hP'.map fun p ↦ g p.1) ψ

/-- Every finitely supported probability distribution `P` (noisy or noiseless) admits a model
`f : X → Set.Icc (-1 : ℝ) 1` that is simultaneously a risk minimizer, lossless, and achieves the
minimum $I_P(F; X)$ over all lossless models. -/
theorem exists_isRiskMinimizer_isLossless_and_minimal_mutualInfo
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] (hP : IsFinitelySupported P) :
    ∃ f : X → Set.Icc (-1 : ℝ) 1,
      IsRiskMinimizer P f ∧
      IsLossless P f ∧
      ∀ g : X → Set.Icc (-1 : ℝ) 1, IsLossless P g →
        mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.fst P ≤
          mutualInfoRV (fun p : X × Bool ↦ g p.1) Prod.fst P := by
  classical
  let φ : ℝ → Set.Icc (-1 : ℝ) 1 := fun p ↦
    if p = 1 / 2
    then ⟨1 / 4, by norm_num⟩
    else if p < 1 / 2
    then ⟨(max 0 (min 1 p) - 1) / 2, by
      have h0 : 0 ≤ max 0 (min 1 p) := le_max_left 0 _
      have h1 : max 0 (min 1 p) ≤ 1 := max_le (by norm_num) (min_le_left 1 p)
      constructor <;> linarith⟩
    else ⟨(max 0 (min 1 p) + 1) / 2, by
      have h0 : 0 ≤ max 0 (min 1 p) := le_max_left 0 _
      have h1 : max 0 (min 1 p) ≤ 1 := max_le (by norm_num) (min_le_left 1 p)
      constructor <;> linarith⟩
  let f : X → Set.Icc (-1 : ℝ) 1 := fun x ↦ φ (condProbTrue P x)
  have hclamp : ∀ x : X, max 0 (min 1 (condProbTrue P x)) = condProbTrue P x := fun x ↦ by
    have hm := condProbTrue_mem_Icc P x
    rw [min_eq_right hm.2, max_eq_right hm.1]
  have hP' : IsFinitelySupported P := hP
  obtain ⟨SX, hSX⟩ := exists_fst_finset_support_ib hP
  have hrisk : IsRiskMinimizer P f := by
    intro g
    have hbayes := isRiskMinimizer_bayesRiskMinimizer P hP' g
    have hrisk_eq : risk P (fun x ↦ (f x : ℝ)) = risk P (fun x ↦ (bayesRiskMinimizer P x : ℝ)) := by
      rw [risk_eq_sum_of_isFinitelySupported hSX, risk_eq_sum_of_isFinitelySupported hSX]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Fintype.sum_bool, labelVal_true, labelVal_false]
      by_cases hx0 : P.fst.real {x} = 0
      · have hle_t : P.real {(x, true)} ≤ P.fst.real {x} := by
          rw [fst_real_eq_add_ib]; exact le_add_of_nonneg_right measureReal_nonneg
        have hle_f : P.real {(x, false)} ≤ P.fst.real {x} := by
          rw [fst_real_eq_add_ib]; exact le_add_of_nonneg_left measureReal_nonneg
        have ht0 : P.real {(x, true)} = 0 := le_antisymm (hle_t.trans_eq hx0) measureReal_nonneg
        have hf0 : P.real {(x, false)} = 0 := le_antisymm (hle_f.trans_eq hx0) measureReal_nonneg
        simp [ht0, hf0]
      · have hm := condProbTrue_mem_Icc P x
        rcases lt_trichotomy (condProbTrue P x) (1 / 2 : ℝ) with hlt | heq | hgt
        · have hne : condProbTrue P x ≠ 1 / 2 := hlt.ne
          have hval : (f x : ℝ) = (condProbTrue P x - 1) / 2 := by
            dsimp only [f, φ]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hne),
              ite_eq_left_of_eq_true _ _ (eq_true hlt)]
            change (max 0 (min 1 (condProbTrue P x)) - 1) / 2 = _
            rw [hclamp x]
          have hneg : (f x : ℝ) < 0 := by linarith [hm.2]
          have htf : P.real {(x, true)} < P.real {(x, false)} :=
            (condProbTrue_lt_half_iff P x hx0).1 hlt
          rw [Real.sign_of_neg hneg, bayesRiskMinimizer_coe_of_lt htf,
            Real.sign_of_neg (by norm_num)]
        · have hval : (f x : ℝ) = 1 / 4 := by
            dsimp only [f, φ]
            rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
          have hpos : 0 < (f x : ℝ) := by rw [hval]; norm_num
          have heq_prob : P.real {(x, false)} = P.real {(x, true)} := by
            have h1 : P.real {(x, true)} = P.fst.real {x} * (1 / 2) := by
              rw [← fst_mul_condProbTrue_eq P x hx0, heq]
            have h2 := fst_real_eq_add_ib P x
            linarith
          rw [Real.sign_of_pos hpos, bayesRiskMinimizer_coe_of_le (le_of_eq heq_prob),
            Real.sign_one]
        · have hne : condProbTrue P x ≠ 1 / 2 := hgt.ne'
          have hnlt : ¬ condProbTrue P x < 1 / 2 := not_lt.mpr hgt.le
          have hval : (f x : ℝ) = (condProbTrue P x + 1) / 2 := by
            dsimp only [f, φ]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hne),
              ite_eq_right_of_eq_false _ _ (eq_false hnlt)]
            change (max 0 (min 1 (condProbTrue P x)) + 1) / 2 = _
            rw [hclamp x]
          have hpos : 0 < (f x : ℝ) := by linarith [hm.1]
          have hft : P.real {(x, false)} < P.real {(x, true)} :=
            (half_lt_condProbTrue_iff P x hx0).1 hgt
          rw [Real.sign_of_pos hpos, bayesRiskMinimizer_coe_of_le hft.le, Real.sign_one]
    exact hrisk_eq.trans_le hbayes
  have hloss : IsLossless P f := by
    rw [isLossless_iff_condProbTrue_const_on_fibers P hP' f]
    intro x₁ x₂ _ _ hfeq
    have hm1 := condProbTrue_mem_Icc P x₁
    have hm2 := condProbTrue_mem_Icc P x₂
    have hval : (f x₁ : ℝ) = (f x₂ : ℝ) := congrArg Subtype.val hfeq
    dsimp only [f, φ] at hval
    split_ifs at hval with heq1 heq2 hlt2 hlt1 heq2' hlt2'
    · exact heq1.trans heq2.symm
    · change (1 / 4 : ℝ) = (max 0 (min 1 (condProbTrue P x₂)) - 1) / 2 at hval
      rw [hclamp x₂] at hval; linarith [hm2.1]
    · change (1 / 4 : ℝ) = (max 0 (min 1 (condProbTrue P x₂)) + 1) / 2 at hval
      rw [hclamp x₂] at hval; linarith [hm2.1]
    · change (max 0 (min 1 (condProbTrue P x₁)) - 1) / 2 = (1 / 4 : ℝ) at hval
      rw [hclamp x₁] at hval; linarith [hm1.2]
    · change (max 0 (min 1 (condProbTrue P x₁)) - 1) / 2 =
        (max 0 (min 1 (condProbTrue P x₂)) - 1) / 2 at hval
      rw [hclamp x₁, hclamp x₂] at hval; linarith
    · change (max 0 (min 1 (condProbTrue P x₁)) - 1) / 2 =
        (max 0 (min 1 (condProbTrue P x₂)) + 1) / 2 at hval
      rw [hclamp x₁, hclamp x₂] at hval; linarith [hm1.2, hm2.1]
    · change (max 0 (min 1 (condProbTrue P x₁)) + 1) / 2 = (1 / 4 : ℝ) at hval
      rw [hclamp x₁] at hval; linarith [hm1.1]
    · change (max 0 (min 1 (condProbTrue P x₁)) + 1) / 2 =
        (max 0 (min 1 (condProbTrue P x₂)) - 1) / 2 at hval
      rw [hclamp x₁, hclamp x₂] at hval; linarith [hm1.1, hm2.2]
    · change (max 0 (min 1 (condProbTrue P x₁)) + 1) / 2 =
        (max 0 (min 1 (condProbTrue P x₂)) + 1) / 2 at hval
      rw [hclamp x₁, hclamp x₂] at hval; linarith
  refine ⟨f, hrisk, hloss, fun g hg ↦ ?_⟩
  exact mutualInfoRV_model_fst_le_of_isLossless_of_condProbTrue_inj P hP'
    (fun _ _ _ _ hcp ↦ congrArg φ hcp) hg

end RiskMinimizerAndTable2Analysis

end Papers.arxiv_2001_10318
