module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert M. Corless, David J. Jeffrey, David
   R. Stoutemyer, "Integrals of functions containing parameters", arXiv:2009.08431 (v1),
   https://arxiv.org/abs/2009.08431, DOI: https://doi.org/10.1017/mag.2020.96. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parametric Antiderivatives, Kahanian Constants, and Semidefinite Integrals

Core definitions and general continuity theorems from Corless, Jeffrey, and Stoutemyer,
*Integrals of functions containing parameters* (`arXiv:2009.08431v1`, Sections 1–4).

## Main declarations

- `Papers.arxiv_2009_08431.IsGenericAntiderivativeOn`: a single expression `G z p` whose
  `z`-derivative equals `f z p` on a parameter-dependent spatial domain `D p` across a
  parameter regime `U`.
- `Papers.arxiv_2009_08431.IsComprehensiveAntiderivative`: a piecewise antiderivative covering
  every parameter regime in a domain `P₀` with valid branch antiderivatives.
- `Papers.arxiv_2009_08431.IsKahanianConstantAt`: a parameter-only integration constant `C p`
  whose addition turns a parametric discontinuity of `F z p` at `p₀` into a removable
  discontinuity whose limit differentiates to `f z p₀`.
- `Papers.arxiv_2009_08431.parametricSemidefiniteIntegral`: the anchored semidefinite integral
  `P(z; p) = ∫ τ in A..z, f τ p` (Definition 4.1, Eq. (4.1)).
- `Papers.arxiv_2009_08431.continuousAt_parametricSemidefiniteIntegral`: joint continuity of
  `f` on `uIcc A z ×ˢ s` for a compact neighborhood `s` of `p₀` implies continuity of
  `p ↦ ∫ τ in A..z, f τ p` at `p₀` (Lemma 4.3).
- `Papers.arxiv_2009_08431.isKahanianConstantAt_neg_eval_anchor`: subtracting the anchor value
  `G A p` produces a Kahanian constant of integration at `p₀` (Proof 4.4, Eq. (4.2)).
- `Papers.arxiv_2009_08431.tendsto_parametric_definite_integral_of_kahanian`: evaluating a
  specialized definite integral via separate endpoint limits of a Kahanian antiderivative
  (Section 3.1, Eq. (3.1)).
- `Papers.arxiv_2009_08431.not_continuousAt_parametricSemidefiniteIntegral_sepCont`: counterexample
  showing that separate continuity in `τ` and `p` alone does not suffice in Lemma 4.3.

## Source correspondence

- `arxivKahanian.tex:201-219`: Definitions 1.1–1.2 and Remark 1.3 (comprehensive and generic
  antiderivatives).
- `arxivKahanian.tex:283-298`: Definition 2.1 and Remark 2.2 (Kahanian constant of integration).
- `arxivKahanian.tex:375-397`: Section 3.1, Eq. (3.1) (definite integration via Kahanian
  endpoint limits).
- `arxivKahanian.tex:459-489`: Definition 4.1 (Eq. (4.1)), Lemma 4.3, and Proof 4.4 (Eq. (4.2))
  (parametric semidefinite integral and parametric continuity).
-/

public section

namespace Papers.arxiv_2009_08431

open Filter MeasureTheory Set Topology intervalIntegral
open scoped Interval

section Definitions

variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `G : ℝ → P → E` is a *generic antiderivative* of `f : ℝ → P → E` on a parameter
regime `U : Set P` and spatial domains `D : P → Set ℝ` when `∂G/∂z (z, p) = f z p` for all
`p ∈ U` and `z ∈ D p`. -/
def IsGenericAntiderivativeOn (f G : ℝ → P → E) (U : Set P) (D : P → Set ℝ) : Prop :=
  ∀ p ∈ U, ∀ z ∈ D p, HasDerivAt (fun t ↦ G t p) (f z p) z

/-- Unfolding lemma for `IsGenericAntiderivativeOn`. -/
@[simp]
theorem isGenericAntiderivativeOn_iff {f G : ℝ → P → E} {U : Set P} {D : P → Set ℝ} :
    IsGenericAntiderivativeOn f G U D ↔
      ∀ p ∈ U, ∀ z ∈ D p, HasDerivAt (fun t ↦ G t p) (f z p) z :=
  Iff.rfl

/-- A function `F : ℝ → P → E` together with an indexed family of parameter regimes `S : ι → Set P`
and branch expressions `G : ι → ℝ → P → E` is a *comprehensive antiderivative* of `f` on `P₀`
across spatial domains `D : P → Set ℝ` when the regimes cover `P₀`, `F` agrees with `G i` on
`S i`, and each `G i` is a valid antiderivative of `f` on `S i`. -/
def IsComprehensiveAntiderivative {ι : Type*} (f F : ℝ → P → E) (P₀ : Set P)
    (D : P → Set ℝ) (S : ι → Set P) (G : ι → ℝ → P → E) : Prop :=
  (P₀ ⊆ ⋃ i, S i) ∧
    ∀ i, (∀ p ∈ S i, ∀ z ∈ D p, F z p = G i z p) ∧ IsGenericAntiderivativeOn f (G i) (S i) D

/-- Unfolding lemma for `IsComprehensiveAntiderivative`. -/
@[simp]
theorem isComprehensiveAntiderivative_iff {ι : Type*} {f F : ℝ → P → E} {P₀ : Set P}
    {D : P → Set ℝ} {S : ι → Set P} {G : ι → ℝ → P → E} :
    IsComprehensiveAntiderivative f F P₀ D S G ↔
      (P₀ ⊆ ⋃ i, S i) ∧
        ∀ i, (∀ p ∈ S i, ∀ z ∈ D p, F z p = G i z p) ∧ IsGenericAntiderivativeOn f (G i) (S i) D :=
  Iff.rfl

/-- A parameter-only function `C : P → E` is a *Kahanian constant of integration* for an
antiderivative `F : ℝ → P → E` of `f` at a parameter point `p₀` on spatial domain `D₀` when
for every `z ∈ D₀`, `p ↦ F z p + C p` has a limit `L z` as `p → p₀` along `p ≠ p₀` (so any
discontinuity at `p₀` is removable), and the limiting function `L` differentiates to `f · p₀`
on `D₀`. -/
def IsKahanianConstantAt [TopologicalSpace P] (f F : ℝ → P → E) (C : P → E)
    (p₀ : P) (D₀ : Set ℝ) : Prop :=
  ∃ L : ℝ → E,
    (∀ z ∈ D₀, Tendsto (fun p ↦ F z p + C p) (𝓝[≠] p₀) (𝓝 (L z))) ∧
    (∀ z ∈ D₀, HasDerivAt L (f z p₀) z)

/-- Unfolding lemma for `IsKahanianConstantAt`. -/
@[simp]
theorem isKahanianConstantAt_iff [TopologicalSpace P] {f F : ℝ → P → E} {C : P → E}
    {p₀ : P} {D₀ : Set ℝ} :
    IsKahanianConstantAt f F C p₀ D₀ ↔
      ∃ L : ℝ → E,
        (∀ z ∈ D₀, Tendsto (fun p ↦ F z p + C p) (𝓝[≠] p₀) (𝓝 (L z))) ∧
        (∀ z ∈ D₀, HasDerivAt L (f z p₀) z) :=
  Iff.rfl

/-- Adding a Kahanian constant `C p` preserves the `z`-derivative of `F z p` at every parameter
value `p`. -/
private lemma hasDerivAt_add_kahanian {f F : ℝ → P → E} {C : P → E} {p : P} {z : ℝ}
    (hF : HasDerivAt (fun t ↦ F t p) (f z p) z) :
    HasDerivAt (fun t ↦ F t p + C p) (f z p) z := by
  simpa using hF.add_const (C p)

/-- The *parametric semidefinite integral* of `f : ℝ → P → E` with fixed finite anchor point
`A : ℝ` (`arxivKahanian.tex`, Definition 4.1, Eq. (4.1)). -/
@[expose] noncomputable def parametricSemidefiniteIntegral (f : ℝ → P → E) (A z : ℝ) (p : P) : E :=
  ∫ τ in A..z, f τ p

/-- Unapplied definitional equation for `parametricSemidefiniteIntegral`. -/
theorem parametricSemidefiniteIntegral_def (f : ℝ → P → E) (A : ℝ) :
    parametricSemidefiniteIntegral f A = fun z p ↦ ∫ τ in A..z, f τ p :=
  rfl

/-- Evaluation lemma for `parametricSemidefiniteIntegral`. -/
@[simp]
theorem parametricSemidefiniteIntegral_apply (f : ℝ → P → E) (A z : ℝ) (p : P) :
    parametricSemidefiniteIntegral f A z p = ∫ τ in A..z, f τ p :=
  rfl

/-- At the anchor point `z = A`, the parametric semidefinite integral vanishes identically. -/
theorem parametricSemidefiniteIntegral_self (f : ℝ → P → E) (A : ℝ) (p : P) :
    parametricSemidefiniteIntegral f A A p = 0 := by
  simp [parametricSemidefiniteIntegral]

/-- Fundamental theorem of calculus representation (`arxivKahanian.tex`, Proof 4.4, Eq. (4.2)): if
`G(·, p)` has derivative `f(·, p)` on `uIcc A z` and `f(·, p)` is continuous on `uIcc A z`, then
`P(z; p) = G(z; p) - G(A; p)`. -/
theorem parametricSemidefiniteIntegral_eq_sub [CompleteSpace E] {f G : ℝ → P → E} {A z : ℝ} {p : P}
    (hf : ContinuousOn (fun τ ↦ f τ p) (uIcc A z))
    (hG : ∀ τ ∈ uIcc A z, HasDerivAt (fun t ↦ G t p) (f τ p) τ) :
    parametricSemidefiniteIntegral f A z p = G z p - G A p := by
  rw [parametricSemidefiniteIntegral,
    integral_eq_sub_of_hasDerivAt hG hf.intervalIntegrable]

end Definitions

section SemidefiniteContinuity

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Parametric continuity of semidefinite integrals** (`arxivKahanian.tex`, Lemma 4.3): if `A`
and `z` are finite and `f(τ; p)` is jointly continuous on `uIcc A z ×ˢ s` for a compact
neighborhood `s` of `p₀`, then `p ↦ P(z; p) = ∫ τ in A..z, f τ p` is continuous at `p₀`. -/
theorem continuousAt_parametricSemidefiniteIntegral [FirstCountableTopology P]
    {f : ℝ → P → E} {A z : ℝ} {p₀ : P}
    {s : Set P} (hs_nhds : s ∈ 𝓝 p₀) (hs_comp : IsCompact s)
    (hf : ContinuousOn (fun q : ℝ × P ↦ f q.1 q.2) (uIcc A z ×ˢ s)) :
    ContinuousAt (fun p ↦ parametricSemidefiniteIntegral f A z p) p₀ := by
  have hcomp : IsCompact (uIcc A z ×ˢ s) := isCompact_uIcc.prod hs_comp
  have hne : (uIcc A z ×ˢ s).Nonempty := ⟨(A, p₀), left_mem_uIcc, mem_of_mem_nhds hs_nhds⟩
  obtain ⟨⟨τₘ, pₘ⟩, _, hmax⟩ := hcomp.exists_isMaxOn hne hf.norm
  set M : ℝ := ‖f τₘ pₘ‖
  have hmeas : ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (fun τ ↦ f τ p) (volume.restrict (Ι A z)) := by
    filter_upwards [hs_nhds] with p hp
    have hcont_τ : ContinuousOn (fun τ ↦ f τ p) (uIcc A z) :=
      hf.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
        (fun τ hτ ↦ ⟨hτ, hp⟩)
    exact (hcont_τ.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᶠ p in 𝓝 p₀, ∀ᵐ τ ∂volume, τ ∈ Ι A z → ‖f τ p‖ ≤ M := by
    filter_upwards [hs_nhds] with p hp
    refine Filter.Eventually.of_forall fun τ hτ ↦ ?_
    exact hmax (Set.mk_mem_prod (Set.uIoc_subset_uIcc hτ) hp)
  have hcont_p : ∀ᵐ τ ∂volume, τ ∈ Ι A z → ContinuousAt (fun p ↦ f τ p) p₀ := by
    refine Filter.Eventually.of_forall fun τ hτ ↦ ?_
    have hcont_on : ContinuousOn (fun p' ↦ f τ p') s :=
      hf.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
        (fun p' hp' ↦ ⟨Set.uIoc_subset_uIcc hτ, hp'⟩)
    exact hcont_on.continuousAt hs_nhds
  simpa [parametricSemidefiniteIntegral] using
    intervalIntegral.continuousAt_of_dominated_interval hmeas hbound
      intervalIntegrable_const hcont_p

/-- **Kahanian constant via anchor evaluation** (`arxivKahanian.tex`, Lemma 4.3 & Proof 4.4,
Eq. (4.2)): if `G(z; p)` is a generic antiderivative of `f(z; p)` for `p ≠ p₀` near `p₀` and `f`
is jointly continuous on `(a, b) × s` for a compact neighborhood `s` of `p₀` containing an anchor
`A ∈ (a, b)`, then `C(p) = -G(A; p)` is a Kahanian constant of integration for `G` at `p₀` on
`(a, b)`. -/
theorem isKahanianConstantAt_neg_eval_anchor [FirstCountableTopology P] [CompleteSpace E]
    {f G : ℝ → P → E} {a b A : ℝ}
    {p₀ : P} {s : Set P} (hA : A ∈ Ioo a b) (hs_nhds : s ∈ 𝓝 p₀) (hs_comp : IsCompact s)
    (hf : ContinuousOn (fun q : ℝ × P ↦ f q.1 q.2) (Ioo a b ×ˢ s))
    (hG : ∀ p ∈ s \ {p₀}, ∀ z ∈ Ioo a b, HasDerivAt (fun t ↦ G t p) (f z p) z) :
    IsKahanianConstantAt f G (fun p ↦ -G A p) p₀ (Ioo a b) := by
  refine ⟨fun z ↦ parametricSemidefiniteIntegral f A z p₀, ?_, ?_⟩
  · intro z hz
    have hsub_uIcc : uIcc A z ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hA hz
    have hf_sub : ContinuousOn (fun q : ℝ × P ↦ f q.1 q.2) (uIcc A z ×ˢ s) :=
      hf.mono (prod_mono hsub_uIcc Subset.rfl)
    have hcont := continuousAt_parametricSemidefiniteIntegral hs_nhds hs_comp hf_sub
    have heq : (fun p ↦ G z p + -G A p) =ᶠ[𝓝[≠] p₀]
        (fun p ↦ parametricSemidefiniteIntegral f A z p) := by
      have hmem : s \ {p₀} ∈ 𝓝[≠] p₀ := sdiff_mem_nhdsWithin_compl hs_nhds {p₀}
      filter_upwards [hmem] with p hp
      have hf_p : ContinuousOn (fun τ ↦ f τ p) (uIcc A z) :=
        hf_sub.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
          (fun τ hτ ↦ ⟨hτ, hp.1⟩)
      rw [← sub_eq_add_neg,
        parametricSemidefiniteIntegral_eq_sub hf_p (fun τ hτ ↦ hG p hp τ (hsub_uIcc hτ))]
    exact hcont.continuousWithinAt.congr' heq.symm
  · intro z hz
    have hf_p₀ : ContinuousOn (fun τ ↦ f τ p₀) (Ioo a b) :=
      hf.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
        (fun τ hτ ↦ ⟨hτ, mem_of_mem_nhds hs_nhds⟩)
    have hftc := integral_hasDerivAt_right
      ((hf_p₀.mono (ordConnected_Ioo.uIcc_subset hA hz)).intervalIntegrable)
      (hf_p₀.stronglyMeasurableAtFilter isOpen_Ioo z hz)
      (hf_p₀.continuousAt (Ioo_mem_nhds hz.1 hz.2))
    simpa [parametricSemidefiniteIntegral] using hftc

/-- **Definite integration via Kahanian endpoint limits** (`arxivKahanian.tex`, Section 3.1,
Eq. (3.1)): if `F(x; p) + C(p)` has endpoint limits `L(b)` and `L(a)` as `p → p₀` (`p ≠ p₀`) and
`F(·; p)` is an antiderivative of `f(·; p)` on `uIcc a b` for `p ≠ p₀` near `p₀`, then the
definite integral `∫ x in a..b, f x p` converges to `L(b) - L(a)` as `p → p₀` (`p ≠ p₀`). -/
theorem tendsto_parametric_definite_integral_of_kahanian [CompleteSpace E] {f F : ℝ → P → E}
    {C : P → E} {a b : ℝ} {p₀ : P} {L : ℝ → E}
    (hf : ∀ᶠ p in 𝓝[≠] p₀, ContinuousOn (fun x ↦ f x p) (uIcc a b))
    (hF : ∀ᶠ p in 𝓝[≠] p₀, ∀ x ∈ uIcc a b, HasDerivAt (fun t ↦ F t p) (f x p) x)
    (hLb : Tendsto (fun p ↦ F b p + C p) (𝓝[≠] p₀) (𝓝 (L b)))
    (hLa : Tendsto (fun p ↦ F a p + C p) (𝓝[≠] p₀) (𝓝 (L a))) :
    Tendsto (fun p ↦ ∫ x in a..b, f x p) (𝓝[≠] p₀) (𝓝 (L b - L a)) := by
  have heq : (fun p ↦ ∫ x in a..b, f x p) =ᶠ[𝓝[≠] p₀]
      (fun p ↦ (F b p + C p) - (F a p + C p)) := by
    filter_upwards [hf, hF] with p hfp hFp
    rw [integral_eq_sub_of_hasDerivAt hFp hfp.intervalIntegrable]
    abel
  exact (hLb.sub hLa).congr' heq.symm

/-- Intended-domain joint-satisfiability witness for `IsComprehensiveAntiderivative`,
`IsKahanianConstantAt`, and `continuousAt_parametricSemidefiniteIntegral` on a non-degenerate
parameterized family `f(z; p) = cos(p * z)` with `F(z; p) = sin(p * z) / p` (`p ≠ 0`) and
`F(z; 0) = z`, where `C(p) = 0` makes `F` parametrically continuous at `p₀ = 0`. -/
theorem nonvacuity_kahanian_cosine_family (z : ℝ) :
    IsComprehensiveAntiderivative (fun t p : ℝ ↦ Real.cos (p * t))
      (fun t p : ℝ ↦ if p = 0 then t else Real.sin (p * t) / p) Set.univ
      (fun _ ↦ Set.univ)
      (fun b : Bool ↦ if b = true then {0} else {p : ℝ | p ≠ 0})
      (fun (b : Bool) (t p : ℝ) ↦ if b = true then t else Real.sin (p * t) / p) ∧
    IsKahanianConstantAt (fun t p : ℝ ↦ Real.cos (p * t))
      (fun t p : ℝ ↦ if p = 0 then t else Real.sin (p * t) / p)
      (fun _ ↦ 0) 0 Set.univ ∧
    ContinuousAt (fun p : ℝ ↦ parametricSemidefiniteIntegral
      (fun t q : ℝ ↦ Real.cos (q * t)) 0 z p) 0 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro p _
    by_cases hp : p = 0
    · exact Set.mem_iUnion.mpr ⟨true, by simp [hp]⟩
    · exact Set.mem_iUnion.mpr ⟨false, by simp [hp]⟩
  · intro b
    cases b
    · refine ⟨fun p hp t _ ↦ ?_, fun p hp t _ ↦ ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq] at hp
        simp [hp]
      · simp only [Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq] at hp
        have hd : HasDerivAt (fun s ↦ Real.sin (p * s) / p) (Real.cos (p * t) * (p * 1) / p) t :=
          ((Real.hasDerivAt_sin (p * t)).comp t ((hasDerivAt_id t).const_mul p)).div_const p
        exact hd.congr_deriv (by field_simp [hp])
    · refine ⟨fun p hp t _ ↦ ?_, fun p hp t _ ↦ ?_⟩
      · simp only [↓reduceIte, mem_singleton_iff] at hp
        simp [hp]
      · simp only [↓reduceIte, mem_singleton_iff] at hp
        subst hp
        simpa using hasDerivAt_id' t
  · refine ⟨fun t ↦ t, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have heq : (fun p : ℝ ↦ (if p = 0 then t else Real.sin (p * t) / p) + 0) =ᶠ[𝓝[≠] 0]
          (fun p : ℝ ↦ Real.sin (p * t) / p) := by
        filter_upwards [self_mem_nhdsWithin] with p hp
        have hp' : p ≠ 0 := hp
        simp [hp']
      refine Tendsto.congr' heq.symm ?_
      by_cases ht : t = 0
      · subst ht; simp
      · have hlim : Tendsto (fun p : ℝ ↦ (Real.sin (p * t) / (p * t)) * t)
            (𝓝[≠] 0) (𝓝 (1 * t)) := by
          refine Tendsto.mul_const t ?_
          refine Real.tendsto_sin_div_nhdsNE_zero.comp ?_
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · simpa using (Continuous.tendsto (by fun_prop : Continuous fun p : ℝ ↦ p * t) 0)
              |>.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with p hp
            exact mul_ne_zero hp ht
        have heq2 : (fun p : ℝ ↦ (Real.sin (p * t) / (p * t)) * t) =
            fun p : ℝ ↦ Real.sin (p * t) / p := by
          ext p
          rw [div_mul_eq_mul_div, mul_div_mul_right _ _ ht]
        rw [← heq2]
        simpa using hlim
    · simpa using hasDerivAt_id' t
  · exact continuousAt_parametricSemidefiniteIntegral
      (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)) isCompact_Icc
      (Real.continuous_cos.comp (continuous_snd.mul continuous_fst)).continuousOn

/-- Counterexample showing that separate continuity in `τ` and `p` alone does not guarantee
parametric continuity of `parametricSemidefiniteIntegral` (`arxivKahanian.tex`, Lemma 4.3):
`f(τ; p) = 2 * p^2 * τ / (p^2 + τ^2)^2` is separately continuous on `ℝ × ℝ`, yet
`∫ τ in 0..1, f τ 0 = 0` while `∫ τ in 0..1, f τ p = 1 / (p^2 + 1) → 1 ≠ 0` as `p → 0`. -/
theorem not_continuousAt_parametricSemidefiniteIntegral_sepCont :
    ∃ f : ℝ → ℝ → ℝ,
      (∀ p, Continuous (fun τ ↦ f τ p)) ∧
      (∀ τ, Continuous (fun p ↦ f τ p)) ∧
      ¬ContinuousAt (fun p ↦ parametricSemidefiniteIntegral f 0 1 p) 0 := by
  let f : ℝ → ℝ → ℝ := fun τ p ↦ 2 * p ^ 2 * τ / (p ^ 2 + τ ^ 2) ^ 2
  have hcont_τ : ∀ p : ℝ, Continuous (fun τ ↦ f τ p) := by
    intro p
    by_cases hp : p = 0
    · subst hp
      have h0 : (fun τ : ℝ ↦ f τ 0) = fun _ ↦ 0 := by ext τ; simp [f]
      rw [h0]
      exact continuous_const
    · refine Continuous.div (continuous_const.mul continuous_id)
        ((continuous_const.add (continuous_id.pow 2)).pow 2) (fun τ ↦ ?_)
      have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
      have hτ2 : 0 ≤ τ ^ 2 := sq_nonneg τ
      exact pow_ne_zero 2 (show p ^ 2 + τ ^ 2 ≠ 0 by linarith)
  have hcont_p : ∀ τ : ℝ, Continuous (fun p ↦ f τ p) := by
    intro τ
    by_cases hτ : τ = 0
    · subst hτ
      have h0 : (fun p : ℝ ↦ f 0 p) = fun _ ↦ 0 := by ext p; simp [f]
      rw [h0]
      exact continuous_const
    · refine Continuous.div ((continuous_const.mul (continuous_id.pow 2)).mul continuous_const)
        (((continuous_id.pow 2).add continuous_const).pow 2) (fun p ↦ ?_)
      have hτ2 : 0 < τ ^ 2 := sq_pos_of_ne_zero hτ
      have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
      exact pow_ne_zero 2 (show p ^ 2 + τ ^ 2 ≠ 0 by linarith)
  have hzero : parametricSemidefiniteIntegral f 0 1 0 = 0 := by
    simp [parametricSemidefiniteIntegral, f]
  have hnz : ∀ p : ℝ, p ≠ 0 →
      parametricSemidefiniteIntegral f 0 1 p = 1 / (p ^ 2 + 1) := by
    intro p hp
    have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
    have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ -(p ^ 2) / (p ^ 2 + t ^ 2)) (f τ p) τ := by
      intro τ _
      have hτ2 : 0 ≤ τ ^ 2 := sq_nonneg τ
      have hden : p ^ 2 + τ ^ 2 ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun t : ℝ ↦ p ^ 2 + t ^ 2) (2 * τ) τ := by
        simpa using (hasDerivAt_pow 2 τ).const_add (p ^ 2)
      have hd2 := (hasDerivAt_const τ (-(p ^ 2))).div hd1 hden
      refine hd2.congr_deriv ?_
      dsimp only [f]
      ring
    have heq := parametricSemidefiniteIntegral_eq_sub
      (G := fun t q ↦ -(q ^ 2) / (q ^ 2 + t ^ 2)) (hcont_τ p).continuousOn hderiv
    rw [heq]
    have hden1 : p ^ 2 + 1 ≠ 0 := by linarith
    field_simp [hp2.ne', hden1]
    ring
  refine ⟨f, hcont_τ, hcont_p, ?_⟩
  intro hcont
  have ht1 : Tendsto (fun p ↦ parametricSemidefiniteIntegral f 0 1 p)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ)))
    rwa [hzero] at h
  have ht2 : Tendsto (fun p ↦ parametricSemidefiniteIntegral f 0 1 p)
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hc : ContinuousAt (fun p : ℝ ↦ 1 / (p ^ 2 + 1)) 0 :=
      continuousAt_const.div ((continuousAt_id.pow 2).add continuousAt_const)
        (show (0 : ℝ) ^ 2 + 1 ≠ 0 by norm_num)
    have hfun : Tendsto (fun p : ℝ ↦ 1 / (p ^ 2 + 1)) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ)))
    exact hfun.congr' (eventually_nhdsWithin_of_forall fun p hp ↦ (hnz p hp).symm)
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique ht1 ht2
  norm_num at h01

end SemidefiniteContinuity

end Papers.arxiv_2009_08431
