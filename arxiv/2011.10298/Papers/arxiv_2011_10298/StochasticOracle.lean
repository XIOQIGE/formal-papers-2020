module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matilde Gargiani, Andrea Zanelli, Quoc
   Tran-Dinh, Moritz Diehl, Frank Hutter, "Convergence Analysis of Homotopy-SGD for non-convex
   optimization", arXiv:2011.10298 (v1), https://arxiv.org/abs/2011.10298. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10298.Assumptions
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stochastic Oracle Independence, Filtration, and Iterated Expectation Bridges

Formalizes the stochastic-oracle and iterated-expectation foundation of Section 1 and Appendices
D–E (`iclr2021_conference.tex:114-117, 204, 257-268, 611-615, 651-656`) of
*Convergence Analysis of Homotopy-SGD for non-convex optimization* (`arXiv:2011.10298v1`),
bridging Assumption 3.5 (`HasBoundedGradVariance`) and noise independence
(`ProbabilityTheory.IndepFun` / `ProbabilityTheory.iIndepFun`) directly to `MemLp`,
`Integrable`, and `HasStepBoundedVariance`:

1. **Single-step stochastic gradient Fubini bridge**:
   - `memLp_stochGrad_of_indepFun`: whenever $w \in L^2(P)$ and noise $\xi$ are
     independent (`w ⟂ᵢ[P] ξ`) and $\xi$'s law satisfies `HasBoundedGradVariance`,
     $g(w, \xi, \lambda) \in L^2(P)$ (via product-measure Fubini on $(P \circ w^{-1}) \otimes
     (P \circ \xi^{-1})$ without requiring separability of $E$).
   - `hasStepBoundedVariance_of_indepFun`: deduces `HasStepBoundedVariance`
     directly from `HasBoundedGradVariance` and `w ⟂ᵢ[P] ξ` using Fubini's theorem and
     `ContinuousLinearMap.integral_comp_comm`.
2. **Filtration and trajectory inductions**:
   - `iIndep_option_of_indepFun`: lifts `(w₀ ⟂ᵢ[P] ξ)` and `iIndepFun ξ P` to joint
     $\sigma$-algebra independence on `Option ι`.
   - `sgdIter_memLp_and_stepBoundedVariance`: proves $L^2(P)$ membership and
     `HasStepBoundedVariance` inductively along `sgdIter`.
   - `hsgdIter_memLp_and_stepBoundedVariance`: proves $L^2(P)$ membership,
     `HasStepBoundedVariance` at every inner step `(i, s)`, and `Integrable` objective
     evaluations along `hsgdIter` and `hsgdInnerIter`.

## Main declarations

- `Papers.arxiv_2011_10298.memLp_stochGrad_of_indepFun`,
  `Papers.arxiv_2011_10298.hasStepBoundedVariance_of_indepFun`.
- `Papers.arxiv_2011_10298.iIndep_option_of_indepFun`,
  `Papers.arxiv_2011_10298.sgdIter_memLp_and_stepBoundedVariance`,
  `Papers.arxiv_2011_10298.hsgdIter_memLp_and_stepBoundedVariance`.

## Source correspondence

- `\label{eq:main_sgd_iter}`, `\label{ass: bounded_Var}` (`iclr2021_conference.tex:114-117, 204,
  257-268`): `iIndep_option_of_indepFun`, `sgdIter_memLp_and_stepBoundedVariance`,
  `hsgdIter_memLp_and_stepBoundedVariance`.
- Iterated expectation step (`iclr2021_conference.tex:611-615, 651-656`):
  `memLp_stochGrad_of_indepFun`, `hasStepBoundedVariance_of_indepFun`.

## Formalization Notes

None in this module. -/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2011_10298

section SingleStepOracle

variable {Ω E Ξ : Type*} {m : MeasurableSpace Ω} {z : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]

omit [CompleteSpace E] in
private lemma err_aesm_prod {P : Measure Ω}
    {L : ℝ} {f : E → EuclideanSpace ℝ (Fin z) → ℝ}
    {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E}
    {lam : EuclideanSpace ℝ (Fin z)}
    (hsmooth : TauCeti.HasLipschitzGrad L (fun x ↦ f x lam) (fun x ↦ gradF x lam))
    {w : Ω → E} {ξ : Ω → Ξ} (hw_L2 : MemLp w 2 P)
    (hg_aesm : AEStronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 lam)
      ((P.map w).prod (P.map ξ))) :
    AEStronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 lam - gradF p.1 lam)
      ((P.map w).prod (P.map ξ)) := by
  have hGrad_aesm :
      AEStronglyMeasurable (fun p : E × Ξ ↦ gradF p.1 lam) ((P.map w).prod (P.map ξ)) :=
    hsmooth.continuous_grad.comp_aestronglyMeasurable
      hw_L2.aestronglyMeasurable.aestronglyMeasurable_id_map.comp_fst
  exact hg_aesm.sub hGrad_aesm

omit [CompleteSpace E] in
private lemma err_sq_integrable_prod {P : Measure Ω} [IsProbabilityMeasure P]
    {L σSq : ℝ} {f : E → EuclideanSpace ℝ (Fin z) → ℝ}
    {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E}
    {lam : EuclideanSpace ℝ (Fin z)} (hlam : lam ∈ EuclideanSpace.unitCube z)
    (hsmooth : TauCeti.HasLipschitzGrad L (fun x ↦ f x lam) (fun x ↦ gradF x lam))
    {w : Ω → E} {ξ : Ω → Ξ} (hw_L2 : MemLp w 2 P)
    (hbv : HasBoundedGradVariance (P.map ξ) g gradF σSq)
    (hg_aesm : AEStronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 lam)
      ((P.map w).prod (P.map ξ))) :
    Integrable (fun p : E × Ξ ↦ ‖g p.1 p.2 lam - gradF p.1 lam‖ ^ 2)
      ((P.map w).prod (P.map ξ)) := by
  let μ_w : Measure E := P.map w
  let μ_ξ : Measure Ξ := P.map ξ
  have hErr_aesm := err_aesm_prod hsmooth hw_L2 hg_aesm
  have hsq_aesm :
      AEStronglyMeasurable (fun p : E × Ξ ↦ ‖g p.1 p.2 lam - gradF p.1 lam‖ ^ 2)
        (μ_w.prod μ_ξ) :=
    (continuous_pow 2).comp_aestronglyMeasurable hErr_aesm.norm
  refine (integrable_prod_iff hsq_aesm).mpr ⟨Eventually.of_forall fun x ↦
    (hbv.2 x lam hlam).2.2.1, ?_⟩
  have houter_aesm :
      AEStronglyMeasurable (fun x ↦ ∫ y, ‖‖g x y lam - gradF x lam‖ ^ 2‖ ∂μ_ξ) μ_w :=
    hsq_aesm.norm.integral_prod_right'
  refine Integrable.of_bound houter_aesm σSq (Eventually.of_forall fun x ↦ ?_)
  have hinner_eq : (∫ y, ‖‖g x y lam - gradF x lam‖ ^ 2‖ ∂μ_ξ) =
      ∫ y, ‖g x y lam - gradF x lam‖ ^ 2 ∂μ_ξ := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y ↦ norm_nonneg _), hinner_eq]
  exact (hbv.2 x lam hlam).2.2.2

omit [CompleteSpace E] in
private lemma grad_and_err_memLp_prod {P : Measure Ω} [IsProbabilityMeasure P]
    {L σSq : ℝ} {f : E → EuclideanSpace ℝ (Fin z) → ℝ}
    {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E}
    {lam : EuclideanSpace ℝ (Fin z)} (hlam : lam ∈ EuclideanSpace.unitCube z)
    (hsmooth : TauCeti.HasLipschitzGrad L (fun x ↦ f x lam) (fun x ↦ gradF x lam))
    {w : Ω → E} {ξ : Ω → Ξ} (hw_L2 : MemLp w 2 P)
    (hbv : HasBoundedGradVariance (P.map ξ) g gradF σSq)
    (hg_aesm : AEStronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 lam)
      ((P.map w).prod (P.map ξ))) :
    MemLp (fun p : E × Ξ ↦ gradF p.1 lam) 2 ((P.map w).prod (P.map ξ)) ∧
      MemLp (fun p : E × Ξ ↦ g p.1 p.2 lam - gradF p.1 lam) 2 ((P.map w).prod (P.map ξ)) := by
  have hw_aem : AEMeasurable w P := hw_L2.aestronglyMeasurable.aemeasurable
  have hid_L2 : MemLp (id : E → E) 2 (P.map w) :=
    (memLp_map_measure_iff hw_L2.aestronglyMeasurable.aestronglyMeasurable_id_map hw_aem).mpr hw_L2
  have hGrad_L2 : MemLp (fun p : E × Ξ ↦ gradF p.1 lam) 2 ((P.map w).prod (P.map ξ)) :=
    (memLp_grad_of_hasLipschitzGrad hsmooth hid_L2).comp_fst (P.map ξ)
  have hErr_L2 :
      MemLp (fun p : E × Ξ ↦ g p.1 p.2 lam - gradF p.1 lam) 2 ((P.map w).prod (P.map ξ)) :=
    (memLp_two_iff_integrable_sq_norm (err_aesm_prod hsmooth hw_L2 hg_aesm)).mpr
      (err_sq_integrable_prod hlam hsmooth hw_L2 hbv hg_aesm)
  exact ⟨hGrad_L2, hErr_L2⟩

omit [CompleteSpace E] in
/-- **Stochastic gradient $L^2$ measurability and integrability**:
if $w \in L^2(P)$ and $\xi$ are independent (`w ⟂ᵢ[P] ξ`), $f(\cdot, \lambda)$ has $L$-Lipschitz
gradient, $\xi$'s law satisfies `HasBoundedGradVariance`, and $(x, y) \mapsto g(x, y,
\lambda)$ is a.e.-strongly measurable on $(P \circ w^{-1}) \otimes (P \circ \xi^{-1})$, then
$g(w, \xi, \lambda) \in L^2(P)$. -/
theorem memLp_stochGrad_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {L σSq : ℝ} {f : E → EuclideanSpace ℝ (Fin z) → ℝ}
    {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E}
    {lam : EuclideanSpace ℝ (Fin z)} (hlam : lam ∈ EuclideanSpace.unitCube z)
    (hsmooth : TauCeti.HasLipschitzGrad L (fun x ↦ f x lam) (fun x ↦ gradF x lam))
    {w : Ω → E} {ξ : Ω → Ξ}
    (hbv : HasBoundedGradVariance (P.map ξ) g gradF σSq)
    (hw_L2 : MemLp w 2 P) (hξ_aem : AEMeasurable ξ P)
    (hg_aesm : AEStronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 lam)
      ((P.map w).prod (P.map ξ)))
    (hindep : w ⟂ᵢ[P] ξ) :
    MemLp (fun ω ↦ g (w ω) (ξ ω) lam) 2 P := by
  let φ : Ω → E × Ξ := fun ω ↦ (w ω, ξ ω)
  have hw_aem : AEMeasurable w P := hw_L2.aestronglyMeasurable.aemeasurable
  have hφ_aem : AEMeasurable φ P := hw_aem.prodMk hξ_aem
  have hmap : P.map φ = (P.map w).prod (P.map ξ) :=
    hindep.map_prod_eq_prod_map_map hw_aem hξ_aem
  obtain ⟨hGrad_L2, hErr_L2⟩ := grad_and_err_memLp_prod hlam hsmooth hw_L2 hbv hg_aesm
  have hG_L2 : MemLp (fun p : E × Ξ ↦ g p.1 p.2 lam) 2 ((P.map w).prod (P.map ξ)) := by
    have hpt : (fun p : E × Ξ ↦ g p.1 p.2 lam) =
        fun p ↦ gradF p.1 lam + (g p.1 p.2 lam - gradF p.1 lam) := by
      ext p; abel
    rw [hpt]
    exact hGrad_L2.add hErr_L2
  have hG_L2' : MemLp (fun p : E × Ξ ↦ g p.1 p.2 lam) 2 (P.map φ) := hmap ▸ hG_L2
  exact (memLp_map_measure_iff hG_L2'.aestronglyMeasurable hφ_aem).mp hG_L2'

/-- **Bounded-variance step bridge from Assumption 3.5 and independence (`iclr2021_conference.tex:
257-268, 613-615, 654-656`)**:
under $L$-smoothness of $w \mapsto f(w, \lambda)$ and Assumption 3.5
(`HasBoundedGradVariance`) on the law of $\xi$, if $w \in L^2(P)$ is independent of $\xi$
(`w ⟂ᵢ[P] ξ`), then `HasStepBoundedVariance` holds at $(w, \xi, \lambda)$. -/
theorem hasStepBoundedVariance_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {L σSq : ℝ} {f : E → EuclideanSpace ℝ (Fin z) → ℝ}
    {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} (α : ℝ)
    {lam : EuclideanSpace ℝ (Fin z)} (hlam : lam ∈ EuclideanSpace.unitCube z)
    (hsmooth : TauCeti.HasLipschitzGrad L (fun x ↦ f x lam) (fun x ↦ gradF x lam))
    {w : Ω → E} {ξ : Ω → Ξ}
    (hbv : HasBoundedGradVariance (P.map ξ) g gradF σSq)
    (hw_L2 : MemLp w 2 P) (hξ_aem : AEMeasurable ξ P)
    (hg_aesm : AEStronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 lam)
      ((P.map w).prod (P.map ξ)))
    (hindep : w ⟂ᵢ[P] ξ) :
    HasStepBoundedVariance P f gradF g α lam w ξ σSq := by
  let μ_w : Measure E := P.map w
  let μ_ξ : Measure Ξ := P.map ξ
  let φ : Ω → E × Ξ := fun ω ↦ (w ω, ξ ω)
  have hw_aem : AEMeasurable w P := hw_L2.aestronglyMeasurable.aemeasurable
  have hφ_aem : AEMeasurable φ P := hw_aem.prodMk hξ_aem
  have hmap : P.map φ = μ_w.prod μ_ξ := hindep.map_prod_eq_prod_map_map hw_aem hξ_aem
  have hg_L2 : MemLp (fun ω ↦ g (w ω) (ξ ω) lam) 2 P :=
    memLp_stochGrad_of_indepFun hlam hsmooth hbv hw_L2 hξ_aem hg_aesm hindep
  obtain ⟨hGrad_L2, hErr_L2⟩ := grad_and_err_memLp_prod hlam hsmooth hw_L2 hbv hg_aesm
  have hErr_sq_int :
      Integrable (fun p : E × Ξ ↦ ‖g p.1 p.2 lam - gradF p.1 lam‖ ^ 2) (μ_w.prod μ_ξ) :=
    err_sq_integrable_prod hlam hsmooth hw_L2 hbv hg_aesm
  have hΦ_int :
      Integrable (fun p : E × Ξ ↦ ⟪gradF p.1 lam, g p.1 p.2 lam - gradF p.1 lam⟫)
        (μ_w.prod μ_ξ) :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hGrad_L2 hErr_L2)
  have hint_ge_zero :
      ∫ ω, ⟪gradF (w ω) lam, g (w ω) (ξ ω) lam - gradF (w ω) lam⟫ ∂P = 0 := by
    have h1 :
        ∫ ω, ⟪gradF (w ω) lam, g (w ω) (ξ ω) lam - gradF (w ω) lam⟫ ∂P =
          ∫ p, ⟪gradF p.1 lam, g p.1 p.2 lam - gradF p.1 lam⟫ ∂(μ_w.prod μ_ξ) := by
      rw [← hmap, integral_map hφ_aem (hmap ▸ hΦ_int.aestronglyMeasurable)]
    rw [h1, integral_prod _ hΦ_int]
    have hinner : ∀ x : E,
        ∫ y, ⟪gradF x lam, g x y lam - gradF x lam⟫ ∂μ_ξ = 0 := fun x ↦ by
      have herr_int : Integrable (fun y ↦ g x y lam - gradF x lam) μ_ξ :=
        (hbv.2 x lam hlam).1.sub (integrable_const _)
      have hcomm :
          ∫ y, (innerSL ℝ (gradF x lam)) (g x y lam - gradF x lam) ∂μ_ξ =
            (innerSL ℝ (gradF x lam)) (∫ y, g x y lam - gradF x lam ∂μ_ξ) :=
        (innerSL ℝ (gradF x lam)).integral_comp_comm herr_int
      change ∫ y, (innerSL ℝ (gradF x lam)) (g x y lam - gradF x lam) ∂μ_ξ = 0
      rw [hcomm, integral_sub (hbv.2 x lam hlam).1 (integrable_const _),
        integral_const, probReal_univ, one_smul, (hbv.2 x lam hlam).2.1, sub_self,
        innerSL_apply_apply, inner_zero_right]
    simp_rw [hinner]
    exact integral_zero _ _
  have hvar : ∫ ω, ‖g (w ω) (ξ ω) lam - gradF (w ω) lam‖ ^ 2 ∂P ≤ σSq := by
    have h1 :
        ∫ ω, ‖g (w ω) (ξ ω) lam - gradF (w ω) lam‖ ^ 2 ∂P =
          ∫ p, ‖g p.1 p.2 lam - gradF p.1 lam‖ ^ 2 ∂(μ_w.prod μ_ξ) := by
      rw [← hmap, integral_map hφ_aem (hmap ▸ hErr_sq_int.aestronglyMeasurable)]
    rw [h1, integral_prod _ hErr_sq_int]
    calc ∫ x, ∫ y, ‖g x y lam - gradF x lam‖ ^ 2 ∂μ_ξ ∂μ_w
        ≤ ∫ _ : E, σSq ∂μ_w :=
          integral_mono hErr_sq_int.integral_prod_left (integrable_const _)
            (fun x ↦ (hbv.2 x lam hlam).2.2.2)
      _ = σSq := by rw [integral_const, probReal_univ, one_smul]
  exact hasStepBoundedVariance_of_zero_inner_error α hsmooth hw_L2 hg_L2 hbv.1
    hint_ge_zero hvar

end SingleStepOracle

section FiltrationAndTrajectories

variable {Ω E Ξ : Type*} {m : MeasurableSpace Ω} {z : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [BorelSpace E] in
/-- Combine mutual independence of a noise family $\xi : \iota \to \Omega \to \Xi$ (`iIndepFun`)
with independence of the initial iterate $w_0$ from the full noise process (`IndepFun w₀ (fun ω a ↦
ξ a ω)`) into joint $\sigma$-algebra independence on `Option ι`. -/
theorem iIndep_option_of_indepFun {ι : Type*} {P : Measure Ω} {w₀ : Ω → E} {ξ : ι → Ω → Ξ}
    (hξ_indep : ProbabilityTheory.iIndepFun ξ P)
    (hw₀_indep : ProbabilityTheory.IndepFun w₀ (fun ω (a : ι) ↦ ξ a ω) P) :
    ProbabilityTheory.iIndep
      (Option.elim · (MeasurableSpace.comap w₀ inferInstance)
        (fun a ↦ MeasurableSpace.comap (ξ a) inferInstance)) P := by
  classical
  rw [ProbabilityTheory.iIndep_iff]
  intro S f hf
  by_cases hnone : none ∈ S
  · let S' : Finset ι := (S.erase none).preimage some (fun _ _ _ _ h ↦ Option.some.inj h)
    have hS'_mem : ∀ a ∈ S', some a ∈ S := fun a ha ↦
      Finset.mem_of_mem_erase (Finset.mem_preimage.mp ha)
    have hinter_eq : (⋂ x ∈ S, f x) = f none ∩ ⋂ a ∈ S', f (some a) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨h none hnone, fun a ha ↦ h (some a) (hS'_mem a ha)⟩
      · rintro ⟨h0, h1⟩ x hx
        cases x with
        | none => exact h0
        | some a =>
          exact h1 a (Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨Option.some_ne_none a, hx⟩))
    have hprod_eq : (∏ x ∈ S, P (f x)) = P (f none) * ∏ a ∈ S', P (f (some a)) := by
      have hS_split : ∏ x ∈ S, P (f x) = P (f none) * ∏ x ∈ S.erase none, P (f x) :=
        (Finset.mul_prod_erase S (fun x ↦ P (f x)) hnone).symm
      rw [hS_split]
      congr 1
      refine (Finset.prod_preimage some (S.erase none)
        (fun _ _ _ _ h ↦ Option.some.inj h) (fun x ↦ P (f x)) ?_).symm
      intro x hx hnot
      cases x with
      | none => exact absurd rfl (Finset.ne_of_mem_erase hx)
      | some a => exact absurd (Set.mem_range_self a) hnot
    have hB_meas :
        MeasurableSet[MeasurableSpace.pi.comap (fun ω (a : ι) ↦ ξ a ω)]
          (⋂ a ∈ S', f (some a)) := by
      refine Finset.measurableSet_biInter S' fun a ha ↦ ?_
      exact MeasurableSpace.comap_le_comap_pi (g := ξ) a _ (hf (some a) (hS'_mem a ha))
    have hind := hw₀_indep.meas_inter (hf none hnone) hB_meas
    have hind_xi : P (⋂ a ∈ S', f (some a)) = ∏ a ∈ S', P (f (some a)) :=
      hξ_indep.meas_biInter fun a ha ↦ hf (some a) (hS'_mem a ha)
    rw [hinter_eq, hind, hind_xi, hprod_eq]
  · let S' : Finset ι := S.preimage some (fun _ _ _ _ h ↦ Option.some.inj h)
    have hS'_mem : ∀ a ∈ S', some a ∈ S := fun a ha ↦ Finset.mem_preimage.mp ha
    have hinter_eq : (⋂ x ∈ S, f x) = ⋂ a ∈ S', f (some a) := by
      ext ω
      simp only [Set.mem_iInter]
      constructor
      · intro h a ha; exact h (some a) (hS'_mem a ha)
      · intro h x hx
        cases x with
        | none => exact absurd hx hnone
        | some a => exact h a (Finset.mem_preimage.mpr hx)
    have hprod_eq : (∏ x ∈ S, P (f x)) = ∏ a ∈ S', P (f (some a)) := by
      refine (Finset.prod_preimage some S (fun _ _ _ _ h ↦ Option.some.inj h)
        (fun x ↦ P (f x)) ?_).symm
      intro x hx hnot
      cases x with
      | none => exact absurd hx hnone
      | some a => exact absurd (Set.mem_range_self a) hnot
    rw [hinter_eq, hprod_eq]
    exact hξ_indep.meas_biInter fun a ha ↦ hf (some a) (hS'_mem a ha)

@[instance_reducible]
private noncomputable def histSigma (m₀ : MeasurableSpace Ω) {ι : Type*}
    (ξ : ι → Ω → Ξ) (U : Set ι) : MeasurableSpace Ω :=
  m₀ ⊔ ⨆ u ∈ U, MeasurableSpace.comap (ξ u) inferInstance

private lemma histSigma_mono (m₀ : MeasurableSpace Ω) {ι : Type*} (ξ : ι → Ω → Ξ)
    {U V : Set ι} (hUV : U ⊆ V) :
    histSigma m₀ ξ U ≤ histSigma m₀ ξ V := by
  refine sup_le le_sup_left (iSup₂_le fun u hu ↦ ?_)
  exact le_sup_of_le_right (le_biSup (fun v ↦ MeasurableSpace.comap (ξ v) inferInstance) (hUV hu))

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma indepFun_of_stronglyMeasurable_histSigma {P : Measure Ω} {ι : Type*}
    (m₀ : MeasurableSpace Ω) (hm₀ : m₀ ≤ m) {ξ : ι → Ω → Ξ} (hξ : ∀ a, Measurable[m] (ξ a))
    (h_indep : ProbabilityTheory.iIndep
      (Option.elim · m₀ (fun a ↦ MeasurableSpace.comap (ξ a) inferInstance)) P)
    {U : Set ι} {a : ι} (ha : a ∉ U) {w : Ω → E}
    (hw_meas : StronglyMeasurable[histSigma m₀ ξ U] w) :
    @ProbabilityTheory.IndepFun Ω E Ξ m inferInstance inferInstance w (ξ a) P := by
  let alg : Option ι → MeasurableSpace Ω :=
    (Option.elim · m₀ (fun u ↦ MeasurableSpace.comap (ξ u) inferInstance))
  have h_le : ∀ o : Option ι, alg o ≤ m := fun o ↦ by
    cases o with
    | none => exact hm₀
    | some u => exact (hξ u).comap_le
  let S : Set (Option ι) := insert none (some '' U)
  let T : Set (Option ι) := {some a}
  have hST : Disjoint S T := by
    rw [Set.disjoint_iff]
    rintro o ⟨hS, hT⟩
    simp only [T, Set.mem_singleton_iff] at hT
    subst hT
    rcases hS with hnone | ⟨u, hu, hu_eq⟩
    · exact absurd hnone (Option.some_ne_none a)
    · exact ha (Option.some.inj hu_eq ▸ hu)
  have hind_sup := ProbabilityTheory.indep_iSup_of_disjoint h_le h_indep hST
  have hhist_le : histSigma m₀ ξ U ≤ ⨆ o ∈ S, alg o := by
    refine sup_le ?_ (iSup₂_le fun u hu ↦ ?_)
    · have h0 : none ∈ S := Set.mem_insert none _
      exact le_biSup alg h0
    · have hu' : some u ∈ S := Set.mem_insert_of_mem none ⟨u, hu, rfl⟩
      exact le_biSup alg hu'
  have ha_le : MeasurableSpace.comap (ξ a) inferInstance ≤ ⨆ o ∈ T, alg o :=
    le_biSup alg (Set.mem_singleton (some a))
  have hw_comap : MeasurableSpace.comap w inferInstance ≤ histSigma m₀ ξ U :=
    hw_meas.measurable.comap_le
  rw [ProbabilityTheory.IndepFun_iff_Indep]
  exact ProbabilityTheory.indep_of_indep_of_le hind_sup (hw_comap.trans hhist_le) ha_le

omit [CompleteSpace E] in
private lemma sgdStep_stronglyMeasurable_histSigma {ι : Type*}
    (m₀ : MeasurableSpace Ω) {ξ : ι → Ω → Ξ} {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E}
    {α : ℝ} {lam : EuclideanSpace ℝ (Fin z)}
    {U U' : Set ι} (hUU' : U ⊆ U') {a : ι} (ha : a ∈ U') {w : Ω → E}
    (hw_meas : StronglyMeasurable[histSigma m₀ ξ U] w)
    (hg_meas : StronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 lam)) :
    StronglyMeasurable[histSigma m₀ ξ U'] (fun ω ↦ sgdStep g α lam (w ω) (ξ a ω)) := by
  have hw_mono : StronglyMeasurable[histSigma m₀ ξ U'] w :=
    hw_meas.mono (histSigma_mono m₀ ξ hUU')
  have hξ_meas : Measurable[histSigma m₀ ξ U'] (ξ a) :=
    Measurable.of_comap_le (le_sup_of_le_right
      (le_biSup (fun u ↦ MeasurableSpace.comap (ξ u) inferInstance) ha))
  have hpair_meas : Measurable[histSigma m₀ ξ U'] (fun ω ↦ (w ω, ξ a ω)) :=
    hw_mono.measurable.prodMk hξ_meas
  have hg_step : StronglyMeasurable[histSigma m₀ ξ U'] (fun ω ↦ g (w ω) (ξ a ω) lam) :=
    hg_meas.comp_measurable hpair_meas
  exact hw_mono.sub (hg_step.const_smul α)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma stronglyMeasurable_comap_self {w₀ : Ω → E} (hw₀ : StronglyMeasurable w₀) :
    StronglyMeasurable[MeasurableSpace.comap w₀ inferInstance] w₀ :=
  stronglyMeasurable_iff_measurable_separable.mpr
    ⟨Measurable.of_comap_le le_rfl, hw₀.isSeparable_range⟩

/-- **SGD trajectory $L^2$ and bounded-variance bridge (`iclr2021_conference.tex:114-117, 257-268,
611-615, 651-656`)**:
for an SGD trajectory `sgdIter g α lam w₀ ξ` of length $t$, if $w_0 \in L^2(P)$ is strongly
measurable, the noise variables $\{\xi_s\}_{s < t}$ are measurable and mutually independent,
$w_0$ is independent of $(\xi_s)_{s < t}$, each $\xi_s$ obeys Assumption 3.5
(`HasBoundedGradVariance` on $P \circ \xi_s^{-1}$), $w \mapsto f(w, \lambda)$ has
$L$-Lipschitz gradient, and $(x, y) \mapsto g(x, y, \lambda)$ is strongly measurable, then
every iterate $w_s$ ($s \le t$) lies in $L^2(P)$ and every step $s < t$ satisfies
`HasStepBoundedVariance`. -/
theorem sgdIter_memLp_and_stepBoundedVariance {P : Measure Ω} [IsProbabilityMeasure P]
    {L σSq : ℝ} {f : E → EuclideanSpace ℝ (Fin z) → ℝ}
    {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} (α : ℝ)
    {lam : EuclideanSpace ℝ (Fin z)} (hlam : lam ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) {w₀ : Ω → E} {ξ : ℕ → Ω → Ξ} {t : ℕ}
    (hw₀_meas : StronglyMeasurable w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hξ_meas : ∀ s < t, Measurable (ξ s))
    (hg_meas : StronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 lam))
    (hξ_indep : ProbabilityTheory.iIndepFun (fun s : Fin t ↦ ξ s) P)
    (hw₀_indep : ProbabilityTheory.IndepFun w₀ (fun ω (s : Fin t) ↦ ξ s ω) P)
    (hbv : ∀ s < t, HasBoundedGradVariance (P.map (ξ s)) g gradF σSq) :
    (∀ s ≤ t, MemLp (sgdIter g α lam w₀ ξ s) 2 P) ∧
    (∀ s < t, HasStepBoundedVariance P f gradF g α lam
      (sgdIter g α lam w₀ ξ s) (ξ s) σSq) := by
  have hm₀ : MeasurableSpace.comap w₀ inferInstance ≤ m := hw₀_meas.measurable.comap_le
  let ξ' : Fin t → Ω → Ξ := fun s ↦ ξ s.1
  have hξ' : ∀ s : Fin t, Measurable[m] (ξ' s) := fun s ↦ hξ_meas s.1 s.2
  have h_indep : ProbabilityTheory.iIndep
      (Option.elim · (MeasurableSpace.comap w₀ inferInstance)
        (fun s ↦ MeasurableSpace.comap (ξ' s) inferInstance)) P :=
    iIndep_option_of_indepFun hξ_indep hw₀_indep
  let U : ℕ → Set (Fin t) := fun s ↦ {u : Fin t | (u : ℕ) < s}
  have hmain : ∀ s ≤ t,
      StronglyMeasurable[histSigma (MeasurableSpace.comap w₀ inferInstance) ξ' (U s)]
        (sgdIter g α lam w₀ ξ s) ∧
      MemLp (sgdIter g α lam w₀ ξ s) 2 P := by
    intro s hs
    induction s with
    | zero =>
      refine ⟨(stronglyMeasurable_comap_self hw₀_meas).mono le_sup_left, hw₀_L2⟩
    | succ s ih =>
      have hs_lt : s < t := hs
      obtain ⟨ih_meas, ih_L2⟩ := ih hs_lt.le
      let a : Fin t := ⟨s, hs_lt⟩
      have ha_not : a ∉ U s := by simp [U, a]
      have hindep : sgdIter g α lam w₀ ξ s ⟂ᵢ[P] ξ s :=
        indepFun_of_stronglyMeasurable_histSigma _ hm₀ hξ' h_indep ha_not ih_meas
      have hg_L2 : MemLp (fun ω ↦ g (sgdIter g α lam w₀ ξ s ω) (ξ s ω) lam) 2 P :=
        memLp_stochGrad_of_indepFun hlam (hsmooth.2 lam hlam) (hbv s hs_lt) ih_L2
          (hξ_meas s hs_lt).aemeasurable hg_meas.aestronglyMeasurable hindep
      have hU_sub : U s ⊆ U (s + 1) := fun u hu ↦ by
        simp only [U, Set.mem_ofPred_eq] at hu ⊢; omega
      have ha_mem : a ∈ U (s + 1) := by simp [U, a]
      have hnext_meas :
          StronglyMeasurable[histSigma (MeasurableSpace.comap w₀ inferInstance) ξ' (U (s + 1))]
            (sgdIter g α lam w₀ ξ (s + 1)) :=
        sgdStep_stronglyMeasurable_histSigma _ hU_sub ha_mem ih_meas hg_meas
      exact ⟨hnext_meas, ih_L2.sub (hg_L2.const_smul α)⟩
  refine ⟨fun s hs ↦ (hmain s hs).2, fun s hs ↦ ?_⟩
  obtain ⟨hmeas_s, hL2_s⟩ := hmain s hs.le
  have ha_not : (⟨s, hs⟩ : Fin t) ∉ U s := by simp [U]
  have hindep : sgdIter g α lam w₀ ξ s ⟂ᵢ[P] ξ s :=
    indepFun_of_stronglyMeasurable_histSigma _ hm₀ hξ' h_indep ha_not hmeas_s
  exact hasStepBoundedVariance_of_indepFun α hlam (hsmooth.2 lam hlam)
    (hbv s hs) hL2_s (hξ_meas s hs).aemeasurable hg_meas.aestronglyMeasurable hindep

private def hsgdHistSet (n k i s : ℕ) : Set (Fin n × Fin k) :=
  {p : Fin n × Fin k | (p.1 : ℕ) < i ∨ ((p.1 : ℕ) = i ∧ (p.2 : ℕ) < s)}

private lemma hsgdHistSet_subset_succ {n k i s : ℕ} :
    hsgdHistSet n k i s ⊆ hsgdHistSet n k i (s + 1) := by
  intro p hp
  rcases hp with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, Nat.lt_succ_of_lt h2⟩

private lemma hsgdHistSet_at_k_eq {n k i : ℕ} :
    hsgdHistSet n k i k = hsgdHistSet n k (i + 1) 0 := by
  ext p
  simp only [hsgdHistSet, Set.mem_ofPred_eq, Nat.not_lt_zero, and_false, or_false]
  constructor
  · rintro (h | ⟨rfl, _⟩) <;> omega
  · intro h
    by_cases heq : (p.1 : ℕ) = i
    · exact Or.inr ⟨heq, p.2.2⟩
    · exact Or.inl (by omega)

/-- **H-SGD trajectory $L^2$, bounded-variance, and objective integrability bridge
(`iclr2021_conference.tex:204, 257-268, 611-615, 651-656`)**:
for $n$ outer homotopy stages of $k$ inner SGD steps along $(\lambda_i)_{i \le n} \subseteq
[0, 1]^z$, under `HasParamLipschitzGrad`, `HasBoundedGradVariance` on each $P \circ
(\xi_s^i)^{-1}$, measurability and mutual independence of $(\xi_s^i)_{i < n, s < k}$, and
independence of $w_0 \in L^2(P)$ from the noise table, every outer and inner iterate lies in
$L^2(P)$, every inner step obeys `HasStepBoundedVariance`, and $w \mapsto f(w, \lambda_i)$
(resp. $f(w, \lambda_{i+1})$) is $P$-integrable along `hsgdIter`. -/
theorem hsgdIter_memLp_and_stepBoundedVariance {P : Measure Ω} [IsProbabilityMeasure P]
    {L σSq : ℝ} {f : E → EuclideanSpace ℝ (Fin z) → ℝ}
    {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} (α : ℝ) (k n : ℕ)
    {lam : ℕ → EuclideanSpace ℝ (Fin z)}
    (hlam : ∀ i ≤ n, lam i ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) {w₀ : Ω → E} {ξ : ℕ → ℕ → Ω → Ξ}
    (hw₀_meas : StronglyMeasurable w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hξ_meas : ∀ i < n, ∀ s < k, Measurable (ξ i s))
    (hg_meas : ∀ i < n, StronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 (lam (i + 1))))
    (hξ_indep : ProbabilityTheory.iIndepFun (fun p : Fin n × Fin k ↦ ξ p.1 p.2) P)
    (hw₀_indep : ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin n × Fin k) ↦ ξ p.1 p.2 ω) P)
    (hbv : ∀ i < n, ∀ s < k, HasBoundedGradVariance (P.map (ξ i s)) g gradF σSq) :
    (∀ i ≤ n, MemLp (hsgdIter g α k lam w₀ ξ i) 2 P) ∧
    (∀ i < n, ∀ s ≤ k, MemLp (hsgdInnerIter g α k lam w₀ ξ i s) 2 P) ∧
    (∀ i < n, ∀ s < k, HasStepBoundedVariance P f gradF g α (lam (i + 1))
      (hsgdInnerIter g α k lam w₀ ξ i s) (ξ i s) σSq) ∧
    (∀ i ≤ n, Integrable (fun ω ↦ f (hsgdIter g α k lam w₀ ξ i ω) (lam i)) P) ∧
    (∀ i < n, Integrable (fun ω ↦ f (hsgdIter g α k lam w₀ ξ i ω) (lam (i + 1))) P) := by
  have hm₀ : MeasurableSpace.comap w₀ inferInstance ≤ m := hw₀_meas.measurable.comap_le
  let ξ' : Fin n × Fin k → Ω → Ξ := fun p ↦ ξ p.1.1 p.2.1
  have hξ' : ∀ p : Fin n × Fin k, Measurable[m] (ξ' p) :=
    fun p ↦ hξ_meas p.1.1 p.1.2 p.2.1 p.2.2
  have h_indep : ProbabilityTheory.iIndep
      (Option.elim · (MeasurableSpace.comap w₀ inferInstance)
        (fun p ↦ MeasurableSpace.comap (ξ' p) inferInstance)) P :=
    iIndep_option_of_indepFun hξ_indep hw₀_indep
  have hinner_step : ∀ {i : ℕ} (hi : i < n) {s : ℕ} (hs : s < k),
      StronglyMeasurable[histSigma (MeasurableSpace.comap w₀ inferInstance) ξ'
          (hsgdHistSet n k i s)]
        (hsgdInnerIter g α k lam w₀ ξ i s) ∧
      MemLp (hsgdInnerIter g α k lam w₀ ξ i s) 2 P →
      StronglyMeasurable[histSigma (MeasurableSpace.comap w₀ inferInstance) ξ'
          (hsgdHistSet n k i (s + 1))]
        (hsgdInnerIter g α k lam w₀ ξ i (s + 1)) ∧
      MemLp (hsgdInnerIter g α k lam w₀ ξ i (s + 1)) 2 P := by
    intro i hi s hs ⟨ihs_meas, ihs_L2⟩
    let a : Fin n × Fin k := (⟨i, hi⟩, ⟨s, hs⟩)
    have ha_not : a ∉ hsgdHistSet n k i s := by simp [hsgdHistSet, a]
    have hindep : hsgdInnerIter g α k lam w₀ ξ i s ⟂ᵢ[P] ξ i s :=
      indepFun_of_stronglyMeasurable_histSigma _ hm₀ hξ' h_indep ha_not ihs_meas
    have hg_L2 :
        MemLp (fun ω ↦ g (hsgdInnerIter g α k lam w₀ ξ i s ω) (ξ i s ω) (lam (i + 1))) 2 P :=
      memLp_stochGrad_of_indepFun (hlam (i + 1) hi)
        (hsmooth.2 (lam (i + 1)) (hlam (i + 1) hi)) (hbv i hi s hs)
        ihs_L2 (hξ_meas i hi s hs).aemeasurable (hg_meas i hi).aestronglyMeasurable hindep
    have ha_mem : a ∈ hsgdHistSet n k i (s + 1) := Or.inr ⟨rfl, Nat.lt_succ_self s⟩
    have hstep_meas :
        StronglyMeasurable[histSigma (MeasurableSpace.comap w₀ inferInstance) ξ'
            (hsgdHistSet n k i (s + 1))]
          (hsgdInnerIter g α k lam w₀ ξ i (s + 1)) :=
      sgdStep_stronglyMeasurable_histSigma (α := α) _
        (hsgdHistSet_subset_succ (n := n) (k := k) (i := i) (s := s))
        ha_mem ihs_meas (hg_meas i hi)
    exact ⟨hstep_meas, ihs_L2.sub (hg_L2.const_smul α)⟩
  have houter : ∀ i ≤ n,
      StronglyMeasurable[histSigma (MeasurableSpace.comap w₀ inferInstance) ξ'
          (hsgdHistSet n k i 0)]
        (hsgdIter g α k lam w₀ ξ i) ∧
      MemLp (hsgdIter g α k lam w₀ ξ i) 2 P := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨(stronglyMeasurable_comap_self hw₀_meas).mono le_sup_left, hw₀_L2⟩
    | succ i ih =>
      have hi_lt : i < n := hi
      obtain ⟨ih_meas, ih_L2⟩ := ih hi_lt.le
      have hinner : ∀ s ≤ k,
          StronglyMeasurable[histSigma (MeasurableSpace.comap w₀ inferInstance) ξ'
              (hsgdHistSet n k i s)]
            (hsgdInnerIter g α k lam w₀ ξ i s) ∧
          MemLp (hsgdInnerIter g α k lam w₀ ξ i s) 2 P := by
        intro s hs
        induction s with
        | zero =>
          simpa only [hsgdInnerIter_zero] using ⟨ih_meas, ih_L2⟩
        | succ s ihs =>
          exact hinner_step hi_lt hs (ihs (Nat.le_of_succ_le hs))
      obtain ⟨hk_meas, hk_L2⟩ := hinner k le_rfl
      rw [hsgdHistSet_at_k_eq] at hk_meas
      simpa only [hsgdInnerIter_at_k] using ⟨hk_meas, hk_L2⟩
  have hinner_all : ∀ i < n, ∀ s ≤ k,
      StronglyMeasurable[histSigma (MeasurableSpace.comap w₀ inferInstance) ξ'
          (hsgdHistSet n k i s)]
        (hsgdInnerIter g α k lam w₀ ξ i s) ∧
      MemLp (hsgdInnerIter g α k lam w₀ ξ i s) 2 P := by
    intro i hi s hs
    obtain ⟨hi_meas, hi_L2⟩ := houter i hi.le
    induction s with
    | zero => simpa only [hsgdInnerIter_zero] using ⟨hi_meas, hi_L2⟩
    | succ s ihs =>
      exact hinner_step hi hs (ihs (Nat.le_of_succ_le hs))
  refine ⟨fun i hi ↦ (houter i hi).2, fun i hi s hs ↦ (hinner_all i hi s hs).2, ?_, ?_, ?_⟩
  · intro i hi s hs
    obtain ⟨hmeas_is, hL2_is⟩ := hinner_all i hi s hs.le
    let a : Fin n × Fin k := (⟨i, hi⟩, ⟨s, hs⟩)
    have ha_not : a ∉ hsgdHistSet n k i s := by simp [hsgdHistSet, a]
    have hindep : hsgdInnerIter g α k lam w₀ ξ i s ⟂ᵢ[P] ξ i s :=
      indepFun_of_stronglyMeasurable_histSigma _ hm₀ hξ' h_indep ha_not hmeas_is
    exact hasStepBoundedVariance_of_indepFun α (hlam (i + 1) hi)
      (hsmooth.2 (lam (i + 1)) (hlam (i + 1) hi)) (hbv i hi s hs)
      hL2_is (hξ_meas i hi s hs).aemeasurable (hg_meas i hi).aestronglyMeasurable hindep
  · intro i hi
    exact integrable_of_hasLipschitzGrad (hsmooth.2 (lam i) (hlam i hi)) (houter i hi).2
  · intro i hi
    exact integrable_of_hasLipschitzGrad (hsmooth.2 (lam (i + 1)) (hlam (i + 1) hi))
      (houter i hi.le).2

end FiltrationAndTrajectories

end Papers.arxiv_2011_10298

end
