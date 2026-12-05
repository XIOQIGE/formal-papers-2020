module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Timsit, "Moduli of Legendrian
   foliations and quadratic differentials in the Heisenberg group", arXiv:2012.02694,
   https://arxiv.org/abs/2012.02694, DOI: https://doi.org/10.2140/pjm.2021.314.233. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.CRManifold.KoranyiInversion
public import Papers.arxiv_2012_02694.HeisenbergFoliationModulus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Prescribed Legendrian Trajectories, `B_{2,H}` Scaling, and Uniqueness

Formalization of the general strategy for prescribing Legendrian horizontal trajectories, the
`heisenbergB2` scaling identity, uniqueness up to a positive constant in `ker B_{2,H}`, and the
Heisenberg Darboux box `4`-modulus witness from Section 2.3 of Robin Timsit, *Moduli of Legendrian
foliations and quadratic differentials in the Heisenberg group* (`arXiv:2012.02694`):

1. **Prescribed Legendrian foliation family** (`General strategy`): `prescribedFoliationQD`,
   `deriv_zCoord_foliation_ne_zero`, `isHeisenbergHorizontalTrajectoryOn_foliation_iff_exists_pos`,
   `contMDiffOn_prescribedFoliationQD`, `exists_pos_real_smul_of_same_trajectories`.
2. **`B_{2,H}` scaling and uniqueness up to a positive constant**: `heisenbergB2_real_smul`,
   `is_const_of_heisenbergB2_real_smul_eq_zero`,
   `exists_pos_const_eq_of_same_trajectories_of_heisenbergB2_eq_zero`.
3. **Intended-domain Heisenberg Darboux box witness**: `heisenbergBoxDiffeomorph`,
   `heisenbergModulus4_heisenbergBox`, `heisenbergBox_foliation_nonvacuity`.

## Main declarations

* `Papers.arxiv_2012_02694.prescribedFoliationQD`,
  `Papers.arxiv_2012_02694.deriv_zCoord_foliation_ne_zero`,
  `Papers.arxiv_2012_02694.isHeisenbergHorizontalTrajectoryOn_foliation_iff_exists_pos`,
  `Papers.arxiv_2012_02694.contMDiffOn_prescribedFoliationQD`,
  `Papers.arxiv_2012_02694.exists_pos_real_smul_of_same_trajectories`.
* `Papers.arxiv_2012_02694.heisenbergB2_real_smul`,
  `Papers.arxiv_2012_02694.is_const_of_heisenbergB2_real_smul_eq_zero`,
  `Papers.arxiv_2012_02694.exists_pos_const_eq_of_same_trajectories_of_heisenbergB2_eq_zero`.
* `Papers.arxiv_2012_02694.heisenbergBoxDiffeomorph`,
  `Papers.arxiv_2012_02694.heisenbergModulus4_heisenbergBox`,
  `Papers.arxiv_2012_02694.heisenbergBox_foliation_nonvacuity`.

## Source correspondence

* `main.tex`: Section 2.3 *General strategy* and *Remark*
  (lines 547–557).

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2012_02694

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal Manifold NNReal Real

local notation:max "Param3" => ℝ × (ℝ × ℝ)
local notation:max "Euclid3" => EuclideanSpace ℝ (Fin 3)
local notation:max "H1" => CRHeisenberg 1
local notation "FoliationDiffeo" => PartialDiffeomorph 𝓘(ℝ, Param3) 𝓘(ℝ, Euclid3) Param3 H1

/-! ### Prescribed Legendrian foliation family -/

/-- The quadratic differential `q_f(x) = f(x) / ((∂_s Φ₁)(Φ⁻¹(x)))²` associated with a `C^2`
foliation `Φ` and a real-valued weight `f : CRHeisenberg 1 → ℝ`. -/
def prescribedFoliationQD
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2)
    (f : CRHeisenberg 1 → ℝ) (x : CRHeisenberg 1) : ℂ :=
  (f x : ℂ) / (deriv (fun τ ↦ (Φ (τ, (Φ.symm x).2)).zCoord) (Φ.symm x).1) ^ 2

/-- Definitional unfolding of `prescribedFoliationQD`. -/
theorem prescribedFoliationQD_def
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2)
    (f : CRHeisenberg 1 → ℝ) :
    prescribedFoliationQD Φ f = fun x ↦
      (f x : ℂ) / (deriv (fun τ ↦ (Φ (τ, (Φ.symm x).2)).zCoord) (Φ.symm x).1) ^ 2 := rfl

/-- Pointwise evaluation of `prescribedFoliationQD`. -/
theorem prescribedFoliationQD_apply
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2)
    (f : CRHeisenberg 1 → ℝ) (x : CRHeisenberg 1) :
    prescribedFoliationQD Φ f x =
      (f x : ℂ) / (deriv (fun τ ↦ (Φ (τ, (Φ.symm x).2)).zCoord) (Φ.symm x).1) ^ 2 := rfl

/-- Evaluation of `prescribedFoliationQD Φ f` at `Φ (s, p)` for `(s, p) ∈ Φ.source`. -/
@[simp, grind =]
theorem prescribedFoliationQD_apply_of_mem_source
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2)
    (f : CRHeisenberg 1 → ℝ) {s : ℝ} {p : ℝ × ℝ} (hsp : (s, p) ∈ Φ.source) :
    prescribedFoliationQD Φ f (Φ (s, p)) =
      (f (Φ (s, p)) : ℂ) / (deriv (fun τ ↦ (Φ (τ, p)).zCoord) s) ^ 2 := by
  rw [prescribedFoliationQD_apply, show Φ.symm (Φ (s, p)) = (s, p) from Φ.left_inv hsp]

/-- Along any Legendrian leaf of a `C^2` foliation diffeomorphism `Φ`, the horizontal tangent
velocity `∂_s Φ₁(s, p)` is nonzero at every `(s, p) ∈ Φ.source`. -/
theorem deriv_zCoord_foliation_ne_zero
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2)
    {s : ℝ} {p : ℝ × ℝ} (hsp : (s, p) ∈ Φ.source)
    (hleg : deriv (fun τ ↦ (Φ (τ, p)).vert) s =
      -2 * (star (Φ (s, p)).zCoord * deriv (fun τ ↦ (Φ (τ, p)).zCoord) s).im) :
    deriv (fun τ ↦ (Φ (τ, p)).zCoord) s ≠ 0 := by
  intro h0
  have hΦ_diff : DifferentiableAt ℝ (CRHeisenberg.euclidCoords 1 ∘ Φ) (s, p) :=
    (((CRHeisenberg.contMDiff_euclidCoords 1 2).contMDiffAt.comp (s, p)
      (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hsp))).contDiffAt).differentiableAt
      two_ne_zero
  have hJ := heisenbergFoliationJacobian_eq_neg_im hΦ_diff hleg
  rw [h0, star_zero, zero_mul, zero_im, neg_zero] at hJ
  exact heisenbergFoliationJacobian_ne_zero_of_mem_source two_ne_zero Φ hsp hJ

/-- **Exact characterization of quadratic differentials with prescribed Legendrian horizontal
trajectories**: for a `C^2` Legendrian foliation `Φ : I × Λ → Ω`, every leaf `s ↦ Φ(s, p)` (`p ∈ Λ`)
is a horizontal trajectory of `q` on `I` if and only if `q` agrees on `Ω` with
`prescribedFoliationQD Φ f` for some strictly positive weight `f : CRHeisenberg 1 → ℝ` on `Ω`. -/
theorem isHeisenbergHorizontalTrajectoryOn_foliation_iff_exists_pos
    {I : Set ℝ} {Λ : Set (ℝ × ℝ)} {Ω : Set (CRHeisenberg 1)}
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2)
    (hsrc : Φ.source = I ×ˢ Λ) (htgt : Φ.target = Ω)
    (hleg : ∀ p ∈ Λ, CRHeisenberg.IsAnalyticLegendrianOn I (fun s ↦ Φ (s, p)))
    (q : CRHeisenberg 1 → ℂ) :
    (∀ p ∈ Λ, IsHeisenbergHorizontalTrajectoryOn q I (fun s ↦ Φ (s, p))) ↔
      ∃ f : CRHeisenberg 1 → ℝ, (∀ x ∈ Ω, 0 < f x) ∧
        ∀ x ∈ Ω, q x = prescribedFoliationQD Φ f x := by
  constructor
  · intro hΓ
    refine ⟨fun x ↦
      (q x * (deriv (fun τ ↦ (Φ (τ, (Φ.symm x).2)).zCoord) (Φ.symm x).1) ^ 2).re,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hmem : Φ.symm x ∈ I ×ˢ Λ := hsrc ▸ Φ.map_target (htgt ▸ hx)
      have hΦx : Φ ((Φ.symm x).1, (Φ.symm x).2) = x := Φ.right_inv (htgt ▸ hx)
      have hre := ((hΓ (Φ.symm x).2 hmem.2).2 (Φ.symm x).1 hmem.1).2
      dsimp only [Function.comp_def] at hre
      rwa [hΦx] at hre
    · have hmem : Φ.symm x ∈ I ×ˢ Λ := hsrc ▸ Φ.map_target (htgt ▸ hx)
      have hΦx : Φ ((Φ.symm x).1, (Φ.symm x).2) = x := Φ.right_inv (htgt ▸ hx)
      set s := (Φ.symm x).1
      set p := (Φ.symm x).2
      set zs := deriv (fun τ ↦ (Φ (τ, p)).zCoord) s
      have hzs_ne : zs ≠ 0 :=
        ((hΓ p hmem.2).deriv_zCoord_ne_zero_and_apply_ne_zero hmem.1).1
      have him := ((hΓ p hmem.2).2 s hmem.1).1
      dsimp only [Function.comp_def] at him
      rw [hΦx] at him
      have hw : q x * zs ^ 2 = ((q x * zs ^ 2).re : ℂ) :=
        Complex.ext rfl (by simpa using him)
      rw [prescribedFoliationQD_apply, ← hw, mul_div_cancel_right₀ _ (pow_ne_zero 2 hzs_ne)]
  · rintro ⟨f, hf_pos, hq_eq⟩ p hp
    refine ⟨hleg p hp, fun s hs ↦ ?_⟩
    have hsp : (s, p) ∈ Φ.source := hsrc ▸ ⟨hs, hp⟩
    have hx : Φ (s, p) ∈ Ω := htgt ▸ Φ.map_source hsp
    have hzs_ne : deriv (fun τ ↦ (Φ (τ, p)).zCoord) s ≠ 0 :=
      deriv_zCoord_foliation_ne_zero Φ hsp ((hleg p hp).2.2 s hs)
    have hval : q (Φ (s, p)) * (deriv (CRHeisenberg.zCoord ∘ fun τ ↦ Φ (τ, p)) s) ^ 2 =
        (f (Φ (s, p)) : ℂ) := by
      dsimp only [Function.comp_def]
      rw [hq_eq (Φ (s, p)) hx, prescribedFoliationQD_apply_of_mem_source Φ f hsp,
        div_mul_cancel₀ _ (pow_ne_zero 2 hzs_ne)]
    rw [hval]
    exact ⟨Complex.ofReal_im _, by simpa using hf_pos (Φ (s, p)) hx⟩

private lemma contDiffAt_div_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {f g : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) (hg_ne : g x ≠ 0) :
    ContDiffAt ℝ k (fun y ↦ f y / g y) x := by
  have hns : ContDiff ℝ k Complex.normSq := by
    rw [show (Complex.normSq : ℂ → ℝ) = fun z ↦ z.re * z.re + z.im * z.im from
      funext Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)).of_le le_top
  have hinv_re : ContDiffAt ℝ k (fun y ↦ (1 : ℝ) / Complex.normSq (g y)) x :=
    contDiffAt_const.div (hns.contDiffAt.comp x hg) (Complex.normSq_pos.mpr hg_ne).ne'
  have hinv : ContDiffAt ℝ k (fun y ↦ (((1 : ℝ) / Complex.normSq (g y) : ℝ) : ℂ) *
      Complex.conjCLE (g y)) x :=
    ((Complex.ofRealCLM.contDiff.of_le le_top).contDiffAt.comp x hinv_re).mul
      ((Complex.conjCLE.contDiff.of_le le_top).contDiffAt.comp x hg)
  have heq : (fun y ↦ f y / g y) = fun y ↦
      f y * ((((1 : ℝ) / Complex.normSq (g y) : ℝ) : ℂ) * Complex.conjCLE (g y)) := by
    ext y; dsimp only [Complex.conjCLE_apply]
    by_cases hy : g y = 0
    · simp [hy]
    · have hny : (Complex.normSq (g y) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hy).ne'
      rw [Complex.ofReal_div, Complex.ofReal_one, one_div_mul_eq_div, mul_div_assoc',
        div_eq_div_iff hy hny]
      linear_combination f y * (Complex.mul_conj (g y)).symm
  rw [heq]; exact hf.mul hinv

/-- For a `C^2` Legendrian foliation `Φ : I × Λ → Ω` and a `C^1` weight `f` on `Ω`,
`prescribedFoliationQD Φ f` is `C^1` on `Ω`. -/
theorem contMDiffOn_prescribedFoliationQD {I : Set ℝ} {Λ : Set (ℝ × ℝ)}
    {Ω : Set (CRHeisenberg 1)}
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2)
    (hsrc : Φ.source = I ×ˢ Λ) (htgt : Φ.target = Ω)
    (hleg : ∀ p ∈ Λ, CRHeisenberg.IsAnalyticLegendrianOn I (fun s ↦ Φ (s, p)))
    {f : CRHeisenberg 1 → ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) 1 f Ω) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) 1 (prescribedFoliationQD Φ f) Ω := by
  have hΩ_open : IsOpen Ω := htgt ▸ Φ.open_target
  let vecEs : Param3 := (1, (0, 0))
  let Zs : Param3 → ℂ := fun sp ↦ fderiv ℝ (CRHeisenberg.zCoord ∘ Φ) sp vecEs
  have hZs_eq : ∀ sp ∈ Φ.source,
      deriv (fun τ ↦ (Φ (τ, sp.2)).zCoord) sp.1 = Zs sp := fun sp hsp ↦ by
    have hc2 : ContDiffAt ℝ 2 (CRHeisenberg.zCoord ∘ Φ) sp :=
      (CRHeisenberg.contMDiff_zCoord.contMDiffAt.comp sp
        (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hsp))).contDiffAt
    have hslice : HasDerivAt (fun τ : ℝ ↦ (τ, sp.2)) vecEs sp.1 :=
      (hasDerivAt_id sp.1).prodMk (hasDerivAt_const sp.1 sp.2)
    exact ((hc2.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt sp.1 hslice).deriv
  intro x hx
  have hmem_src : Φ.symm x ∈ Φ.source := Φ.map_target (htgt ▸ hx)
  have hmem : Φ.symm x ∈ I ×ˢ Λ := hsrc ▸ hmem_src
  have hc2_z : ContDiffAt ℝ 2 (CRHeisenberg.zCoord ∘ Φ) (Φ.symm x) :=
    (CRHeisenberg.contMDiff_zCoord.contMDiffAt.comp (Φ.symm x)
      (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hmem_src))).contDiffAt
  have hZs_c1 : ContDiffAt ℝ 1 Zs (Φ.symm x) :=
    (hc2_z.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := vecEs))
  have hΨ_e : ContDiffAt ℝ 1 (Φ.symm ∘ (CRHeisenberg.euclidCoords 1).symm)
      (CRHeisenberg.euclidCoords 1 x) :=
    (CRHeisenberg.contMDiffAt_iff_contDiffAt_euclidCoords (n := 1)).mp
      ((Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds (htgt ▸ hx))).of_le one_le_two)
  have hf_e : ContDiffAt ℝ 1 (fun v ↦ ((f ((CRHeisenberg.euclidCoords 1).symm v) : ℝ) : ℂ))
      (CRHeisenberg.euclidCoords 1 x) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _
      ((CRHeisenberg.contMDiffAt_iff_contDiffAt_euclidCoords (n := 1)).mp
        (hf.contMDiffAt (hΩ_open.mem_nhds hx)))
  have hden_e : ContDiffAt ℝ 1
      (fun v ↦ (Zs (Φ.symm ((CRHeisenberg.euclidCoords 1).symm v))) ^ 2)
      (CRHeisenberg.euclidCoords 1 x) :=
    (ContDiffAt.comp (CRHeisenberg.euclidCoords 1 x) (by simpa using hZs_c1) hΨ_e).pow 2
  have hzs_ne : Zs (Φ.symm x) ≠ 0 := by
    rw [← hZs_eq (Φ.symm x) hmem_src]
    exact deriv_zCoord_foliation_ne_zero Φ hmem_src
      ((hleg (Φ.symm x).2 hmem.2).2.2 (Φ.symm x).1 hmem.1)
  have hden_ne : (Zs (Φ.symm ((CRHeisenberg.euclidCoords 1).symm
      (CRHeisenberg.euclidCoords 1 x)))) ^ 2 ≠ 0 := by
    rw [(CRHeisenberg.euclidCoords 1).symm_apply_apply]; exact pow_ne_zero 2 hzs_ne
  have hquot_e : ContDiffAt ℝ 1 (prescribedFoliationQD Φ f ∘ (CRHeisenberg.euclidCoords 1).symm)
      (CRHeisenberg.euclidCoords 1 x) := by
    refine (contDiffAt_div_complex hf_e hden_e hden_ne).congr_of_eventuallyEq ?_
    filter_upwards [((CRHeisenberg.euclidCoords 1).symm.continuous.continuousAt.preimage_mem_nhds
      (by rw [(CRHeisenberg.euclidCoords 1).symm_apply_apply]; exact hΩ_open.mem_nhds hx))]
      with v hv
    have hv_src : Φ.symm ((CRHeisenberg.euclidCoords 1).symm v) ∈ Φ.source :=
      Φ.map_target (htgt ▸ hv)
    dsimp only [Function.comp_apply, prescribedFoliationQD]
    rw [hZs_eq _ hv_src]
  exact ((CRHeisenberg.contMDiffAt_iff_contDiffAt_euclidCoords (n := 1)).mpr
    hquot_e).contMDiffWithinAt

/-- **Positive real proportionality of quadratic differentials sharing horizontal trajectories**:
if `q, q'` are `C^k` on `Ω` and both have every leaf of a `C^2` foliation `Φ : I × Λ → Ω` as a
horizontal trajectory, then there exists a `C^k` function `f : CRHeisenberg 1 → ℝ`, unique on `Ω`,
such that `0 < f x` and `q' x = (f x : ℂ) * q x` for all `x ∈ Ω`. -/
theorem exists_pos_real_smul_of_same_trajectories {I : Set ℝ} {Λ : Set (ℝ × ℝ)}
    {Ω : Set (CRHeisenberg 1)} {k : WithTop ℕ∞}
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2)
    (hsrc : Φ.source = I ×ˢ Λ) (htgt : Φ.target = Ω)
    {q q' : CRHeisenberg 1 → ℂ}
    (hq_reg : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) k q Ω)
    (hq'_reg : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) k q' Ω)
    (hΓ : ∀ p ∈ Λ, IsHeisenbergHorizontalTrajectoryOn q I (fun s ↦ Φ (s, p)))
    (hΓ' : ∀ p ∈ Λ, IsHeisenbergHorizontalTrajectoryOn q' I (fun s ↦ Φ (s, p))) :
    ∃ f : CRHeisenberg 1 → ℝ,
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) k f Ω ∧
      (∀ x ∈ Ω, 0 < f x) ∧
      (∀ x ∈ Ω, q' x = (f x : ℂ) * q x) ∧
      ∀ g : CRHeisenberg 1 → ℝ, (∀ x ∈ Ω, q' x = (g x : ℂ) * q x) → Ω.EqOn g f := by
  have hΩ_open : IsOpen Ω := htgt ▸ Φ.open_target
  have hleg : ∀ p ∈ Λ, CRHeisenberg.IsAnalyticLegendrianOn I (fun s ↦ Φ (s, p)) :=
    fun p hp ↦ (hΓ p hp).1
  obtain ⟨u, hu_pos, hq_u⟩ :=
    (isHeisenbergHorizontalTrajectoryOn_foliation_iff_exists_pos Φ hsrc htgt hleg q).mp hΓ
  obtain ⟨u', hu'_pos, hq'_u'⟩ :=
    (isHeisenbergHorizontalTrajectoryOn_foliation_iff_exists_pos Φ hsrc htgt hleg q').mp hΓ'
  have hq_ne : ∀ x ∈ Ω, q x ≠ 0 := fun x hx ↦ by
    have hmem : Φ.symm x ∈ I ×ˢ Λ := hsrc ▸ Φ.map_target (htgt ▸ hx)
    have hΦx : Φ ((Φ.symm x).1, (Φ.symm x).2) = x := Φ.right_inv (htgt ▸ hx)
    exact hΦx ▸ ((hΓ (Φ.symm x).2 hmem.2).deriv_zCoord_ne_zero_and_apply_ne_zero hmem.1).2
  let f : CRHeisenberg 1 → ℝ := fun x ↦ (q' x / q x).re
  have hdiv_eq : ∀ x ∈ Ω, q' x / q x = ((u' x / u x : ℝ) : ℂ) := fun x hx ↦ by
    have hmem_src : Φ.symm x ∈ Φ.source := Φ.map_target (htgt ▸ hx)
    have hmem : Φ.symm x ∈ I ×ˢ Λ := hsrc ▸ hmem_src
    have hzs2_ne : (deriv (fun τ ↦ (Φ (τ, (Φ.symm x).2)).zCoord) (Φ.symm x).1) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (deriv_zCoord_foliation_ne_zero Φ hmem_src
        ((hleg (Φ.symm x).2 hmem.2).2.2 (Φ.symm x).1 hmem.1))
    rw [hq'_u' x hx, hq_u x hx, prescribedFoliationQD_apply, prescribedFoliationQD_apply,
      div_div_div_cancel_right₀ hzs2_ne, Complex.ofReal_div]
  have hf_eq : ∀ x ∈ Ω, f x = u' x / u x := fun x hx ↦ by
    dsimp only [f]; rw [hdiv_eq x hx, Complex.ofReal_re]
  have hf_smul : ∀ x ∈ Ω, q' x = (f x : ℂ) * q x := fun x hx ↦ by
    rw [hf_eq x hx, ← hdiv_eq x hx, div_mul_cancel₀ _ (hq_ne x hx)]
  have hf_reg : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℝ) k f Ω := fun x hx ↦ by
    have hq'_e : ContDiffAt ℝ k (q' ∘ (CRHeisenberg.euclidCoords 1).symm)
        (CRHeisenberg.euclidCoords 1 x) :=
      (CRHeisenberg.contMDiffAt_iff_contDiffAt_euclidCoords (n := 1)).mp
        (hq'_reg.contMDiffAt (hΩ_open.mem_nhds hx))
    have hq_e : ContDiffAt ℝ k (q ∘ (CRHeisenberg.euclidCoords 1).symm)
        (CRHeisenberg.euclidCoords 1 x) :=
      (CRHeisenberg.contMDiffAt_iff_contDiffAt_euclidCoords (n := 1)).mp
        (hq_reg.contMDiffAt (hΩ_open.mem_nhds hx))
    have hq_e_ne : (q ∘ (CRHeisenberg.euclidCoords 1).symm)
        (CRHeisenberg.euclidCoords 1 x) ≠ 0 := by simp [hq_ne x hx]
    have hf_e : ContDiffAt ℝ k (f ∘ (CRHeisenberg.euclidCoords 1).symm)
        (CRHeisenberg.euclidCoords 1 x) :=
      (Complex.reCLM.contDiff.of_le le_top).contDiffAt.comp _
        (contDiffAt_div_complex hq'_e hq_e hq_e_ne)
    exact ((CRHeisenberg.contMDiffAt_iff_contDiffAt_euclidCoords (n := 1)).mpr
      hf_e).contMDiffWithinAt
  refine ⟨f, hf_reg, fun x hx ↦ by rw [hf_eq x hx]; exact div_pos (hu'_pos x hx) (hu_pos x hx),
    hf_smul, fun g hg x hx ↦ Complex.ofReal_injective
      (mul_right_cancel₀ (hq_ne x hx) ((hg x hx).symm.trans (hf_smul x hx)))⟩

/-! ### `heisenbergB2` scaling identity and uniqueness in `ker B_{2,H}` -/

/-- **Scaling identity for `heisenbergB2` under multiplication by a real-valued function**:
`B_{2,H}(f q) = f^2 B_{2,H}(q) + 3 f |q|^2 Z̄ f`. -/
theorem heisenbergB2_real_smul {q : CRHeisenberg 1 → ℂ} {f : CRHeisenberg 1 → ℝ}
    {x : CRHeisenberg 1}
    (hq : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) q x)
    (hf : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) f x) :
    heisenbergB2 (fun y ↦ (f y : ℂ) * q y) x =
      (f x : ℂ) ^ 2 * heisenbergB2 q x +
        3 * (f x : ℂ) * (‖q x‖ ^ 2 : ℂ) * CRHeisenberg.crZBar1 (fun y ↦ (f y : ℂ)) x := by
  let fC : CRHeisenberg 1 → ℂ := fun y ↦ (f y : ℂ)
  have hfC : MDifferentiableAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) fC x :=
    (Complex.ofRealCLM.contDiff.contMDiff.mdifferentiable one_ne_zero _).comp x hf
  have hqb : MDifferentiableAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) ((starRingEnd ℂ) ∘ q) x :=
    (Complex.conjCLE.contDiff.contMDiff.mdifferentiable one_ne_zero _).comp x hq
  have hnorm_q : (fun y ↦ (‖q y‖ ^ 2 : ℂ)) = fun y ↦ q y * ((starRingEnd ℂ) ∘ q) y := by
    ext y; rw [Function.comp_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hnorm_diff : MDifferentiableAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) (fun y ↦ (‖q y‖ ^ 2 : ℂ)) x := by
    rw [hnorm_q]; exact hq.mul hqb
  have hfC2_diff : MDifferentiableAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) (fun y ↦ fC y ^ 2) x := by
    rw [show (fun y ↦ fC y ^ 2) = fC * fC from funext fun y ↦ sq (fC y)]; exact hfC.mul hfC
  have hnorm_fq : (fun y ↦ (‖fC y * q y‖ ^ 2 : ℂ)) =
      fun y ↦ fC y ^ 2 * (‖q y‖ ^ 2 : ℂ) := by
    ext y; dsimp only [fC]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_mul, mul_pow,
      ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  have hzb_fC2 : CRHeisenberg.crZBar1 (fun y ↦ fC y ^ 2) x =
      2 * fC x * CRHeisenberg.crZBar1 fC x := by
    rw [CRHeisenberg.crZBar1_def, CRHeisenberg.crZBar_pow 0 hfC 2, ← CRHeisenberg.crZBar1_def]
    push_cast; ring
  have hqqb : star (q x) * q x = (‖q x‖ ^ 2 : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  change heisenbergB2 (fun y ↦ fC y * q y) x =
    fC x ^ 2 * heisenbergB2 q x + 3 * fC x * (‖q x‖ ^ 2 : ℂ) * CRHeisenberg.crZBar1 fC x
  rw [heisenbergB2_apply, hnorm_fq, CRHeisenberg.crZBar1_mul hfC2_diff hnorm_diff, hzb_fC2,
    CRHeisenberg.crZBar1_mul hfC hq, heisenbergB2_apply]
  have hstar_fC : star (fC x * q x) = fC x * star (q x) := by
    dsimp only [fC]; rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [hstar_fC]
  linear_combination (fC x * CRHeisenberg.crZBar1 fC x) * hqqb

/-- On a preconnected open set `Ω ⊆ CRHeisenberg 1`, if `q` is differentiable and nonvanishing on
`Ω`, `f` is `C^2` and nonvanishing on `Ω`, and both `heisenbergB2 q` and `heisenbergB2 (f • q)`
vanish on `Ω`, then `f` is constant on `Ω`. -/
theorem is_const_of_heisenbergB2_real_smul_eq_zero {Ω : Set (CRHeisenberg 1)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {q : CRHeisenberg 1 → ℂ}
    (hq_diff : ∀ x ∈ Ω, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) q x)
    (hq_ne : ∀ x ∈ Ω, q x ≠ 0)
    {f : CRHeisenberg 1 → ℝ}
    (hf_reg : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) 2 f Ω)
    (hf_ne : ∀ x ∈ Ω, f x ≠ 0)
    (hq_B2 : ∀ x ∈ Ω, heisenbergB2 q x = 0)
    (hfq_B2 : ∀ x ∈ Ω, heisenbergB2 (fun y ↦ (f y : ℂ) * q y) x = 0) :
    ∀ x ∈ Ω, ∀ y ∈ Ω, f x = f y := by
  refine CRHeisenberg.is_const_of_contMDiffOn_two_crZBar1_eq_zero hΩ_open hΩ_conn hf_reg
    fun x hx ↦ ?_
  have hf_diff : MDifferentiableAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℝ) f x :=
    ((hf_reg.contMDiffAt (hΩ_open.mem_nhds hx)).of_le one_le_two).mdifferentiableAt one_ne_zero
  have hid := heisenbergB2_real_smul (hq_diff x hx) hf_diff
  rw [hfq_B2 x hx, hq_B2 x hx, mul_zero, zero_add] at hid
  have hcoef_ne : 3 * (f x : ℂ) * (‖q x‖ ^ 2 : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (hf_ne x hx)))
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hq_ne x hx))))
  exact (mul_eq_zero.mp hid.symm).resolve_left hcoef_ne

/-- **Uniqueness up to a positive constant in `ker B_{2,H}`**: on a connected nonempty open domain
`Ω ⊆ CRHeisenberg 1` foliated by a `C^2` Legendrian foliation `Φ : I × Λ → Ω`, any two `C^2`
quadratic differentials `q, q'` sharing the leaves of `Φ` as horizontal trajectories and satisfying
`heisenbergB2 q = 0` and `heisenbergB2 q' = 0` on `Ω` differ by a unique positive constant `c > 0`
on `Ω`. -/
theorem exists_pos_const_eq_of_same_trajectories_of_heisenbergB2_eq_zero
    {I : Set ℝ} {Λ : Set (ℝ × ℝ)} {Ω : Set (CRHeisenberg 1)}
    (hΩ_conn : IsPreconnected Ω) (hΩ_ne : Ω.Nonempty)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2)
    (hsrc : Φ.source = I ×ˢ Λ) (htgt : Φ.target = Ω)
    {q q' : CRHeisenberg 1 → ℂ}
    (hq_reg : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) 2 q Ω)
    (hq'_reg : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) 2 q' Ω)
    (hΓ : ∀ p ∈ Λ, IsHeisenbergHorizontalTrajectoryOn q I (fun s ↦ Φ (s, p)))
    (hΓ' : ∀ p ∈ Λ, IsHeisenbergHorizontalTrajectoryOn q' I (fun s ↦ Φ (s, p)))
    (hq_B2 : ∀ x ∈ Ω, heisenbergB2 q x = 0)
    (hq'_B2 : ∀ x ∈ Ω, heisenbergB2 q' x = 0) :
    ∃! c : ℝ, 0 < c ∧ ∀ x ∈ Ω, q' x = (c : ℂ) * q x := by
  have hΩ_open : IsOpen Ω := htgt ▸ Φ.open_target
  obtain ⟨f, hf_reg, hf_pos, hf_smul, hf_uniq⟩ :=
    exists_pos_real_smul_of_same_trajectories Φ hsrc htgt hq_reg hq'_reg hΓ hΓ'
  have hq_ne : ∀ x ∈ Ω, q x ≠ 0 := fun x hx ↦ by
    have hmem : Φ.symm x ∈ I ×ˢ Λ := hsrc ▸ Φ.map_target (htgt ▸ hx)
    have hΦx : Φ ((Φ.symm x).1, (Φ.symm x).2) = x := Φ.right_inv (htgt ▸ hx)
    exact hΦx ▸ ((hΓ (Φ.symm x).2 hmem.2).deriv_zCoord_ne_zero_and_apply_ne_zero hmem.1).2
  have hq_diff : ∀ x ∈ Ω, MDifferentiableAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) q x := fun x hx ↦
    ((hq_reg.contMDiffAt (hΩ_open.mem_nhds hx)).of_le one_le_two).mdifferentiableAt one_ne_zero
  have hfq_B2 : ∀ x ∈ Ω, heisenbergB2 (fun y ↦ (f y : ℂ) * q y) x = 0 := fun x hx ↦ by
    have hev : (fun y ↦ (f y : ℂ) * q y) =ᶠ[𝓝 x] q' :=
      eventually_of_mem (hΩ_open.mem_nhds hx) fun y hy ↦ (hf_smul y hy).symm
    exact (heisenbergB2_congr_nhds hev).trans (hq'_B2 x hx)
  have hf_const := is_const_of_heisenbergB2_real_smul_eq_zero hΩ_open hΩ_conn hq_diff hq_ne hf_reg
    (fun x hx ↦ (hf_pos x hx).ne') hq_B2 hfq_B2
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  refine ⟨f x₀, ⟨hf_pos x₀ hx₀, fun x hx ↦ by rw [← hf_const x hx x₀ hx₀]; exact hf_smul x hx⟩,
    fun d ⟨_, hd_eq⟩ ↦ ?_⟩
  exact hf_uniq (fun _ ↦ d) (fun x hx ↦ hd_eq x hx) hx₀

/-! ### Intended-domain non-vacuity witness: Heisenberg Darboux box `4`-modulus -/

/-- Canonical Darboux contact-box Legendrian foliation diffeomorphism
`Φ(s, (p₁, p₂)) = mk1 (s + i p₁) (p₂ + 2 p₁ s)` on `(0, a) × (0, b) × (0, c)`. -/
def heisenbergBoxDiffeomorph (a b c : ℝ) :
    PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2 where
  toFun sp :=
    CRHeisenberg.mk1 ((sp.1 : ℂ) + Complex.I * (sp.2.1 : ℂ)) (sp.2.2 + 2 * sp.2.1 * sp.1)
  invFun x :=
    (x.zCoord.re, (x.zCoord.im, x.vert - 2 * x.zCoord.re * x.zCoord.im))
  source := Ioo 0 a ×ˢ (Ioo 0 b ×ˢ Ioo 0 c)
  target := {x : CRHeisenberg 1 |
    x.zCoord.re ∈ Ioo 0 a ∧ x.zCoord.im ∈ Ioo 0 b ∧
      x.vert - 2 * x.zCoord.re * x.zCoord.im ∈ Ioo 0 c}
  map_source' := by
    rintro ⟨s, p₁, p₂⟩ ⟨hs, hp₁, hp₂⟩
    simp only [mem_ofPred_eq, CRHeisenberg.zCoord_mk1, CRHeisenberg.vert_mk1, add_re, ofReal_re,
      mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self, add_zero, add_im, mul_im,
      one_mul, zero_add]
    refine ⟨hs, hp₁, ?_⟩
    ring_nf; exact hp₂
  map_target' := fun _ hx ↦ hx
  left_inv' := by
    rintro ⟨s, p₁, p₂⟩ _
    ext <;> simp; ring
  right_inv' := fun x _ ↦ by
    apply CRHeisenberg.ext1
    · apply Complex.ext <;> simp
    · simp; ring
  open_source := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  open_target := by
    have hre : Continuous (fun x : H1 ↦ x.zCoord.re) :=
      Complex.continuous_re.comp (CRHeisenberg.contMDiff_zCoord (k := 2)).continuous
    have him : Continuous (fun x : H1 ↦ x.zCoord.im) :=
      Complex.continuous_im.comp (CRHeisenberg.contMDiff_zCoord (k := 2)).continuous
    have hinv : Continuous (fun x : H1 ↦
        (x.zCoord.re, (x.zCoord.im, x.vert - 2 * x.zCoord.re * x.zCoord.im))) :=
      hre.prodMk (him.prodMk ((CRHeisenberg.contMDiff_vert_one (k := 2)).continuous.sub
        ((continuous_const.mul hre).mul him)))
    exact (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage hinv
  contMDiffOn_toFun := by
    let φ : Param3 → ℂ × ℝ := fun sp ↦
      ((sp.1 : ℂ) + Complex.I * (sp.2.1 : ℂ), sp.2.2 + 2 * sp.2.1 * sp.1)
    have hφ : ContDiff ℝ 2 φ :=
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          (contDiff_fst.comp contDiff_snd)))).prodMk
        ((contDiff_snd.comp contDiff_snd).add
          ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).mul contDiff_fst))
    exact ((CRHeisenberg.complexProdDiffeomorph 2).symm.contMDiff.comp hφ.contMDiff).contMDiffOn
  contMDiffOn_invFun := by
    have hre : ContMDiff 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℝ) 2 (fun x : H1 ↦ x.zCoord.re) :=
      (Complex.reCLM.contDiff.of_le le_top).contMDiff.comp CRHeisenberg.contMDiff_zCoord
    have him : ContMDiff 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℝ) 2 (fun x : H1 ↦ x.zCoord.im) :=
      (Complex.imCLM.contDiff.of_le le_top).contMDiff.comp CRHeisenberg.contMDiff_zCoord
    have hvert : ContMDiff 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℝ) 2 (fun x : H1 ↦ x.vert) :=
      CRHeisenberg.contMDiff_vert_one
    have hsub : ContMDiff 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℝ) 2
        (fun x : H1 ↦ x.vert - 2 * x.zCoord.re * x.zCoord.im) :=
      ((contDiff_fst.sub ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).mul
        (contDiff_snd.comp contDiff_snd))).of_le le_top).contMDiff.comp
        (hvert.prodMk_space (hre.prodMk_space him))
    exact (hre.prodMk_space (him.prodMk_space hsub)).contMDiffOn

/-- Pointwise evaluation of `heisenbergBoxDiffeomorph`. -/
@[simp, grind =]
theorem heisenbergBoxDiffeomorph_apply (a b c s : ℝ) (p : ℝ × ℝ) :
    heisenbergBoxDiffeomorph a b c (s, p) =
      CRHeisenberg.mk1 ((s : ℂ) + Complex.I * (p.1 : ℂ)) (p.2 + 2 * p.1 * s) := rfl

/-- Source of `heisenbergBoxDiffeomorph`. -/
@[simp, grind =]
theorem heisenbergBoxDiffeomorph_source (a b c : ℝ) :
    (heisenbergBoxDiffeomorph a b c).source = Ioo 0 a ×ˢ (Ioo 0 b ×ˢ Ioo 0 c) := rfl

/-- Target of `heisenbergBoxDiffeomorph`. -/
@[simp, grind =]
theorem heisenbergBoxDiffeomorph_target (a b c : ℝ) :
    (heisenbergBoxDiffeomorph a b c).target = {x : CRHeisenberg 1 |
      x.zCoord.re ∈ Ioo 0 a ∧ x.zCoord.im ∈ Ioo 0 b ∧
        x.vert - 2 * x.zCoord.re * x.zCoord.im ∈ Ioo 0 c} := rfl

private lemma heisenbergBox_slice_data (a b c : ℝ) :
    let Φ := heisenbergBoxDiffeomorph a b c
    let q : CRHeisenberg 1 → ℂ := fun _ ↦ 1
    (∀ p : ℝ × ℝ, ∀ s : ℝ, deriv (CRHeisenberg.zCoord ∘ fun τ : ℝ ↦ Φ (τ, p)) s = 1) ∧
    (∀ p ∈ Ioo 0 b ×ˢ Ioo 0 c, IsHeisenbergHorizontalTrajectoryOn q (Ioo 0 a)
      (fun s ↦ Φ (s, p))) ∧
    (∀ s : ℝ, ∀ p : ℝ × ℝ, heisenbergFoliationJacobian Φ (s, p) = 1) := by
  intro Φ q
  have hdz : ∀ p : ℝ × ℝ, ∀ s : ℝ,
      deriv (CRHeisenberg.zCoord ∘ fun τ : ℝ ↦ Φ (τ, p)) s = 1 := fun p s ↦ by
    have hfun : (CRHeisenberg.zCoord ∘ fun τ : ℝ ↦ Φ (τ, p)) =
        fun τ : ℝ ↦ (τ : ℂ) + Complex.I * (p.1 : ℂ) := by ext τ; simp [Φ]
    rw [hfun]
    exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)).add_const _).deriv
  have hdt : ∀ p : ℝ × ℝ, ∀ s : ℝ,
      deriv (CRHeisenberg.vert ∘ fun τ : ℝ ↦ Φ (τ, p)) s = 2 * p.1 := fun p s ↦ by
    have hfun : (CRHeisenberg.vert ∘ fun τ : ℝ ↦ Φ (τ, p)) =
        fun τ : ℝ ↦ p.2 + 2 * p.1 * τ := by ext τ; simp [Φ]
    rw [hfun]
    have hd := (((hasDerivAt_id' s).const_mul (2 * p.1)).const_add p.2).deriv
    simpa only [mul_one] using hd
  have hleg_eq : ∀ p : ℝ × ℝ, ∀ s : ℝ,
      deriv (CRHeisenberg.vert ∘ fun τ : ℝ ↦ Φ (τ, p)) s =
        -2 * (star (Φ (s, p)).zCoord *
          deriv (CRHeisenberg.zCoord ∘ fun τ : ℝ ↦ Φ (τ, p)) s).im := fun p s ↦ by
    rw [hdt p s, hdz p s]; simp [Φ]
  have hΓ : ∀ p ∈ Ioo 0 b ×ˢ Ioo 0 c,
      IsHeisenbergHorizontalTrajectoryOn q (Ioo 0 a) (fun s ↦ Φ (s, p)) := fun p _ ↦ by
    refine ⟨⟨?_, ?_, fun s _ ↦ hleg_eq p s⟩, fun s _ ↦ by rw [hdz p s]; dsimp only [q]; simp⟩
    · have hfun : (CRHeisenberg.zCoord ∘ fun τ : ℝ ↦ Φ (τ, p)) =
          fun τ : ℝ ↦ (τ : ℂ) + Complex.I * (p.1 : ℂ) := by ext τ; simp [Φ]
      rw [hfun]; exact (Complex.ofRealCLM.contDiff.add contDiff_const).contDiffOn
    · have hfun : (CRHeisenberg.vert ∘ fun τ : ℝ ↦ Φ (τ, p)) =
          fun τ : ℝ ↦ p.2 + 2 * p.1 * τ := by ext τ; simp [Φ]
      rw [hfun]; exact (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
  have hΦ_cmdiff : ContMDiff 𝓘(ℝ, Param3) 𝓘(ℝ, Euclid3) 2 Φ := by
    let φ : Param3 → ℂ × ℝ := fun sp ↦
      ((sp.1 : ℂ) + Complex.I * (sp.2.1 : ℂ), sp.2.2 + 2 * sp.2.1 * sp.1)
    have hφ : ContDiff ℝ 2 φ :=
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          (contDiff_fst.comp contDiff_snd)))).prodMk
        ((contDiff_snd.comp contDiff_snd).add
          ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).mul contDiff_fst))
    exact (CRHeisenberg.complexProdDiffeomorph 2).symm.contMDiff.comp hφ.contMDiff
  have hJ : ∀ s : ℝ, ∀ p : ℝ × ℝ, heisenbergFoliationJacobian Φ (s, p) = 1 := fun s p ↦ by
    have hdiff : DifferentiableAt ℝ (CRHeisenberg.euclidCoords 1 ∘ Φ) (s, p) :=
      (((CRHeisenberg.contMDiff_euclidCoords 1 2).comp hΦ_cmdiff).contMDiffAt
        (x := (s, p))).contDiffAt.differentiableAt two_ne_zero
    rw [heisenbergFoliationJacobian_eq_neg_im hdiff (hleg_eq p s),
      show deriv (fun τ ↦ (Φ (τ, p)).zCoord) s = 1 from hdz p s, heisenbergFoliationA_eq_sub]
    have hz1 : deriv (fun r ↦ (Φ (s, (r, p.2))).zCoord) p.1 = Complex.I := by
      have hf1 : (fun r : ℝ ↦ (Φ (s, (r, p.2))).zCoord) =
          fun r : ℝ ↦ (s : ℂ) + Complex.I * (r : ℂ) := by ext r; simp [Φ]
      rw [hf1]
      have hd := (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1
        (hasDerivAt_id' p.1)).const_mul Complex.I).const_add (s : ℂ)).deriv
      simpa only [Function.comp_def, ofRealCLM_apply, ofReal_one, mul_one] using hd
    have hz2 : deriv (fun r ↦ (Φ (s, (p.1, r))).zCoord) p.2 = 0 := by
      have hf2 : (fun r : ℝ ↦ (Φ (s, (p.1, r))).zCoord) =
          fun _ : ℝ ↦ (s : ℂ) + Complex.I * (p.1 : ℂ) := by ext r; simp [Φ]
      rw [hf2]; exact deriv_const _ _
    have ht2 : deriv (fun r ↦ (Φ (s, (p.1, r))).vert) p.2 = 1 := by
      have hf3 : (fun r : ℝ ↦ (Φ (s, (p.1, r))).vert) =
          fun r : ℝ ↦ r + 2 * p.1 * s := by ext r; simp [Φ]
      rw [hf3]; exact ((hasDerivAt_id' p.2).add_const (2 * p.1 * s)).deriv
    have hw2 : heisenbergFoliationW2 Φ (s, p) = 1 := by
      change deriv (fun r ↦ (Φ (s, (p.1, r))).vert) p.2 +
        2 * (star (Φ (s, p)).zCoord * deriv (fun r ↦ (Φ (s, (p.1, r))).zCoord) p.2).im = 1
      rw [ht2, hz2]; simp
    rw [hw2, hz1, hz2]; simp
  exact ⟨hdz, hΓ, hJ⟩

/-- **Heisenberg Darboux box `4`-modulus**: Legendrian leaves
`s ↦ mk1 (s + i p₁) (p₂ + 2 p₁ s)` across the Darboux contact box `(0, a) × (0, b) × (0, c)` have
exact `4`-modulus `ENNReal.ofReal (b * c / a ^ 3)`. -/
theorem heisenbergModulus4_heisenbergBox {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    heisenbergModulus4
      {x : CRHeisenberg 1 | x.zCoord.re ∈ Ioo 0 a ∧ x.zCoord.im ∈ Ioo 0 b ∧
        x.vert - 2 * x.zCoord.re * x.zCoord.im ∈ Ioo 0 c}
      (Ioo 0 a)
      ((fun (p : ℝ × ℝ) (s : ℝ) ↦
        CRHeisenberg.mk1 ((s : ℂ) + Complex.I * (p.1 : ℂ)) (p.2 + 2 * p.1 * s)) ''
          (Ioo 0 b ×ˢ Ioo 0 c)) =
      ENNReal.ofReal (b * c / a ^ 3) := by
  let Φ := heisenbergBoxDiffeomorph a b c
  let q : CRHeisenberg 1 → ℂ := fun _ ↦ 1
  obtain ⟨hdz, hΓ, hJ⟩ := heisenbergBox_slice_data a b c
  have hlen : ∀ γ ∈ (fun (p : ℝ × ℝ) (s : ℝ) ↦ Φ (s, p)) '' (Ioo 0 b ×ˢ Ioo 0 c),
      heisenbergQLength q (Ioo 0 a) γ = ENNReal.ofReal a := by
    rintro _ ⟨p, _, rfl⟩; rw [heisenbergQLength_def]
    have hcongr : ∀ s ∈ Ioo 0 a, ENNReal.ofReal (√‖q (Φ (s, p))‖ *
        ‖deriv (CRHeisenberg.zCoord ∘ fun τ ↦ Φ (τ, p)) s‖) = 1 :=
      fun s _ ↦ by rw [hdz p s]; dsimp only [q]; simp
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_const, Real.volume_Ioo,
      sub_zero, one_mul]
  have hcor := heisenbergModulus4_foliation_of_const_length isOpen_Ioo ordConnected_Ioo
    ⟨a / 2, half_pos ha, half_lt_self ha⟩ (isOpen_Ioo.prod isOpen_Ioo) Φ rfl rfl
    contMDiffOn_const (fun x _ ↦ congrFun (heisenbergB2_const 1) x) hΓ ha hlen
  change heisenbergModulus4 Φ.target (Ioo 0 a)
    ((fun p s ↦ Φ (s, p)) '' (Ioo 0 b ×ˢ Ioo 0 c)) = _
  rw [hcor, heisenbergQVolume_def,
    setLIntegral_heisenbergFoliationDiffeomorph isOpen_Ioo (isOpen_Ioo.prod isOpen_Ioo) Φ rfl rfl
      measurable_const]
  have hvol : (∫⁻ p in Ioo 0 b ×ˢ Ioo 0 c, ∫⁻ s in Ioo 0 a,
      ENNReal.ofReal |heisenbergFoliationJacobian Φ (s, p)| * ENNReal.ofReal (‖q (Φ (s, p))‖ ^ 2))
      = ENNReal.ofReal (a * (b * c)) := by
    have h1 : ∀ p : ℝ × ℝ, (∫⁻ s in Ioo 0 a,
        ENNReal.ofReal |heisenbergFoliationJacobian Φ (s, p)| *
          ENNReal.ofReal (‖q (Φ (s, p))‖ ^ 2)) = ENNReal.ofReal a := fun p ↦ by
      have h1s : ∀ s : ℝ, ENNReal.ofReal |heisenbergFoliationJacobian Φ (s, p)| *
          ENNReal.ofReal (‖q (Φ (s, p))‖ ^ 2) = 1 := fun s ↦ by
        rw [hJ s p]; dsimp only [q]; simp
      simp_rw [h1s]; simp [Real.volume_Ioo]
    simp_rw [h1]
    rw [setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      Real.volume_Ioo, sub_zero, sub_zero, ← ENNReal.ofReal_mul hb.le,
      ← ENNReal.ofReal_mul ha.le]
  rw [hvol, ← ENNReal.ofReal_div_of_pos (pow_pos ha 4)]
  congr 1; field_simp

/-- **Joint intended-domain non-vacuity witness** on the unit Heisenberg Darboux box
`(0, 1) × (0, 1) × (0, 1)`. -/
theorem heisenbergBox_foliation_nonvacuity :
    ∃ (I : Set ℝ) (Λ : Set (ℝ × ℝ)) (Ω : Set (CRHeisenberg 1))
      (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2)
      (q : CRHeisenberg 1 → ℂ),
      IsOpen I ∧ OrdConnected I ∧ I.Nonempty ∧ IsOpen Λ ∧ Λ.Nonempty ∧
      IsOpen Ω ∧ IsPreconnected Ω ∧ Ω.Nonempty ∧
      Φ.source = I ×ˢ Λ ∧ Φ.target = Ω ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) 2 q Ω ∧
      (∀ x ∈ Ω, heisenbergB2 q x = 0) ∧
      (∀ p ∈ Λ, IsHeisenbergHorizontalTrajectoryOn q I (fun s ↦ Φ (s, p))) ∧
      (∀ p ∈ Λ, heisenbergQLength q I (fun s ↦ Φ (s, p)) = ENNReal.ofReal 1) ∧
      heisenbergModulus4 Ω I ((fun p s ↦ Φ (s, p)) '' Λ) = 1 ∧
      IsExtremalHeisenbergDensity Ω I ((fun p s ↦ Φ (s, p)) '' Λ)
        (fun x ↦ ENNReal.ofReal √‖q x‖ / heisenbergLeafLength q I Φ x) ∧
      (∀ q' : CRHeisenberg 1 → ℂ,
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) 2 q' Ω →
        (∀ p ∈ Λ, IsHeisenbergHorizontalTrajectoryOn q' I (fun s ↦ Φ (s, p))) →
        (∀ x ∈ Ω, heisenbergB2 q' x = 0) →
        ∃! c : ℝ, 0 < c ∧ ∀ x ∈ Ω, q' x = (c : ℂ) * q x) := by
  let I : Set ℝ := Ioo 0 1
  let Λ : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1
  let Φ := heisenbergBoxDiffeomorph 1 1 1
  let Ω : Set H1 := Φ.target
  let q : H1 → ℂ := fun _ ↦ 1
  have hI_ne : I.Nonempty := ⟨1 / 2, by norm_num, by norm_num⟩
  have hΛ_ne : Λ.Nonempty := hI_ne.prod hI_ne
  have hΩ_img : Φ '' (I ×ˢ Λ) = Ω := Φ.image_source_eq_target
  have hΩ_conn : IsPreconnected Ω := by
    rw [← hΩ_img]
    exact (isPreconnected_Ioo.prod (isPreconnected_Ioo.prod isPreconnected_Ioo)).image _
      Φ.contMDiffOn.continuousOn
  have hΩ_ne : Ω.Nonempty := by rw [← hΩ_img]; exact (hI_ne.prod hΛ_ne).image _
  obtain ⟨hdz, hΓ, _⟩ := heisenbergBox_slice_data 1 1 1
  have hqB2 : ∀ x ∈ Ω, heisenbergB2 q x = 0 := fun x _ ↦ congrFun (heisenbergB2_const 1) x
  have hlen : ∀ p ∈ Λ, heisenbergQLength q I (fun s ↦ Φ (s, p)) = ENNReal.ofReal 1 := fun p _ ↦ by
    rw [heisenbergQLength_def]
    have hcongr : ∀ s ∈ I, ENNReal.ofReal (√‖q (Φ (s, p))‖ *
        ‖deriv (CRHeisenberg.zCoord ∘ fun τ ↦ Φ (τ, p)) s‖) = 1 :=
      fun s _ ↦ by rw [hdz p s]; dsimp only [q]; simp
    rw [setLIntegral_congr_fun isOpen_Ioo.measurableSet hcongr, setLIntegral_const, Real.volume_Ioo]
    simp
  have hmod : heisenbergModulus4 Ω I ((fun p s ↦ Φ (s, p)) '' Λ) = 1 := by
    simpa [Φ, Ω, I, Λ] using
      heisenbergModulus4_heisenbergBox (a := 1) (b := 1) (c := 1)
        zero_lt_one zero_lt_one zero_lt_one
  refine ⟨I, Λ, Ω, Φ, q, isOpen_Ioo, ordConnected_Ioo, hI_ne, isOpen_Ioo.prod isOpen_Ioo, hΛ_ne,
    Φ.open_target, hΩ_conn, hΩ_ne, rfl, rfl, contMDiffOn_const, hqB2, hΓ, hlen,
    hmod, ?_, fun q' hq'_reg hΓ' hq'_B2 ↦
      exists_pos_const_eq_of_same_trajectories_of_heisenbergB2_eq_zero hΩ_conn hΩ_ne Φ rfl rfl
        contMDiffOn_const hq'_reg hΓ hΓ' hqB2 hq'_B2⟩
  exact isExtremalHeisenbergDensity_foliation isOpen_Ioo ordConnected_Ioo hI_ne
    (isOpen_Ioo.prod isOpen_Ioo) Φ rfl rfl contMDiffOn_const hqB2 hΓ
    fun p hp ↦ (hlen p hp).symm ▸ ENNReal.ofReal_lt_top

end Papers.arxiv_2012_02694
