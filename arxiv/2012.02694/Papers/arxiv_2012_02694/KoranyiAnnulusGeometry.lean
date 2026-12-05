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
public import PaperLib.Geometry.Complex.CRManifold.LegendrianArcLength
public import Papers.arxiv_2012_02694.PlanarAreaDecomposition

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Korányi Annulus Geometry, Legendrian Slit Diffeomorphisms, and Volume Integrals

Analytical, diffeomorphic, and three-dimensional integration infrastructure on the Korányi annulus
`A_r = {p ∈ CRHeisenberg 1 | 1 < koranyiNorm p ∧ koranyiNorm p < r}` for Section 1.1 Example 2
(line 217) and Section 2.3 (lines 513–545) of Robin Timsit, *Moduli of Legendrian foliations and
quadratic differentials in the Heisenberg group* (`arXiv:2012.02694`). Source discrepancies: None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2012_02694

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal Manifold NNReal Real

local notation:max "E3" => EuclideanSpace ℝ (Fin 3)
local notation:max "H1" => CRHeisenberg 1
local notation:max "μH" => HomogeneousGroup.haarMeasure (CRHeisenberg 1)
local notation:max "mk1" => CRHeisenberg.mk1
local notation:max "ZB1" => CRHeisenberg.crZBar1
local notation:max "eCoords" => CRHeisenberg.euclidCoords 1
local notation:max "cProdD" => CRHeisenberg.complexProdDiffeomorph ∞
local notation:max "pPol" => Complex.polarCoord.symm
local notation:max "ofR" => ENNReal.ofReal
local notation:max "rsin" => Real.sin
local notation:max "rcos" => Real.cos
local notation:max "rlog" => Real.log
local notation:max "racos" => Real.arccos
local notation:max "fstL" => ContinuousLinearMap.fst ℝ ℝ ℝ
local notation:max "sndL" => ContinuousLinearMap.snd ℝ ℝ ℝ

/-! ### 1. Korányi Annulus, Punctured Annulus, and Explicit Coefficient `annulusQ0Coeff` -/

/-- Open Korányi annulus `A_r = {p ∈ CRHeisenberg 1 | 1 < koranyiNorm p ∧ koranyiNorm p < r}`. -/
def koranyiAnnulus (r : ℝ) : Set (CRHeisenberg 1) :=
  {p | 1 < CRHeisenberg.koranyiNorm p ∧ CRHeisenberg.koranyiNorm p < r}
theorem koranyiAnnulus_def (r : ℝ) :
    koranyiAnnulus r = {p | 1 < CRHeisenberg.koranyiNorm p ∧ CRHeisenberg.koranyiNorm p < r} := rfl
@[simp, grind =] theorem mem_koranyiAnnulus_iff {r : ℝ} {p : CRHeisenberg 1} :
    p ∈ koranyiAnnulus r ↔ 1 < CRHeisenberg.koranyiNorm p ∧ CRHeisenberg.koranyiNorm p < r :=
  Iff.rfl

/-- `koranyiAnnulus r` is open in `CRHeisenberg 1`. -/
theorem isOpen_koranyiAnnulus (r : ℝ) : IsOpen (koranyiAnnulus r) := by
  have hc : Continuous (CRHeisenberg.koranyiNorm (n := 1)) :=
    (funext fun p : H1 ↦ (CRHeisenberg.dist_one_right p).symm : _ = fun p : H1 ↦ dist p 1) ▸
      continuous_id.dist continuous_const
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

/-- Punctured Korányi annulus `A_r \ ({0} × ℝ) = {p ∈ koranyiAnnulus r | p.zCoord ≠ 0}`. -/
def puncturedKoranyiAnnulus (r : ℝ) : Set (CRHeisenberg 1) := {p ∈ koranyiAnnulus r | p.zCoord ≠ 0}
theorem puncturedKoranyiAnnulus_def (r : ℝ) :
    puncturedKoranyiAnnulus r = {p ∈ koranyiAnnulus r | p.zCoord ≠ 0} := rfl
@[simp, grind =] theorem mem_puncturedKoranyiAnnulus_iff {r : ℝ} {p : CRHeisenberg 1} :
    p ∈ puncturedKoranyiAnnulus r ↔ p ∈ koranyiAnnulus r ∧ p.zCoord ≠ 0 := Iff.rfl
theorem puncturedKoranyiAnnulus_subset_koranyiAnnulus (r : ℝ) :
    puncturedKoranyiAnnulus r ⊆ koranyiAnnulus r := fun _ hp ↦ hp.1

/-- `puncturedKoranyiAnnulus r` is open in `CRHeisenberg 1`. -/
theorem isOpen_puncturedKoranyiAnnulus (r : ℝ) : IsOpen (puncturedKoranyiAnnulus r) :=
  (isOpen_koranyiAnnulus r).inter
    (isOpen_ne.preimage (CRHeisenberg.contMDiff_zCoord (k := 1)).continuous)

/-- The vertical axis `{p : CRHeisenberg 1 | p.zCoord = 0}` has Haar measure zero. -/
theorem haarMeasure_zCoord_eq_zero :
    HomogeneousGroup.haarMeasure (CRHeisenberg 1) {p : CRHeisenberg 1 | p.zCoord = 0} = 0 := by
  rw [show {p : H1 | p.zCoord = 0} = (fun p : H1 ↦ (p.zCoord, p.vert)) ⁻¹' ({0} ×ˢ univ) by
      ext p; simp, CRHeisenberg.measurePreserving_complexProd.measure_preimage
    ((measurableSet_singleton (0 : ℂ)).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, MeasureTheory.measure_singleton, zero_mul]

/-- Restricting Haar measure to `puncturedKoranyiAnnulus r` agrees with `koranyiAnnulus r`. -/
theorem haarMeasure_restrict_puncturedKoranyiAnnulus (r : ℝ) :
    (HomogeneousGroup.haarMeasure (CRHeisenberg 1)).restrict (puncturedKoranyiAnnulus r) =
      (HomogeneousGroup.haarMeasure (CRHeisenberg 1)).restrict (koranyiAnnulus r) :=
  Measure.restrict_congr_set (ae_eq_set.mpr ⟨by
      rw [show puncturedKoranyiAnnulus r \ koranyiAnnulus r = ∅ by
        ext p; simp [puncturedKoranyiAnnulus_def]; tauto, measure_empty],
    measure_mono_null (fun _ hp ↦ not_not.mp fun h ↦ hp.2 ⟨hp.1, h⟩) haarMeasure_zCoord_eq_zero⟩)

/-- Explicit coefficient `q_0(z, t) = z̄^2 (t^2 + |z|^4)^{2/3} / (|z|^{8/3} (t + i |z|^2)^2)`
on `CRHeisenberg 1` (Section 1.1 Example 2 line 217 and Section 2.3 line 515). -/
def annulusQ0Coeff (p : CRHeisenberg 1) : ℂ :=
  star p.zCoord ^ 2 * ((p.vert ^ 2 + ‖p.zCoord‖ ^ 4 : ℝ) ^ (2 / 3 : ℝ) : ℝ) /
    (((‖p.zCoord‖ ^ (8 / 3 : ℝ) : ℝ) : ℂ) * p.complexPotential ^ 2)
theorem annulusQ0Coeff_def (p : CRHeisenberg 1) :
    annulusQ0Coeff p = star p.zCoord ^ 2 * ((p.vert ^ 2 + ‖p.zCoord‖ ^ 4 : ℝ) ^ (2 / 3 : ℝ) : ℝ) /
      (((‖p.zCoord‖ ^ (8 / 3 : ℝ) : ℝ) : ℂ) * p.complexPotential ^ 2) := rfl

private lemma v4_pos {p : H1} (hz : p.zCoord ≠ 0) : 0 < p.vert ^ 2 + ‖p.zCoord‖ ^ 4 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.mpr hz) 4)
private lemma pot_ne {p : H1} (hz : p.zCoord ≠ 0) : p.complexPotential ≠ 0 := by
  rw [Ne, CRHeisenberg.complexPotential_eq_zero_iff]; rintro rfl; exact hz CRHeisenberg.zCoord_one
private lemma cd_zsq (z : ℂ) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun zt : ℂ × ℝ ↦ zt.1.re ^ 2 + zt.1.im ^ 2) (z, t) :=
  (((reCLM.contDiff.comp contDiff_fst).pow 2).add
    ((imCLM.contDiff.comp contDiff_fst).pow 2)).contDiffAt
private lemma nsq_eq (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]; ring

/-- `annulusQ0Coeff` is smooth (`C^∞`) at every `p : CRHeisenberg 1` with `p.zCoord ≠ 0`. -/
theorem contMDiffAt_annulusQ0Coeff {p : CRHeisenberg 1} (hz : p.zCoord ≠ 0) :
    ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℂ) ∞ annulusQ0Coeff p := by
  rw [CRHeisenberg.contMDiffAt_iff_contDiffAt_complexProd]
  have hzp := sq_pos_of_pos (norm_pos_iff.mpr hz); have hRp := v4_pos hz; have hun := pot_ne hz
  have hns := cd_zsq p.zCoord p.vert; rw [show (fun zt : ℂ × ℝ ↦ annulusQ0Coeff (mk1 zt.1 zt.2)) =
      fun zt : ℂ × ℝ ↦ (conjCLE zt.1) ^ 2 * (((zt.2 ^ 2 + (zt.1.re ^ 2 + zt.1.im ^ 2) ^ 2) ^
        (2 / 3 : ℝ) : ℝ) : ℂ) * ((((zt.1.re ^ 2 + zt.1.im ^ 2) ^ (4 / 3 : ℝ) : ℝ) : ℂ) *
          ((zt.2 : ℂ) + I * (zt.1 * conjCLE zt.1)) ^ 2)⁻¹ by
    funext zt; have h8 : (‖zt.1‖ ^ 2) ^ (4 / 3 : ℝ) = ‖zt.1‖ ^ (8 / 3 : ℝ) := by
      rw [← Real.rpow_natCast ‖zt.1‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    rw [annulusQ0Coeff_def, CRHeisenberg.zCoord_mk1, CRHeisenberg.vert_mk1,
      CRHeisenberg.complexPotential_eq_vert_add_mul_conj, CRHeisenberg.zCoord_mk1,
      CRHeisenberg.vert_mk1, nsq_eq, show (‖zt.1‖ ^ 2) ^ 2 = ‖zt.1‖ ^ 4 by ring, h8, div_eq_mul_inv]
    rfl]
  have hn_ne : p.zCoord.re ^ 2 + p.zCoord.im ^ 2 ≠ 0 := (nsq_eq _).symm ▸ hzp.ne'
  have hR_ne : p.vert ^ 2 + (p.zCoord.re ^ 2 + p.zCoord.im ^ 2) ^ 2 ≠ 0 := by
    rw [nsq_eq, ← pow_mul]; exact hRp.ne'
  have hd_ne : (((p.zCoord.re ^ 2 + p.zCoord.im ^ 2) ^ (4 / 3 : ℝ) : ℝ) : ℂ) *
      ((p.vert : ℂ) + I * (p.zCoord * conjCLE p.zCoord)) ^ 2 ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ((nsq_eq _).symm ▸ hzp) _).ne')
      (pow_ne_zero 2 (by simpa [CRHeisenberg.complexPotential_eq_vert_add_mul_conj] using hun))
  have hpot : ContDiff ℝ ∞ (fun zt : ℂ × ℝ ↦ ((zt.2 : ℂ) + I * (zt.1 * conjCLE zt.1)) ^ 2) :=
    ((ofRealCLM.contDiff.comp contDiff_snd).add
      (contDiff_const.mul (contDiff_fst.mul (conjCLE.contDiff.comp contDiff_fst)))).pow 2
  exact (((conjCLE.contDiff.comp contDiff_fst).pow 2).contDiffAt.mul
    (ofRealCLM.contDiff.contDiffAt.comp _ (((contDiff_snd.pow 2).contDiffAt.add
      (hns.pow 2)).rpow_const_of_ne hR_ne))).mul (((ofRealCLM.contDiff.contDiffAt.comp _
        (hns.rpow_const_of_ne hn_ne)).mul hpot.contDiffAt).inv hd_ne)

/-- Norm formula `‖q_0(p)‖ = ‖z‖^{-2/3} (t^2 + ‖z‖^4)^{-1/3}` for `z ≠ 0`. -/
theorem norm_annulusQ0Coeff {p : CRHeisenberg 1} (hz : p.zCoord ≠ 0) :
    ‖annulusQ0Coeff p‖ =
      ‖p.zCoord‖ ^ (-2 / 3 : ℝ) * (p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ (-1 / 3 : ℝ) := by
  have hzp := norm_pos_iff.mpr hz; have hRp := v4_pos hz
  rw [annulusQ0Coeff_def, norm_div, norm_mul, norm_mul, norm_pow, norm_star, norm_pow,
    Complex.norm_of_nonneg (Real.rpow_nonneg hRp.le _),
    Complex.norm_of_nonneg (Real.rpow_nonneg hzp.le _), ← normSq_eq_norm_sq p.complexPotential,
    CRHeisenberg.normSq_complexPotential, ← div_mul_div_comm, ← Real.rpow_natCast ‖p.zCoord‖ 2,
    ← Real.rpow_sub hzp, div_eq_mul_inv ((p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ (2 / 3 : ℝ)),
    ← Real.rpow_neg_one (p.vert ^ 2 + ‖p.zCoord‖ ^ 4), ← Real.rpow_add hRp]; norm_num

/-- Squared-norm formula `‖q_0(p)‖^2 = ‖z‖^{-4/3} (t^2 + ‖z‖^4)^{-2/3}` for `z ≠ 0`. -/
theorem norm_annulusQ0Coeff_sq {p : CRHeisenberg 1} (hz : p.zCoord ≠ 0) :
    ‖annulusQ0Coeff p‖ ^ 2 =
      ‖p.zCoord‖ ^ (-4 / 3 : ℝ) * (p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ (-2 / 3 : ℝ) := by
  rw [norm_annulusQ0Coeff hz, mul_pow, ← Real.rpow_natCast (_ ^ (-2 / 3 : ℝ)) 2,
    ← Real.rpow_natCast (_ ^ (-1 / 3 : ℝ)) 2, ← Real.rpow_mul (norm_nonneg _),
    ← Real.rpow_mul (v4_pos hz).le]; norm_num

private lemma zb1_rpow {g : H1 → ℝ} {p : H1} (a : ℝ)
    (hg : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) 1 g p) (hp : 0 < g p) :
    ZB1 (fun q ↦ ((g q ^ a : ℝ) : ℂ)) p =
      (a : ℂ) * ((g p ^ (a - 1) : ℝ) : ℂ) * ZB1 (fun q ↦ (g q : ℂ)) p := by
  let gE : E3 → ℝ := g ∘ (eCoords).symm
  have hgE := (CRHeisenberg.mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mp
    (hg.mdifferentiableAt one_ne_zero)
  have hfr : HasFDerivAt (fun u : E3 ↦ ((gE u ^ a : ℝ) : ℂ))
      (ofRealCLM.comp ((a * g p ^ (a - 1)) • fderiv ℝ gE (eCoords p))) (eCoords p) :=
    (ofRealCLM.hasFDerivAt.comp _ (hgE.hasFDerivAt.rpow_const
      (p := a) (Or.inl (by simpa [gE] using hp.ne')))).congr_fderiv (by ext w; simp [gE])
  have hfb : HasFDerivAt (fun u : E3 ↦ (gE u : ℂ)) (ofRealCLM.comp (fderiv ℝ gE (eCoords p)))
      (eCoords p) := ofRealCLM.hasFDerivAt.comp _ hgE.hasFDerivAt
  have hm1 : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℂ) (fun q ↦ ((g q ^ a : ℝ) : ℂ)) p :=
    (CRHeisenberg.mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mpr
      (by simpa [gE, comp_def] using hfr.differentiableAt)
  have hm2 : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℂ) (fun q ↦ (g q : ℂ)) p :=
    (CRHeisenberg.mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mpr
      (by simpa [gE, comp_def] using hfb.differentiableAt)
  have hf1 : fderiv ℝ ((fun q ↦ ((g q ^ a : ℝ) : ℂ)) ∘ (eCoords).symm) (eCoords p) =
      ofRealCLM.comp ((a * g p ^ (a - 1)) • fderiv ℝ gE (eCoords p)) := hfr.fderiv
  have hf2 : fderiv ℝ ((fun q ↦ (g q : ℂ)) ∘ (eCoords).symm) (eCoords p) =
      ofRealCLM.comp (fderiv ℝ gE (eCoords p)) := hfb.fderiv
  rw [CRHeisenberg.crZBar1_def, CRHeisenberg.crZBar_def,
    CRHeisenberg.leftXC_zero_eq_fderiv_euclidCoords hm1,
    CRHeisenberg.leftYC_zero_eq_fderiv_euclidCoords hm1, CRHeisenberg.crZBar1_def,
    CRHeisenberg.crZBar_def, CRHeisenberg.leftXC_zero_eq_fderiv_euclidCoords hm2,
    CRHeisenberg.leftYC_zero_eq_fderiv_euclidCoords hm2, hf1, hf2]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, ofRealCLM_apply, ofReal_mul]
  ring

/-- **Exact `B_{2, ℍ}` annihilation of `annulusQ0Coeff`** (Section 1.1 Example 2 line 217 and
Section 2.3 line 517): `crZBar1 (|q_0|^2) p + conj(q_0(p)) * crZBar1 q_0 p = 0` for `z ≠ 0`. -/
theorem crZBar1_norm_sq_add_star_mul_crZBar1_annulusQ0Coeff {p : CRHeisenberg 1}
    (hz : p.zCoord ≠ 0) :
    CRHeisenberg.crZBar1 (fun q ↦ (‖annulusQ0Coeff q‖ ^ 2 : ℂ)) p +
      star (annulusQ0Coeff p) * CRHeisenberg.crZBar1 annulusQ0Coeff p = 0 := by
  let S : H1 → ℝ := fun q ↦ ‖q.zCoord‖ ^ 2; let U : H1 → ℝ := fun q ↦ q.vert ^ 2 + ‖q.zCoord‖ ^ 4
  let P : H1 → ℝ := fun q ↦ S q * U q
  have hSp : 0 < S p := sq_pos_of_pos (norm_pos_iff.mpr hz); have hUp : 0 < U p := v4_pos hz
  have hPp : 0 < P p := mul_pos hSp hUp; have hun := pot_ne hz
  have hSc : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) 1 S p :=
    CRHeisenberg.contMDiffAt_iff_contDiffAt_complexProd.mpr
      ((show (fun zt : ℂ × ℝ ↦ ‖(mk1 zt.1 zt.2).zCoord‖ ^ 2) = fun zt : ℂ × ℝ ↦
        zt.1.re ^ 2 + zt.1.im ^ 2 from funext fun zt ↦ by simp [nsq_eq]) ▸
        (cd_zsq p.zCoord p.vert).of_le (by simp))
  have hUc : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) 1 U p :=
    CRHeisenberg.contMDiffAt_iff_contDiffAt_complexProd.mpr
      ((show (fun zt : ℂ × ℝ ↦ (mk1 zt.1 zt.2).vert ^ 2 + ‖(mk1 zt.1 zt.2).zCoord‖ ^ 4) =
        fun zt : ℂ × ℝ ↦ zt.2 ^ 2 + (zt.1.re ^ 2 + zt.1.im ^ 2) ^ 2 from
          funext fun zt ↦ by simp [nsq_eq]; ring) ▸
        ((contDiff_snd.pow 2).contDiffAt.add ((cd_zsq p.zCoord p.vert).pow 2)).of_le (by simp))
  have hPc : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) 1 P p :=
    CRHeisenberg.contMDiffAt_iff_contDiffAt_complexProd.mpr
      ((CRHeisenberg.contMDiffAt_iff_contDiffAt_complexProd.mp hSc).mul
        (CRHeisenberg.contMDiffAt_iff_contDiffAt_complexProd.mp hUc))
  have hzm := (CRHeisenberg.contMDiff_zCoord (k := 1)).mdifferentiable one_ne_zero p
  have hum := (CRHeisenberg.contMDiff_complexPotential (k := 1)).mdifferentiable one_ne_zero p
  have hszm : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℂ) (fun q ↦ star q.zCoord) p :=
    (conjCLE.contDiff.contMDiff.mdifferentiable one_ne_zero _).comp p hzm
  have hsum : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℂ) (fun q ↦ star q.complexPotential) p :=
    (conjCLE.contDiff.contMDiff.mdifferentiable one_ne_zero _).comp p hum
  have hZBS : ZB1 (fun q ↦ (S q : ℂ)) p = p.zCoord := by
    rw [show (fun q : H1 ↦ (S q : ℂ)) = fun q ↦ q.zCoord * star q.zCoord from funext fun q ↦ by
        rw [star_def, mul_conj, normSq_eq_norm_sq], CRHeisenberg.crZBar1_mul hzm hszm,
      CRHeisenberg.crZBar1_zCoord, CRHeisenberg.crZBar1_star_zCoord]; ring
  have hZBU : ZB1 (fun q ↦ (U q : ℂ)) p = -2 * I * p.zCoord * p.complexPotential := by
    rw [show (fun q : H1 ↦ (U q : ℂ)) = fun q ↦ q.complexPotential * star q.complexPotential from
        funext fun q ↦ by rw [star_def, mul_conj, CRHeisenberg.normSq_complexPotential],
      CRHeisenberg.crZBar1_mul hum hsum, CRHeisenberg.crZBar1_complexPotential,
      CRHeisenberg.crZBar1_star_complexPotential]; ring
  have hofR : ∀ {f : H1 → ℝ}, ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) 1 f p →
      MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℂ) (fun q ↦ (f q : ℂ)) p := fun hf ↦
    (ofRealCLM.contDiff.contMDiff.mdifferentiable one_ne_zero _).comp p
      (hf.mdifferentiableAt one_ne_zero)
  have hZBP : ZB1 (fun q ↦ (P q : ℂ)) p =
      (U p : ℂ) * p.zCoord + (S p : ℂ) * (-2 * I * p.zCoord * p.complexPotential) := by
    rw [show (fun q : H1 ↦ (P q : ℂ)) = fun q ↦ (S q : ℂ) * (U q : ℂ) by funext q; simp [P],
      CRHeisenberg.crZBar1_mul (hofR hSc) (hofR hUc), hZBS, hZBU]; ring
  have hnh : {q : H1 | q.zCoord ≠ 0} ∈ 𝓝 p :=
    (isOpen_ne.preimage (CRHeisenberg.contMDiff_zCoord (k := 1)).continuous).mem_nhds hz
  have hnev : (fun q : H1 ↦ (‖annulusQ0Coeff q‖ ^ 2 : ℂ)) =ᶠ[𝓝 p]
      fun q ↦ ((P q ^ (-2 / 3 : ℝ) : ℝ) : ℂ) := by
    filter_upwards [hnh] with q hq; rw [← ofReal_pow, norm_annulusQ0Coeff_sq hq]; congr 1
    dsimp only [P, S, U]; rw [Real.mul_rpow (sq_nonneg _) (v4_pos hq).le,
      ← Real.rpow_natCast ‖q.zCoord‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  have ht1 : ZB1 (fun q ↦ (‖annulusQ0Coeff q‖ ^ 2 : ℂ)) p = (-2 / 3 : ℂ) *
      ((P p ^ (-5 / 3 : ℝ) : ℝ) : ℂ) * ((U p : ℂ) * p.zCoord +
        (S p : ℂ) * (-2 * I * p.zCoord * p.complexPotential)) := by
    rw [CRHeisenberg.crZBar1_def, EventuallyEq.crZBar_eq hnev 0, CRHeisenberg.crZBar_eq_crZBar1,
      zb1_rpow (-2 / 3 : ℝ) hPc hPp, hZBP]; norm_num
  let A1 : H1 → ℂ := fun q ↦ star q.zCoord ^ 2
  let A2 : H1 → ℂ := fun q ↦ ((U q ^ (2 / 3 : ℝ) : ℝ) : ℂ)
  let A3 : H1 → ℂ := fun q ↦ ((S q ^ (-4 / 3 : ℝ) : ℝ) : ℂ)
  let A4 : H1 → ℂ := fun q ↦ (q.complexPotential ^ 2)⁻¹
  have hqev : annulusQ0Coeff =ᶠ[𝓝 p] fun q ↦ (A1 q * A2 q) * (A3 q * A4 q) := by
    filter_upwards [hnh] with q _
    have h43 : (S q ^ (-4 / 3 : ℝ) : ℝ) = (‖q.zCoord‖ ^ (8 / 3 : ℝ))⁻¹ := by
      dsimp only [S]; rw [← Real.rpow_natCast ‖q.zCoord‖ 2, ← Real.rpow_mul (norm_nonneg _),
        ← Real.rpow_neg (norm_nonneg _)]; norm_num
    rw [annulusQ0Coeff_def, div_eq_mul_inv, mul_inv]
    dsimp only [A1, A2, A3, A4, U]; rw [h43, ofReal_inv]
  have mdm : ∀ {f g : H1 → ℂ}, MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℂ) f p →
      MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℂ) g p →
      MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℂ) (fun q ↦ f q * g q) p := fun hf hg ↦ by
    rw [CRHeisenberg.mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)] at hf hg ⊢
    exact hf.mul hg
  have mdr : ∀ {f : H1 → ℝ} (a : ℝ), ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) 1 f p → f p ≠ 0 →
      MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℂ) (fun q ↦ ((f q ^ a : ℝ) : ℂ)) p := fun a hf hfp ↦
    CRHeisenberg.mdifferentiableAt_iff_differentiableAt_complexProd.mpr
      ((ofRealCLM.contDiff.contDiffAt.comp _
        ((CRHeisenberg.contMDiffAt_iff_contDiffAt_complexProd.mp hf).rpow_const_of_ne
          (by simpa using hfp))).differentiableAt one_ne_zero)
  have hu2m : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℂ) (fun q : H1 ↦ q.complexPotential ^ 2) p := by
    simpa [sq] using mdm hum hum
  have hA4m : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℂ) A4 p :=
    (CRHeisenberg.mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mpr
      (((CRHeisenberg.mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mp hu2m).inv
        (pow_ne_zero 2 hun))
  have hZBq : ZB1 annulusQ0Coeff p = (A1 p * ((2 / 3 : ℂ) * ((U p ^ (-1 / 3 : ℝ) : ℝ) : ℂ) *
      (-2 * I * p.zCoord * p.complexPotential)) + A2 p * (2 * star p.zCoord)) * (A3 p * A4 p) +
      (A1 p * A2 p) * (A4 p * ((-4 / 3 : ℂ) * ((S p ^ (-7 / 3 : ℝ) : ℝ) : ℂ) * p.zCoord)) := by
    have hA1m : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℂ) A1 p := by simpa [A1, sq] using mdm hszm hszm
    have hA2m := mdr (2 / 3 : ℝ) hUc hUp.ne'; have hA3m := mdr (-4 / 3 : ℝ) hSc hSp.ne'
    rw [CRHeisenberg.crZBar1_def, EventuallyEq.crZBar_eq hqev 0, CRHeisenberg.crZBar_eq_crZBar1,
      CRHeisenberg.crZBar1_mul (mdm hA1m hA2m) (mdm hA3m hA4m), CRHeisenberg.crZBar1_mul hA1m hA2m,
      CRHeisenberg.crZBar1_mul hA3m hA4m,
      show ZB1 A1 p = 2 * star p.zCoord by
        rw [CRHeisenberg.crZBar1_def, CRHeisenberg.crZBar_pow 0 hszm 2,
          CRHeisenberg.crZBar_eq_crZBar1, CRHeisenberg.crZBar1_star_zCoord]; ring,
      show ZB1 A2 p = (2 / 3 : ℂ) * ((U p ^ (-1 / 3 : ℝ) : ℝ) : ℂ) *
          (-2 * I * p.zCoord * p.complexPotential) by rw [zb1_rpow _ hUc hUp, hZBU]; norm_num,
      show ZB1 A3 p = (-4 / 3 : ℂ) * ((S p ^ (-7 / 3 : ℝ) : ℝ) : ℂ) * p.zCoord by
        rw [zb1_rpow _ hSc hSp, hZBS]; norm_num,
      show ZB1 A4 p = 0 by
        rw [CRHeisenberg.crZBar1_def, CRHeisenberg.crZBar_inv 0 hu2m (pow_ne_zero 2 hun),
          CRHeisenberg.crZBar_pow 0 hum 2, CRHeisenberg.crZBar_eq_crZBar1,
          CRHeisenberg.crZBar1_complexPotential]; simp]; ring
  have hszn := star_ne_zero.mpr hz; have hsun := star_ne_zero.mpr hun
  have hzz : p.zCoord * star p.zCoord = (S p : ℂ) := by rw [star_def, mul_conj, normSq_eq_norm_sq]
  have huu : p.complexPotential * star p.complexPotential = (U p : ℂ) := by
    rw [star_def, mul_conj, CRHeisenberg.normSq_complexPotential]
  have hZBl : ZB1 annulusQ0Coeff p = annulusQ0Coeff p *
      ((2 : ℂ) / (3 * star p.zCoord) - (4 * I * p.zCoord) / (3 * star p.complexPotential)) := by
    rw [hqev.self_of_nhds, hZBq,
      show ((U p ^ (-1 / 3 : ℝ) : ℝ) : ℂ) = A2 p * (U p : ℂ)⁻¹ by
        dsimp only [A2]; rw [← ofReal_inv, ← Real.rpow_neg_one (U p), ← ofReal_mul,
          ← Real.rpow_add hUp]; norm_num,
      show ((S p ^ (-7 / 3 : ℝ) : ℝ) : ℂ) = A3 p * (S p : ℂ)⁻¹ by
        dsimp only [A3]; rw [← ofReal_inv, ← Real.rpow_neg_one (S p), ← ofReal_mul,
          ← Real.rpow_add hSp]; norm_num, ← huu, ← hzz]; dsimp only [A1]
    field_simp [ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hUp _).ne',
      ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hSp _).ne',
      inv_ne_zero (pow_ne_zero 2 hun), hz, hszn, hun, hsun]; ring
  have hsq0 : star (annulusQ0Coeff p) * annulusQ0Coeff p = ((P p ^ (-2 / 3 : ℝ) : ℝ) : ℂ) := by
    rw [mul_comm, star_def, mul_conj, normSq_eq_norm_sq, norm_annulusQ0Coeff_sq hz]; congr 1
    dsimp only [P, S, U]; rw [Real.mul_rpow (sq_nonneg _) hUp.le, ← Real.rpow_natCast ‖p.zCoord‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]; norm_num; exact Or.inl rfl
  rw [ht1, show ((P p ^ (-5 / 3 : ℝ) : ℝ) : ℂ) = ((P p ^ (-2 / 3 : ℝ) : ℝ) : ℂ) *
      ((S p : ℂ) * (U p : ℂ))⁻¹ by rw [← ofReal_mul, ← ofReal_inv, ← Real.rpow_neg_one (S p * U p),
        ← ofReal_mul, ← Real.rpow_add hPp]; norm_num,
    hZBl, ← mul_assoc (star (annulusQ0Coeff p)), hsq0, ← huu, ← hzz]
  field_simp [hz, hszn, hun, hsun]; ring

/-! ### Shared Polar-Elliptic Diffeomorphism and Haar-Integration Infrastructure -/

/-- Polar-elliptic trigonometric identities on `(u, v)` for `v ∈ Ioo 0 π`. -/
theorem polar_ids {u v : ℝ} (hv : v ∈ Ioo 0 π) :
    let z0 : ℝ := √(Real.exp u * Real.sin v); let t0 : ℝ := Real.exp u * Real.cos v
    0 < z0 ∧ z0 ^ 2 = Real.exp u * Real.sin v ∧ t0 ^ 2 + z0 ^ 4 = Real.exp (2 * u) ∧
      √(t0 ^ 2 + z0 ^ 4) = Real.exp u ∧ Real.log √(t0 ^ 2 + z0 ^ 4) = u ∧
      Real.arccos (t0 / √(t0 ^ 2 + z0 ^ 4)) = v := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2; have he := Real.exp_pos u
  have hsq := Real.sq_sqrt (mul_pos he hsin).le
  have hR2 : (rexp u * rcos v) ^ 2 + √(rexp u * rsin v) ^ 4 = rexp (2 * u) := by
    rw [show √(rexp u * rsin v) ^ 4 = (√(rexp u * rsin v) ^ 2) ^ 2 by ring, hsq,
      show (rexp u * rcos v) ^ 2 + (rexp u * rsin v) ^ 2 = rexp u ^ 2 * (rcos v ^ 2 + rsin v ^ 2) by
        ring, Real.cos_sq_add_sin_sq, mul_one, ← Real.exp_nat_mul]; norm_num
  have hR : √((rexp u * rcos v) ^ 2 + √(rexp u * rsin v) ^ 4) = rexp u := by
    rw [hR2, show rexp (2 * u) = rexp u ^ 2 by rw [← Real.exp_nat_mul]; norm_num,
      Real.sqrt_sq he.le]
  exact ⟨Real.sqrt_pos.mpr (mul_pos he hsin), hsq, hR2, hR, by rw [hR, Real.log_exp],
    by rw [hR, mul_div_cancel_left₀ _ he.ne', Real.arccos_cos hv.1.le hv.2.le]⟩

private lemma div_bds {rz t : ℝ} (hrz : 0 < rz) :
    -1 < t / √(t ^ 2 + rz ^ 4) ∧ t / √(t ^ 2 + rz ^ 4) < 1 := by
  have hR := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg t) (pow_pos hrz 4))
  have hlt := (abs_lt).mp (Real.sqrt_sq_eq_abs t ▸
    Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (pow_pos hrz 4)))
  exact ⟨(lt_div_iff₀ hR).mpr (by linarith [hlt.1]), (div_lt_one hR).mpr hlt.2⟩

private lemma r4_bounds {R4 r : ℝ} (hr : 0 ≤ r) :
    (1 < √√R4 ∧ √√R4 < r) ↔ 1 < √R4 ∧ √R4 < r ^ 2 :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith [Real.sq_sqrt (Real.sqrt_nonneg R4), Real.sqrt_nonneg √R4],
    by rw [← Real.sq_sqrt (Real.sqrt_nonneg R4)]; exact pow_lt_pow_left₀ h2 (Real.sqrt_nonneg _)
        two_ne_zero⟩,
   fun ⟨h1, h2⟩ ↦ ⟨Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one h1,
    (Real.sqrt_sq hr).symm ▸ Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) h2⟩⟩

/-- Polar-elliptic parameter membership for points `p ∈ puncturedKoranyiAnnulus r`. -/
theorem rad_mem {r : ℝ} {p : CRHeisenberg 1} (hp : p ∈ puncturedKoranyiAnnulus r) :
    Real.log √(p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ∈ Ioo 0 (2 * Real.log r) ∧
      Real.arccos (p.vert / √(p.vert ^ 2 + ‖p.zCoord‖ ^ 4)) ∈ Ioo 0 π ∧
      0 < √(p.vert ^ 2 + ‖p.zCoord‖ ^ 4) := by
  have hR := Real.sqrt_pos.mpr (v4_pos hp.2)
  have hr0 : 0 ≤ r := (zero_lt_one.trans (hp.1.1.trans hp.1.2)).le
  have hb := (r4_bounds hr0).mp
    (by simpa [CRHeisenberg.koranyiNorm_eq_zCoord, add_comm] using hp.1)
  obtain ⟨hn, hd⟩ := div_bds (t := p.vert) (norm_pos_iff.mpr hp.2)
  exact ⟨⟨Real.log_pos hb.1, by rw [show 2 * rlog r = rlog (r ^ 2) by rw [Real.log_pow]; norm_num]
                                exact Real.log_lt_log hR hb.2⟩,
    ⟨Real.arccos_pos.mpr hd, Real.arccos_lt_pi.mpr hn⟩, hR⟩

/-- Parametrization `(u, v, θ) ↦ (√(e^u sin v) e^{i θ + φ(u, v)}, e^u cos v)`. -/
def slitLeafMap (φ : ℝ × ℝ → ℂ) (uvθ : ℝ × ℝ × ℝ) : CRHeisenberg 1 :=
  mk1 (√(rexp uvθ.1 * rsin uvθ.2.1) * cexp ((uvθ.2.2 : ℂ) * I) * cexp (φ (uvθ.1, uvθ.2.1)))
    (rexp uvθ.1 * rcos uvθ.2.1)

/-- Slit phase coordinate `z * exp(-φ(log R, arccos(t / R)))`. -/
def slitLeafCoord (φ : ℝ × ℝ → ℂ) (p : CRHeisenberg 1) : ℂ :=
  let R := √(p.vert ^ 2 + ‖p.zCoord‖ ^ 4); p.zCoord * cexp (-φ (rlog R, racos (p.vert / R)))

private lemma cd_rad {p : H1} (hz : p.zCoord ≠ 0) :
    ContDiffAt ℝ ∞ (fun zt : ℂ × ℝ ↦ rlog √(zt.2 ^ 2 + (zt.1.re ^ 2 + zt.1.im ^ 2) ^ 2))
        (p.zCoord, p.vert) ∧ ContDiffAt ℝ ∞ (fun zt : ℂ × ℝ ↦
        racos (zt.2 / √(zt.2 ^ 2 + (zt.1.re ^ 2 + zt.1.im ^ 2) ^ 2))) (p.zCoord, p.vert) := by
  have hRp := v4_pos hz; have hRn : p.vert ^ 2 + (p.zCoord.re ^ 2 + p.zCoord.im ^ 2) ^ 2 ≠ 0 := by
    rw [nsq_eq, ← pow_mul]; exact hRp.ne'
  have hsn : √(p.vert ^ 2 + (p.zCoord.re ^ 2 + p.zCoord.im ^ 2) ^ 2) ≠ 0 := by
    rw [nsq_eq, ← pow_mul]; exact (Real.sqrt_pos.mpr hRp).ne'
  have hRc : ContDiffAt ℝ ∞ (fun zt : ℂ × ℝ ↦ √(zt.2 ^ 2 + (zt.1.re ^ 2 + zt.1.im ^ 2) ^ 2))
      (p.zCoord, p.vert) := ((contDiff_snd.pow 2).contDiffAt.add
    ((cd_zsq p.zCoord p.vert).pow 2)).sqrt hRn
  obtain ⟨hn, hd⟩ := div_bds (t := p.vert) (norm_pos_iff.mpr hz)
  rw [show ‖p.zCoord‖ ^ 4 = (‖p.zCoord‖ ^ 2) ^ 2 by ring, ← nsq_eq] at hn hd; refine ⟨?_, ?_⟩
  · change ContDiffAt ℝ ∞ (rlog ∘ fun zt : ℂ × ℝ ↦ √(zt.2 ^ 2 + (zt.1.re ^ 2 + zt.1.im ^ 2) ^ 2)) _
    exact (Real.contDiffAt_log.mpr hsn).comp (p.zCoord, p.vert) hRc
  · change ContDiffAt ℝ ∞ (racos ∘ fun zt : ℂ × ℝ ↦
      zt.2 / √(zt.2 ^ 2 + (zt.1.re ^ 2 + zt.1.im ^ 2) ^ 2)) _
    exact (Real.contDiffAt_arccos hn.ne' hd.ne).comp (p.zCoord, p.vert)
      (contDiff_snd.contDiffAt.div hRc hsn)

private lemma cd_slit {φ : ℝ × ℝ → ℂ} (hφ : ContDiffOn ℝ ∞ φ (univ ×ˢ Ioo 0 π)) {p : H1}
    (hz : p.zCoord ≠ 0) :
    ContDiffAt ℝ ∞ (fun zt : ℂ × ℝ ↦ slitLeafCoord φ (mk1 zt.1 zt.2)) (p.zCoord, p.vert) := by
  obtain ⟨hl, ha⟩ := cd_rad hz; obtain ⟨hn, hd⟩ := div_bds (t := p.vert) (norm_pos_iff.mpr hz)
  have hm : racos (p.vert / √(p.vert ^ 2 + (p.zCoord.re ^ 2 + p.zCoord.im ^ 2) ^ 2)) ∈ Ioo 0 π := by
    rw [nsq_eq, ← pow_mul]; exact ⟨Real.arccos_pos.mpr hd, Real.arccos_lt_pi.mpr hn⟩
  have hφc := (hφ.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hm⟩)).comp
    (p.zCoord, p.vert) (hl.prodMk ha)
  rw [show (fun zt : ℂ × ℝ ↦ slitLeafCoord φ (mk1 zt.1 zt.2)) = fun zt : ℂ × ℝ ↦ zt.1 *
      cexp (-φ (rlog √(zt.2 ^ 2 + (zt.1.re ^ 2 + zt.1.im ^ 2) ^ 2),
        racos (zt.2 / √(zt.2 ^ 2 + (zt.1.re ^ 2 + zt.1.im ^ 2) ^ 2)))) by
    funext zt; simp [slitLeafCoord, nsq_eq, ← pow_mul]]
  exact contDiff_fst.contDiffAt.mul (contDiff_exp.contDiffAt.comp (p.zCoord, p.vert) hφc.neg)

/-- General smooth `PartialDiffeomorph` for polar-elliptic slit parametrizations. -/
def slitLeafDiffeomorph (φ : ℝ × ℝ → ℂ) (hφ_cd : ContDiffOn ℝ ∞ φ (univ ×ˢ Ioo 0 π))
    (hφ_im : ∀ uv, (φ uv).re = 0) {r : ℝ} (hr : 0 ≤ r) :
    PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E3) (ℝ × ℝ × ℝ) (CRHeisenberg 1) ∞ where
  toFun := slitLeafMap φ
  invFun p := let R := √(p.vert ^ 2 + ‖p.zCoord‖ ^ 4)
    (rlog R, racos (p.vert / R), arg (slitLeafCoord φ p))
  source := Ioo 0 (2 * rlog r) ×ˢ (Ioo 0 π ×ˢ Ioo (-π) π)
  target := {p ∈ puncturedKoranyiAnnulus r | slitLeafCoord φ p ∈ slitPlane}
  map_source' := by
    rintro ⟨u, v, θ⟩ ⟨hu, hv, hθ⟩; dsimp only at hu hv hθ
    obtain ⟨hz0, _, _, hR, hlogR, harcR⟩ := polar_ids hv
    have hnz : ‖(slitLeafMap φ (u, v, θ)).zCoord‖ = √(rexp u * rsin v) := by
      simp [slitLeafMap, norm_exp, hφ_im, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hkn : CRHeisenberg.koranyiNorm (slitLeafMap φ (u, v, θ)) = rexp (u / 2) := by
      rw [CRHeisenberg.koranyiNorm_eq_zCoord, add_comm, hnz]; dsimp only [slitLeafMap]
      rw [CRHeisenberg.vert_mk1, hR, show rexp u = rexp (u / 2) ^ 2 by
        rw [← Real.exp_nat_mul]; simp; ring, Real.sqrt_sq (Real.exp_pos _).le]
    have hrp : 0 < r := lt_of_le_of_ne hr (by rintro rfl; simp at hu)
    have hsc : slitLeafCoord φ (slitLeafMap φ (u, v, θ)) =
        (√(rexp u * rsin v) : ℂ) * cexp ((θ : ℂ) * I) := by
      dsimp only [slitLeafCoord]; rw [hnz]; dsimp only [slitLeafMap]
      rw [CRHeisenberg.zCoord_mk1, CRHeisenberg.vert_mk1, hlogR, harcR, mul_assoc,
        ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    refine ⟨⟨⟨by rw [hkn, Real.one_lt_exp_iff]; linarith [hu.1],
      by rw [hkn, ← Real.lt_log_iff_exp_lt hrp]; linarith [hu.2]⟩,
      by rw [← norm_ne_zero_iff, hnz]; exact hz0.ne'⟩, ?_⟩
    rw [hsc, mem_slitPlane_iff_arg, arg_real_mul _ hz0, arg_exp_mul_I,
      (toIocMod_eq_self Real.two_pi_pos).2 ⟨hθ.1, by linarith [hθ.2]⟩]
    exact ⟨hθ.2.ne, mul_ne_zero (ofReal_ne_zero.mpr hz0.ne') (Complex.exp_ne_zero _)⟩
  map_target' := by
    rintro p ⟨hp, hsl⟩; obtain ⟨hu, hv, _⟩ := rad_mem hp
    exact ⟨hu, hv, ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) (mem_slitPlane_iff_arg.mp hsl).1⟩⟩
  left_inv' := by
    rintro ⟨u, v, θ⟩ ⟨_, hv, hθ⟩; dsimp only at hv hθ
    obtain ⟨hz0, _, _, _, hlogR, harcR⟩ := polar_ids hv
    have hnm : ‖(√(rexp u * rsin v) : ℂ) * cexp ((θ : ℂ) * I) * cexp (φ (u, v))‖ =
        √(rexp u * rsin v) := by simp [norm_exp, hφ_im, abs_of_nonneg (Real.sqrt_nonneg _)]
    ext <;> dsimp only [slitLeafCoord, slitLeafMap] <;>
      rw [CRHeisenberg.zCoord_mk1, CRHeisenberg.vert_mk1, hnm]
    · exact hlogR
    · exact harcR
    · rw [hlogR, harcR, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one,
        arg_real_mul _ hz0, arg_exp_mul_I]
      exact (toIocMod_eq_self Real.two_pi_pos).2 ⟨hθ.1, by linarith [hθ.2]⟩
  right_inv' := by
    rintro p ⟨hp, _⟩; obtain ⟨_, _, hR⟩ := rad_mem hp
    set R := √(p.vert ^ 2 + ‖p.zCoord‖ ^ 4); set v := racos (p.vert / R)
    obtain ⟨hn, hd⟩ := div_bds (t := p.vert) (norm_pos_iff.mpr hp.2)
    have hsin : rsin v = ‖p.zCoord‖ ^ 2 / R := by
      rw [Real.sin_arccos, div_pow, one_sub_div (pow_ne_zero 2 hR.ne'),
        show R ^ 2 - p.vert ^ 2 = (‖p.zCoord‖ ^ 2) ^ 2 by rw [Real.sq_sqrt (v4_pos hp.2).le]; ring,
        Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq hR.le]
    have hnw : (‖p.zCoord‖ : ℂ) = (‖p.zCoord * cexp (-φ (rlog R, v))‖ : ℂ) := by
      congr 1; simp [norm_exp, hφ_im]
    apply CRHeisenberg.ext1
    · dsimp only [slitLeafMap, slitLeafCoord]; rw [CRHeisenberg.zCoord_mk1, Real.exp_log hR, hsin,
        mul_div_cancel₀ _ hR.ne', Real.sqrt_sq (norm_nonneg _), hnw, norm_mul_exp_arg_mul_I,
        mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    · dsimp only [slitLeafMap]; rw [CRHeisenberg.vert_mk1, Real.exp_log hR,
        Real.cos_arccos hn.le hd.le, mul_div_cancel₀ _ hR.ne']
  open_source := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  open_target := by
    change IsOpen (puncturedKoranyiAnnulus r ∩ (slitLeafCoord φ) ⁻¹' slitPlane)
    rw [isOpen_iff_mem_nhds]; rintro p ⟨hp, hsl⟩
    have hcd : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℂ) ∞ (slitLeafCoord φ) p :=
      CRHeisenberg.contMDiffAt_iff_contDiffAt_complexProd.mpr (cd_slit hφ_cd hp.2)
    exact inter_mem ((isOpen_puncturedKoranyiAnnulus r).mem_nhds hp)
      (hcd.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hsl))
  contMDiffOn_toFun := by
    let g : ℝ × ℝ × ℝ → ℂ × ℝ := fun uvθ ↦ (√(rexp uvθ.1 * rsin uvθ.2.1) *
      cexp ((uvθ.2.2 : ℂ) * I) * cexp (φ (uvθ.1, uvθ.2.1)), rexp uvθ.1 * rcos uvθ.2.1)
    rw [(funext fun _ ↦ rfl : slitLeafMap φ = (cProdD).symm ∘ g)]
    refine ((cProdD).symm.contMDiff.contMDiffOn (s := univ)).comp
      (ContDiffOn.contMDiffOn fun uvθ ⟨_, hv, _⟩ ↦ ?_) (fun _ _ ↦ trivial)
    have hpos := mul_pos (Real.exp_pos uvθ.1) (Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2)
    have hsc : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℝ ↦ √(rexp x.1 * rsin x.2.1)) uvθ :=
      ((Real.contDiff_exp.comp contDiff_fst).mul
        (Real.contDiff_sin.comp (contDiff_fst.comp contDiff_snd))).contDiffAt.sqrt hpos.ne'
    have hφa := (hφ_cd.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hv⟩)).comp
      uvθ (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
    have heθ : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ ↦ ((x.2.2 : ℂ) * I)) :=
      (ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)).mul contDiff_const
    exact (((ofRealCLM.contDiff.contDiffAt.comp uvθ hsc).mul
      (contDiff_exp.contDiffAt.comp uvθ heθ.contDiffAt)).mul
        (contDiff_exp.contDiffAt.comp uvθ hφa)).prodMk (((Real.contDiff_exp.comp contDiff_fst).mul
          (Real.contDiff_cos.comp (contDiff_fst.comp contDiff_snd))).contDiffAt)
      |>.contDiffWithinAt
  contMDiffOn_invFun := by
    intro p ⟨hp, hsl⟩; refine ContMDiffAt.contMDiffWithinAt ?_
    rw [CRHeisenberg.contMDiffAt_iff_contDiffAt_complexProd]; obtain ⟨hl, ha⟩ := cd_rad hp.2
    have harg := (contDiffAt_arg hsl).comp (p.zCoord, p.vert) (cd_slit hφ_cd hp.2)
    rw [show (fun zt : ℂ × ℝ ↦ (let q := mk1 zt.1 zt.2; let R := √(q.vert ^ 2 + ‖q.zCoord‖ ^ 4)
        (rlog R, racos (q.vert / R), arg (slitLeafCoord φ q)))) =
        fun zt : ℂ × ℝ ↦ (rlog √(zt.2 ^ 2 + (zt.1.re ^ 2 + zt.1.im ^ 2) ^ 2),
          racos (zt.2 / √(zt.2 ^ 2 + (zt.1.re ^ 2 + zt.1.im ^ 2) ^ 2)),
          arg (slitLeafCoord φ (mk1 zt.1 zt.2))) by funext zt; simp [nsq_eq, ← pow_mul]]
    exact hl.prodMk (ha.prodMk harg)

private lemma cont_pPol : Continuous pPol := by
  rw [show (pPol : ℝ × ℝ → ℂ) = fun p ↦ (p.1 : ℂ) * ((rcos p.2 : ℂ) + (rsin p.2 : ℂ) * I) by
    ext p; simp [Complex.polarCoord_symm_apply]]; fun_prop

/-- Polar coordinate integration formula for `HomogeneousGroup.haarMeasure (CRHeisenberg 1)`. -/
theorem haar_lintegral_polar {F : CRHeisenberg 1 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1)) =
      ∫⁻ rz in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π, ∫⁻ t : ℝ,
        ENNReal.ofReal rz *
          F (CRHeisenberg.mk1 ((rz : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) t) := by
  have hFc : Measurable (fun zt : ℂ × ℝ ↦ F (mk1 zt.1 zt.2)) :=
    hF.comp (cProdD).symm.continuous.measurable
  have h1 : ∫⁻ p, F p ∂μH = ∫⁻ zt : ℂ × ℝ, F (mk1 zt.1 zt.2) := by
    have := CRHeisenberg.measurePreserving_complexProd.lintegral_comp_emb
      (cProdD).toHomeomorph.measurableEmbedding (fun zt : ℂ × ℝ ↦ F (mk1 zt.1 zt.2))
    rw [← this]; exact lintegral_congr fun p ↦ by simp
  rw [h1, Measure.volume_eq_prod, lintegral_prod _ hFc.aemeasurable,
    ← Complex.lintegral_comp_polarCoord_symm]
  have hpm : Measurable (fun p : ℝ × ℝ ↦ ofR p.1 * ∫⁻ t : ℝ, F (mk1 (pPol p) t)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (Measurable.lintegral_prod_right'
      (hFc.comp ((cont_pPol.comp continuous_fst).measurable.prodMk measurable_snd)))
  change ∫⁻ p in Ioi 0 ×ˢ Ioo (-π) π, ofR p.1 * ∫⁻ t : ℝ, F (mk1 (pPol p) t) = _
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hpm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun rz _ ↦
    setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hpol : pPol (rz, θ) = (rz : ℂ) * cexp ((θ : ℂ) * I) := by
    rw [Complex.polarCoord_symm_apply, exp_mul_I]; simp
  simp_rw [hpol]

/-- The slit complement in `puncturedKoranyiAnnulus r` has Haar measure zero. -/
theorem haar_diff_slit (φ : ℝ × ℝ → ℂ) (hφ_cd : ContDiffOn ℝ ∞ φ (univ ×ˢ Ioo 0 π))
    (hφ_im : ∀ uv, (φ uv).re = 0) {r : ℝ} (hr : 0 ≤ r) :
    HomogeneousGroup.haarMeasure (CRHeisenberg 1)
      (puncturedKoranyiAnnulus r \ (slitLeafDiffeomorph φ hφ_cd hφ_im hr).target) = 0 := by
  set S := puncturedKoranyiAnnulus r \ (slitLeafDiffeomorph φ hφ_cd hφ_im hr).target
  have hS : MeasurableSet S := (isOpen_puncturedKoranyiAnnulus r).measurableSet.diff
    (slitLeafDiffeomorph φ hφ_cd hφ_im hr).open_target.measurableSet
  rw [← lintegral_indicator_one hS,
    haar_lintegral_polar (F := S.indicator 1) (measurable_const.indicator hS)]
  have h0 : ∀ rz ∈ Ioi (0 : ℝ), (∫⁻ θ in Ioo (-π) π, ∫⁻ t : ℝ,
      ofR rz * S.indicator 1 (mk1 ((rz : ℂ) * cexp ((θ : ℂ) * I)) t)) = 0 := by
    intro rz hrz; simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [mul_eq_zero]; right
    have hpol' : ∀ θ : ℝ, (rz : ℂ) * cexp ((θ : ℂ) * I) = pPol (rz, θ) := fun θ ↦ by
      rw [Complex.polarCoord_symm_apply, exp_mul_I]; simp
    simp_rw [hpol']
    have hsm : Measurable (fun θt : ℝ × ℝ ↦ S.indicator (1 : H1 → ℝ≥0∞)
        (mk1 (pPol (rz, θt.1)) θt.2)) :=
      (measurable_const.indicator hS).comp ((cProdD).symm.continuous.measurable.comp
        ((cont_pPol.comp (continuous_const.prodMk continuous_fst)).measurable.prodMk
          measurable_snd))
    rw [lintegral_lintegral_swap hsm.aemeasurable]
    have ht0 : ∀ t : ℝ, (∫⁻ θ in Ioo (-π) π,
        S.indicator (1 : H1 → ℝ≥0∞) (mk1 (pPol (rz, θ)) t)) = 0 := fun t ↦ by
      set ψ := (φ (rlog √(t ^ 2 + rz ^ 4), racos (t / √(t ^ 2 + rz ^ 4)))).im
      set Z := {θ ∈ Ioo (-π) π | cexp (((θ - ψ : ℝ) : ℂ) * I) ∉ slitPlane}
      have hZ : MeasurableSet Z := measurableSet_Ioo.inter (isOpen_slitPlane.measurableSet.compl
        |>.preimage (continuous_exp.comp ((continuous_ofReal.comp
          (continuous_id.sub continuous_const)).mul continuous_const)).measurable)
      have hZs : Z.Subsingleton := by
        rintro θ₁ ⟨h1, hn1⟩ θ₂ ⟨h2, hn2⟩
        have heq : ∀ {θ : ℝ}, cexp (((θ - ψ : ℝ) : ℂ) * I) ∉ slitPlane →
            cexp (((θ - ψ : ℝ) : ℂ) * I) = -1 := fun {θ} hn ↦ by
          set w := cexp (((θ - ψ : ℝ) : ℂ) * I)
          rw [mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hn
          have hw : w.re ^ 2 = 1 := by
            have hnw : ‖w‖ ^ 2 = 1 := by rw [show ‖w‖ = 1 from norm_exp_ofReal_mul_I _, one_pow]
            rw [Complex.sq_norm, normSq_apply, hn.2] at hnw; linarith
          exact Complex.ext ((sq_eq_one_iff.mp hw).resolve_left (by linarith [hn.1]))
            (by simp [hn.2])
        obtain ⟨n, hn⟩ := exp_eq_one_iff.mp (show cexp (((θ₁ - θ₂ : ℝ) : ℂ) * I) = 1 by
          rw [show cexp (((θ₁ - θ₂ : ℝ) : ℂ) * I) = cexp (((θ₁ - ψ : ℝ) : ℂ) * I) /
              cexp (((θ₂ - ψ : ℝ) : ℂ) * I) by rw [← Complex.exp_sub]; congr 1; push_cast; ring,
            heq hn1, heq hn2]; norm_num)
        have him : θ₁ - θ₂ = (n : ℝ) * (2 * π) := by
          have h := congrArg Complex.im hn; simp [mul_comm (2 * π)] at h; linarith
        rcases lt_trichotomy n 0 with h | rfl | h
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
          nlinarith [Real.pi_pos, h1.1, h2.2]
        · simp at him; linarith
        · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt h
          nlinarith [Real.pi_pos, h1.2, h2.1]
      refine le_antisymm ?_ bot_le
      calc ∫⁻ θ in Ioo (-π) π, S.indicator 1 (mk1 (pPol (rz, θ)) t)
          ≤ ∫⁻ θ in Ioo (-π) π, Z.indicator (1 : ℝ → ℝ≥0∞) θ := setLIntegral_mono
            (measurable_const.indicator hZ) fun θ hθ ↦ by
            by_cases hm : mk1 (pPol (rz, θ)) t ∈ S
            · have hsl : slitLeafCoord φ (mk1 (pPol (rz, θ)) t) ∉ slitPlane :=
                fun h ↦ hm.2 ⟨hm.1, h⟩
              have hpol : pPol (rz, θ) = (rz : ℂ) * cexp ((θ : ℂ) * I) := by
                rw [Complex.polarCoord_symm_apply, exp_mul_I]; simp
              have hnm : ‖pPol (rz, θ)‖ = rz := by
                simp [Complex.polarCoord_symm_apply, abs_of_pos hrz]
              have hφe : φ (rlog √(t ^ 2 + rz ^ 4), racos (t / √(t ^ 2 + rz ^ 4))) =
                  (ψ : ℂ) * I := by rw [← re_add_im (φ _), hφ_im]; simp [ψ]
              have hsc : slitLeafCoord φ (mk1 (pPol (rz, θ)) t) =
                  (rz : ℂ) * cexp (((θ - ψ : ℝ) : ℂ) * I) := by
                dsimp only [slitLeafCoord]; rw [CRHeisenberg.zCoord_mk1, CRHeisenberg.vert_mk1, hnm,
                  hpol, hφe, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
              rw [hsc] at hsl; have hθZ : θ ∈ Z := ⟨hθ, fun h ↦ hsl (by
                rw [mem_slitPlane_iff] at h ⊢
                exact h.imp (fun h1 ↦ by simpa using mul_pos hrz h1)
                  (fun h2 ↦ by simpa [hrz.ne'] using h2))⟩
              rw [indicator_of_mem hm, indicator_of_mem hθZ]; rfl
            · rw [indicator_of_notMem hm]; exact bot_le
        _ ≤ ∫⁻ θ, Z.indicator (1 : ℝ → ℝ≥0∞) θ := setLIntegral_le_lintegral _ _
        _ = 0 := by
          rw [lintegral_indicator hZ]; exact setLIntegral_measure_zero _ _ (hZs.measure_zero _)
    simp_rw [ht0, lintegral_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi h0, lintegral_zero]

end Papers.arxiv_2012_02694
