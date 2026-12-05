module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Huber, "Generating from the Strauss
   Process using stitching", arXiv:2012.08665 (v1), https://arxiv.org/abs/2012.08665. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.RejectionSampling
public import PaperLib.Probability.PointProcess.ContinuumGibbs.Basic
public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import TauCeti.Probability.Independence.InfinitePi
public import TauCeti.Probability.ProductMeasure

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-!
# Strauss Point Process Model and Acceptance–Rejection Sampling

Formalization of the Strauss point process model, its unnormalized density representations,
local stability, continuum Gibbs specification bridge, and the basic acceptance–rejection
algorithm `AR-Strauss(S, γ, r, λ)` from Section 1 of Mark Huber,
*Generating from the Strauss Process using stitching* (`arXiv:2012.08665v1`,
`draft-svmult.tex`, lines 58–116).

## Main declarations
- `straussRefMeasure`, `ae_finite_inter_straussRefMeasure`: Poisson reference measure and a.s.
  finiteness of `ω.pts ∩ S`.
- `straussPairPotential`, `straussClosePairCount`, `straussClosePairCountFin`,
  `straussClosePairCount_eq_natCast_of_finite`: indicator pair potential and close-pair counts.
- `straussFactor`, `straussWeightENN`, `straussDensity`, `straussDensity_eq_pow_of_finite`,
  `straussClosePairCountFin_pow_eq_prod_powersetCard`, `straussClosePairCountFin_pow_eq_prod_fin`,
  `straussFactor_nonneg_and_le_one`, `straussDensity_insertPt_le`: Strauss density, product
  factorizations, penalty bounds, and local stability (`K = 1`).
- `straussGibbsPotential`, `straussGibbsBeta`, `straussWeightENN_eq_windowBoltzmannWeight`,
  `rejectionTargetMeasure_straussRefMeasure_eq_gibbsSpecMeasure`,
  `exp_neg_mul_volume_le_integral_straussDensity`, `integral_straussDensity_pos`:
  continuum Gibbs bridge and strict positivity of `Z_h > 0`.
- `straussPointCount`, `straussOrderedPt`, `straussOrderedEquiv`, `arStraussTrialMeasure`,
  `arStraussAccept`, `arStraussStreamMeasure`, `arStraussOutput`, `ae_terminates_arStrauss`,
  `map_arStraussOutput_arStraussStreamMeasure`: canonical enumeration, `AR-Strauss` laws,
  a.s. termination, and exact recovery of the Strauss Gibbs measure.
- `integral_straussDensity_fig1_hardCore_pos`, `map_arStraussOutput_fig1_hardCore`,
  `integral_straussDensity_fig1_softCore_pos`, `map_arStraussOutput_fig1_softCore`:
  Figure 1 benchmark witnesses on `[0, 1]^2` (`rate = 200`, `r = 3 / 20`).

## Source correspondence
- `draft-svmult.tex` (Section 1, lines 58–116):
  - Lines 61–64: `straussRefMeasure`, `ae_finite_inter_straussRefMeasure`.
  - Lines 65–68, Eq. (67): `straussClosePairCount`, `straussClosePairCountFin`,
    `straussClosePairCount_eq_natCast_of_finite`, `straussDensity_eq_pow_of_finite`.
  - Lines 70–76, Eq. (72): `straussFactor`, `straussFactor_nonneg_and_le_one`,
    `straussClosePairCountFin_pow_eq_prod_powersetCard`,
    `straussClosePairCountFin_pow_eq_prod_fin`.
  - Lines 78–91 (`AR-Strauss`): `straussPointCount`, `straussOrderedPt`, `straussOrderedEquiv`,
    `arStraussTrialMeasure`, `arStraussAccept`, `infinitePi_uniform_arStraussAccept`,
    `arStraussTrialMeasure_real_accept_eq`, `arStraussStreamMeasure`, `arStraussOutput`,
    `ae_terminates_arStrauss`, `map_arStraussOutput_arStraussStreamMeasure`.
  - Line 101: `straussDensity_insertPt_le`.
  - Lines 107–114 (Figure 1): `integral_straussDensity_fig1_hardCore_pos`,
    `map_arStraussOutput_fig1_hardCore`, `integral_straussDensity_fig1_softCore_pos`,
    `map_arStraussOutput_fig1_softCore`.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_08665

/-! ### 1. Reference Poisson point process and almost-sure finiteness -/
section ReferenceProcess

/-- Homogeneous Poisson reference measure of intensity `rate` on `S ⊆ ℝ^d`. -/
def straussRefMeasure (d : ℕ) (rate : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (PointConfig (EuclideanSpace ℝ (Fin d))) := windowPoissonConfigMeasure rate volume S
theorem straussRefMeasure_def (d : ℕ) (rate : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin d))) :
    straussRefMeasure d rate S = windowPoissonConfigMeasure rate volume S := (rfl)

/-- `straussRefMeasure d rate S` is a probability measure. -/
instance instIsProbabilityMeasureStraussRefMeasure (d : ℕ) (rate : ℝ≥0)
    (S : Set (EuclideanSpace ℝ (Fin d))) : IsProbabilityMeasure (straussRefMeasure d rate S) := by
  rw [straussRefMeasure_def]; infer_instance

private lemma nontrivial_euclideanSpace_of_ne_zero {d : ℕ} (hd : d ≠ 0) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨0, WithLp.toLp 2 fun _ ↦ 1, fun h ↦ by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, Nat.pos_of_ne_zero hd⟩) h⟩⟩

/-- For measurable `S ⊆ ℝ^d`, `PointConfig.empty` has mass at least `exp (-rate * volume S)`. -/
theorem straussRefMeasure_singleton_empty_ge {d : ℕ} (rate : ℝ≥0)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    expNegENNReal ((rate : ℝ≥0∞) * volume S) ≤ straussRefMeasure d rate S {PointConfig.empty} := by
  by_cases hd : d = 0
  · subst hd
    have hsub : {ξ : Measure (EuclideanSpace ℝ (Fin 0)) | ξ S = 0} ⊆
        (fun ξ ↦ PointConfig.window S (PointConfig.ofMeasure ξ)) ⁻¹' {PointConfig.empty} := by
      intro ξ hξ; rw [mem_preimage, mem_singleton_iff]; ext x
      simp only [PointConfig.pts_window, PointConfig.pts_empty, mem_inter_iff, mem_empty_iff_false,
        iff_false, not_and]
      intro hxω hxS
      classical
      rw [PointConfig.ofMeasure_def] at hxω; split_ifs at hxω
      · have hxpos : 0 < ξ {x} :=
          pos_iff_ne_zero.mpr ((Measure.mem_positiveSingletons_iff ξ x).mp hxω)
        exact hxpos.ne' (le_antisymm
          ((measure_mono (singleton_subset_iff.mpr hxS)).trans hξ.le) bot_le)
      · simp at hxω
    have hvoid := (isPoissonRandomMeasure_poissonLaw
      (rate • (volume : Measure (EuclideanSpace ℝ (Fin 0))))).voidProb_eq hS
    rw [Measure.voidProb_def] at hvoid; dsimp only [id_eq] at hvoid
    conv_rhs at hvoid => rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
    rw [straussRefMeasure_def, windowPoissonConfigMeasure_of_measurableSet rate volume hS,
      poissonConfigMeasure_def, Measure.map_map (measurable_window_of_measurableSet hS)
        PointConfig.measurable_ofMeasure,
      Measure.map_apply ((measurable_window_of_measurableSet hS).comp
        PointConfig.measurable_ofMeasure) (measurableSet_singleton PointConfig.empty),
      expNegENNReal_def]
    exact hvoid.symm.trans_le (measure_mono hsub)
  · have := nontrivial_euclideanSpace_of_ne_zero hd
    rw [straussRefMeasure_def, windowPoissonConfigMeasure_singleton_empty rate volume hS,
      expNegENNReal_def]

/-- Under `straussRefMeasure d rate S` on a measurable finite-volume window `S ⊆ ℝ^d`, the
point set `ω.pts ∩ S` is almost surely finite. -/
theorem ae_finite_inter_straussRefMeasure {d : ℕ} (rate : ℝ≥0)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_top : volume S ≠ ⊤) :
    ∀ᵐ ω ∂straussRefMeasure d rate S, (ω.pts ∩ S).Finite := by
  by_cases hd : d = 0
  · subst hd; exact Filter.Eventually.of_forall fun ω ↦ Set.toFinite _
  · have := nontrivial_euclideanSpace_of_ne_zero hd
    have hprm := isPoissonRandomMeasure_toMeasure_windowPoissonConfigMeasure
      rate (volume : Measure (EuclideanSpace ℝ (Fin d))) hS
    have hfin : ((rate • (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict S) S < ∞ := by
      rw [Measure.restrict_apply hS, inter_self, smul_apply, ENNReal.smul_def, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hS_top.lt_top
    filter_upwards [hprm.ae_lt_top hS hfin] with ω hω
    rw [ω.toMeasure_apply hS] at hω
    exact Set.encard_lt_top_iff.mp (ENat.toENNReal_lt_top.mp hω)

end ReferenceProcess

/-! ### 2. Strauss pair potential, close-pair counts, and unnormalized density -/

section ClosePairsAndDensity

/-- Indicator pair potential `1_{dist x y ≤ r}` (`1` when `dist x y ≤ r`, else `0`). -/
def straussPairPotential {d : ℕ} (r : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (dist x y ≤ r) (Classical.propDecidable _) 1 0
theorem straussPairPotential_def {d : ℕ} (r : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    straussPairPotential r x y =
      @ite ℝ≥0∞ (dist x y ≤ r) (Classical.propDecidable _) 1 0 := (rfl)

@[simp, grind =] theorem straussPairPotential_of_dist_le {d : ℕ} {r : ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (h : dist x y ≤ r) : straussPairPotential r x y = 1 := by
  classical simp [straussPairPotential_def, h]

@[simp, grind =] theorem straussPairPotential_of_lt_dist {d : ℕ} {r : ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (h : r < dist x y) : straussPairPotential r x y = 0 := by
  classical simp [straussPairPotential_def, h.not_ge]

/-- `straussPairPotential r` is a symmetric pair potential. -/
theorem isSymmetricPairPotential_straussPairPotential {d : ℕ} (r : ℝ) :
    IsSymmetricPairPotential (straussPairPotential (d := d) r) :=
  isSymmetricPairPotential_iff.mpr fun x y ↦ by classical simp [straussPairPotential_def, dist_comm]

/-- `straussPairPotential r` has finite range `r`. -/
theorem isFiniteRangePotential_straussPairPotential {d : ℕ} (r : ℝ) :
    IsFiniteRangePotential (straussPairPotential (d := d) r) r :=
  isFiniteRangePotential_iff.mpr fun _ _ hxy ↦ straussPairPotential_of_lt_dist hxy

/-- Joint measurability of `straussPairPotential r` on `ℝ^d × ℝ^d`. -/
@[fun_prop] theorem measurable_straussPairPotential {d : ℕ} (r : ℝ) :
    Measurable (Function.uncurry (straussPairPotential (d := d) r)) := by
  have hset : MeasurableSet
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist p.1 p.2 ≤ r} :=
    measurableSet_le (continuous_fst.dist continuous_snd).measurable measurable_const
  change Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    straussPairPotential r p.1 p.2
  simp_rw [straussPairPotential_def]; exact measurable_const.ite hset measurable_const

/-- Extended-nonnegative close-pair count `c_r(ω ∩ S)` in `ℝ≥0∞`. -/
def straussClosePairCount {d : ℕ} (r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  internalPairEnergy (straussPairPotential r) S ω
theorem straussClosePairCount_def {d : ℕ} (r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    straussClosePairCount r S ω = internalPairEnergy (straussPairPotential r) S ω := (rfl)

@[simp, grind =] theorem straussClosePairCount_empty {d : ℕ} (r : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    straussClosePairCount r S PointConfig.empty = 0 := by simp [straussClosePairCount_def]

@[simp, grind =] theorem straussClosePairCount_singleton {d : ℕ} (r : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    straussClosePairCount r S (PointConfig.singleton x) = 0 := by simp [straussClosePairCount_def]

@[simp, grind =] theorem straussClosePairCount_window {d : ℕ} (r : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    straussClosePairCount r S (ω.window S) = straussClosePairCount r S ω := by
  simp [straussClosePairCount_def]

/-- Measurability of `straussClosePairCount r S` for measurable `S`. -/
@[fun_prop] theorem measurable_straussClosePairCount {d : ℕ} (r : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    Measurable (straussClosePairCount (d := d) r S) :=
  measurable_internalPairEnergy (measurable_straussPairPotential r) hS

/-- Inserting a point cannot decrease `straussClosePairCount`. -/
theorem straussClosePairCount_mono_insertPt {d : ℕ} (r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (a : EuclideanSpace ℝ (Fin d)) :
    straussClosePairCount r S ω ≤ straussClosePairCount r S (ω.insertPt a) := by
  rw [straussClosePairCount_def, straussClosePairCount_def, internalPairEnergy_def,
    internalPairEnergy_def]
  have hsub : distinctTuples 2 (ω.pts ∩ S) ⊆ distinctTuples 2 ((ω.insertPt a).pts ∩ S) :=
    distinctTuples_mono 2 (inter_subset_inter_left _ (by simp [Set.subset_insert]))
  let g : (Fin 2 → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun p ↦ straussPairPotential r (p 0) (p 1)
  have htsum : (∑' p : distinctTuples 2 (ω.pts ∩ S), g p.1) ≤
      ∑' p : distinctTuples 2 ((ω.insertPt a).pts ∩ S), g p.1 := by
    rw [tsum_subtype (distinctTuples 2 (ω.pts ∩ S)) g,
      tsum_subtype (distinctTuples 2 ((ω.insertPt a).pts ∩ S)) g]
    exact tsum_le_tsum (Set.indicator_le_indicator_of_subset hsub (fun _ ↦ bot_le))
  exact mul_le_mul_right htsum _

/-- Combinatorial close-pair count `c_r(s)` for a finite point set `s : Finset (ℝ^d)`. -/
def straussClosePairCountFin {d : ℕ} (r : ℝ) (s : Finset (EuclideanSpace ℝ (Fin d))) : ℕ := by
  classical exact ((s.powersetCard 2).filter (fun p ↦ ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ dist x y ≤ r)).card
theorem straussClosePairCountFin_def {d : ℕ} (r : ℝ) (s : Finset (EuclideanSpace ℝ (Fin d))) :
    straussClosePairCountFin r s = by
      classical
      exact ((s.powersetCard 2).filter
        (fun p ↦ ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ dist x y ≤ r)).card := (rfl)

@[simp, grind =]
theorem straussClosePairCountFin_empty {d : ℕ} (r : ℝ) :
    straussClosePairCountFin (d := d) r ∅ = 0 := by
  classical simp [straussClosePairCountFin_def]

@[simp, grind =]
theorem straussClosePairCountFin_singleton {d : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    straussClosePairCountFin r {x} = 0 := by
  classical simp [straussClosePairCountFin_def]

private lemma mem_pair_close_iff {d : ℕ} {r : ℝ} {a b : EuclideanSpace ℝ (Fin d)} (hab : a ≠ b) :
    (∃ x ∈ ({a, b} : Finset _), ∃ y ∈ ({a, b} : Finset _), x ≠ y ∧ dist x y ≤ r) ↔
      dist a b ≤ r := by
  refine ⟨?_, fun h ↦ ⟨a, by simp, b, by simp, hab, h⟩⟩
  rintro ⟨x, hx, y, hy, hxy, hdist⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact hdist
  · simpa only [dist_comm] using hdist
  · exact absurd rfl hxy

/-- When `ω.pts ∩ S` is finite, `straussClosePairCount r S ω` agrees with
`(straussClosePairCountFin r hfin.toFinset : ℝ≥0∞)`. -/
theorem straussClosePairCount_eq_natCast_of_finite {d : ℕ} (r : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {ω : PointConfig (EuclideanSpace ℝ (Fin d))}
    (hfin : (ω.pts ∩ S).Finite) :
    straussClosePairCount r S ω = (straussClosePairCountFin r hfin.toFinset : ℝ≥0∞) := by
  classical
  let E := EuclideanSpace ℝ (Fin d); let s : Finset E := hfin.toFinset
  let D_fin : Finset (E × E) := (s ×ˢ s).filter (fun xy ↦ xy.1 ≠ xy.2 ∧ dist xy.1 xy.2 ≤ r)
  let D_all : Finset (E × E) := (s ×ˢ s).filter (fun xy ↦ xy.1 ≠ xy.2)
  let e : distinctTuples 2 (ω.pts ∩ S) ≃ D_all :=
    { toFun := fun q ↦ let hq := mem_distinctTuples_iff.mp q.2
        ⟨(q.1 0, q.1 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hfin.mem_toFinset.mpr (hq.2 ⟨0, rfl⟩), hfin.mem_toFinset.mpr (hq.2 ⟨1, rfl⟩)⟩,
          fun h ↦ absurd (hq.1 h) (by decide)⟩⟩
      invFun := fun xy ↦ let hxy := Finset.mem_filter.mp xy.2; let hs := Finset.mem_product.mp hxy.1
        ⟨![xy.1.1, xy.1.2], mem_distinctTuples_iff.mpr
          ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
            first | rfl | exact False.elim (hxy.2 hij) | exact False.elim (hxy.2 hij.symm),
           fun z ⟨i, hi⟩ ↦ hi ▸ by fin_cases i <;> [exact hfin.mem_toFinset.mp hs.1;
             exact hfin.mem_toFinset.mp hs.2]⟩⟩
      left_inv := fun q ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
      right_inv := fun _ ↦ rfl }
  have htsum : (∑' q : distinctTuples 2 (ω.pts ∩ S), straussPairPotential r (q.1 0) (q.1 1)) =
      (D_fin.card : ℝ≥0∞) := by
    rw [← e.symm.tsum_eq, tsum_fintype]
    change (∑ xy : D_all, straussPairPotential r xy.1.1 xy.1.2) = _
    rw [Finset.univ_eq_attach, Finset.sum_attach D_all fun xy ↦ straussPairPotential r xy.1 xy.2]
    have hite : ∀ xy ∈ D_all, straussPairPotential r xy.1 xy.2 =
        @ite ℝ≥0∞ (dist xy.1 xy.2 ≤ r) (Classical.propDecidable _) 1 0 := fun xy _ ↦ by
      by_cases h : dist xy.1 xy.2 ≤ r <;> simp [h, lt_of_not_ge]
    rw [Finset.sum_congr rfl hite, Finset.sum_boole, Finset.filter_filter]
  let P := (s.powersetCard 2).filter (fun p ↦ ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ dist x y ≤ r)
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun xy : E × E ↦ ({xy.1, xy.2} : Finset E))
    (s := D_fin) (t := P) fun xy hxy ↦ by
      have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hxy).1
      have h2 := (Finset.mem_filter.mp hxy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨h1.1, Finset.singleton_subset_iff.mpr h1.2⟩,
          Finset.card_pair h2.1⟩, ⟨xy.1, by simp, xy.2, by simp, h2⟩⟩
  have htwo : ∀ p ∈ P, (D_fin.filter fun xy : E × E ↦ {xy.1, xy.2} = p).card = 2 := by
    intro p hp; have hps := Finset.mem_filter.mp hp
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hps.1).2
    have ha := (Finset.mem_powersetCard.mp hps.1).1 (by simp : a ∈ _)
    have hb := (Finset.mem_powersetCard.mp hps.1).1 (by simp : b ∈ _)
    have hdist : dist a b ≤ r := (mem_pair_close_iff hab).mp hps.2
    have heq_set : D_fin.filter (fun xy : E × E ↦ ({xy.1, xy.2} : Finset E) = {a, b}) =
        {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [D_fin, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨⟨_, hxy_ne, _⟩, hpair⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hx : x ∈ ({a, b} : Finset E) := hpair ▸ (by simp : x ∈ ({x, y} : Finset E))
        have hy : y ∈ ({a, b} : Finset E) := hpair ▸ (by simp : y ∈ ({x, y} : Finset E))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl hxy_ne | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      · rcases h with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
        · rw [hxa, hyb]; exact ⟨⟨⟨ha, hb⟩, hab, hdist⟩, rfl⟩
        · rw [hxb, hya]; exact ⟨⟨⟨hb, ha⟩, hab.symm, by simpa only [dist_comm] using hdist⟩,
            Finset.pair_comm b a⟩
    rw [heq_set, Finset.card_pair (fun h ↦ hab (congrArg Prod.fst h))]
  have hcard : D_fin.card = 2 * straussClosePairCountFin r hfin.toFinset := by
    rw [hfib, Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]; rfl
  rw [straussClosePairCount_def, internalPairEnergy_def, htsum, hcard, Nat.cast_mul, Nat.cast_two,
    ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- Pairwise Strauss interaction factor `γ` if `dist x y ≤ r` and `1` otherwise. -/
def straussFactor {d : ℕ} (γ r : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  @ite ℝ (dist x y ≤ r) (Classical.propDecidable _) γ 1
theorem straussFactor_def {d : ℕ} (γ r : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    straussFactor γ r x y = @ite ℝ (dist x y ≤ r) (Classical.propDecidable _) γ 1 := (rfl)

@[simp, grind =] theorem straussFactor_of_dist_le {d : ℕ} {γ r : ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (h : dist x y ≤ r) : straussFactor γ r x y = γ := by
  classical simp [straussFactor_def, h]

@[simp, grind =] theorem straussFactor_of_lt_dist {d : ℕ} {γ r : ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (h : r < dist x y) : straussFactor γ r x y = 1 := by
  classical simp [straussFactor_def, h.not_ge]

/-- Symmetry of `straussFactor γ r` in its two point arguments. -/
theorem straussFactor_comm {d : ℕ} (γ r : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    straussFactor γ r x y = straussFactor γ r y x := by
  classical simp [straussFactor_def, dist_comm]

/-- Penalty factor property: for `0 ≤ γ ≤ 1`, `straussFactor γ r x y ∈ [0, 1]`. -/
theorem straussFactor_nonneg_and_le_one {d : ℕ} {γ r : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ straussFactor γ r x y ∧ straussFactor γ r x y ≤ 1 := by
  by_cases h : dist x y ≤ r
  · rw [straussFactor_of_dist_le h]; exact ⟨hγ0, hγ1⟩
  · rw [straussFactor_of_lt_dist (lt_of_not_ge h)]; exact ⟨zero_le_one, le_rfl⟩

/-- Extended-nonnegative unnormalized Strauss weight in `ℝ≥0∞`. -/
def straussWeightENN {d : ℕ} (γ r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (0 < γ) (Classical.propDecidable _)
    (expNegENNReal (ENNReal.ofReal (-Real.log γ) * straussClosePairCount r S ω))
    (@ite ℝ≥0∞ (straussClosePairCount r S ω = 0) (Classical.propDecidable _) 1 0)
theorem straussWeightENN_def {d : ℕ} (γ r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    straussWeightENN γ r S ω = @ite ℝ≥0∞ (0 < γ) (Classical.propDecidable _)
      (expNegENNReal (ENNReal.ofReal (-Real.log γ) * straussClosePairCount r S ω))
      (@ite ℝ≥0∞ (straussClosePairCount r S ω = 0) (Classical.propDecidable _) 1 0) := (rfl)

@[simp, grind =] theorem straussWeightENN_empty {d : ℕ} (γ r : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : straussWeightENN γ r S PointConfig.empty = 1 := by
  classical rw [straussWeightENN_def, straussClosePairCount_empty, mul_zero, expNegENNReal_zero]
  simp

/-- Every value of `straussWeightENN` is at most `1`. -/
theorem straussWeightENN_le_one {d : ℕ} (γ r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : straussWeightENN γ r S ω ≤ 1 := by
  classical rw [straussWeightENN_def]; split_ifs
  · exact expNegENNReal_le_one _
  · exact le_rfl
  · exact zero_le_one

/-- Every value of `straussWeightENN` is finite. -/
theorem straussWeightENN_ne_top {d : ℕ} (γ r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : straussWeightENN γ r S ω ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (straussWeightENN_le_one γ r S ω)

/-- Measurability of `straussWeightENN γ r S` on `PointConfig (ℝ^d)` for measurable `S`. -/
@[fun_prop] theorem measurable_straussWeightENN {d : ℕ} (γ r : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    Measurable (straussWeightENN (d := d) γ r S) := by
  classical change Measurable fun ω ↦ straussWeightENN γ r S ω; simp_rw [straussWeightENN_def]
  by_cases hγ : 0 < γ
  · simp only [hγ, ↓reduceIte]
    exact measurable_expNegENNReal.comp
      (measurable_const.mul (measurable_straussClosePairCount r hS))
  · simp only [hγ, ↓reduceIte]; exact measurable_const.ite
      ((measurable_straussClosePairCount r hS) (measurableSet_singleton 0)) measurable_const

/-- Real-valued unnormalized Strauss density `(straussWeightENN γ r S ω).toReal`. -/
def straussDensity {d : ℕ} (γ r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : ℝ := (straussWeightENN γ r S ω).toReal
theorem straussDensity_def {d : ℕ} (γ r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    straussDensity γ r S ω = (straussWeightENN γ r S ω).toReal := (rfl)

/-- Nonnegativity of `straussDensity`. -/
theorem straussDensity_nonneg {d : ℕ} (γ r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : 0 ≤ straussDensity γ r S ω :=
  ENNReal.toReal_nonneg

/-- Upper bound `straussDensity γ r S ω ≤ 1`. -/
theorem straussDensity_le_one {d : ℕ} (γ r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : straussDensity γ r S ω ≤ 1 := by
  rw [straussDensity_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (straussWeightENN_le_one γ r S ω)

@[simp, grind =] theorem straussDensity_empty {d : ℕ} (γ r : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    straussDensity γ r S PointConfig.empty = 1 := by simp [straussDensity_def]

/-- Measurability of `straussDensity γ r S` on `PointConfig (ℝ^d)` for measurable `S`. -/
@[fun_prop] theorem measurable_straussDensity {d : ℕ} (γ r : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    Measurable (straussDensity (d := d) γ r S) :=
  (measurable_straussWeightENN γ r hS).ennreal_toReal

@[simp, grind =] theorem ofReal_straussDensity {d : ℕ} (γ r : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    ENNReal.ofReal (straussDensity γ r S ω) = straussWeightENN γ r S ω :=
  ENNReal.ofReal_toReal (straussWeightENN_ne_top γ r S ω)

/-- Explicit formula for `straussDensity` on finite window configurations with `γ ∈ [0, 1]`. -/
theorem straussDensity_eq_pow_of_finite {d : ℕ} {γ r : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {ω : PointConfig (EuclideanSpace ℝ (Fin d))}
    (hfin : (ω.pts ∩ S).Finite) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    straussDensity γ r S ω = γ ^ straussClosePairCountFin r hfin.toFinset := by
  classical
  rw [straussDensity_def, straussWeightENN_def, straussClosePairCount_eq_natCast_of_finite r hfin]
  rcases hγ0.eq_or_lt with rfl | hγpos
  · simp only [lt_self_iff_false, ↓reduceIte, Nat.cast_eq_zero]
    by_cases hc : straussClosePairCountFin r hfin.toFinset = 0 <;> simp [hc, zero_pow]
  · simp only [hγpos, ↓reduceIte]
    have hlog : 0 ≤ -Real.log γ := neg_nonneg.mpr (Real.log_nonpos hγ0 hγ1)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hlog,
      expNegENNReal_ofReal (mul_nonneg hlog (Nat.cast_nonneg _)),
      ENNReal.toReal_ofReal (Real.exp_nonneg _),
      show -(-Real.log γ * (straussClosePairCountFin r hfin.toFinset : ℝ)) =
        (straussClosePairCountFin r hfin.toFinset : ℝ) * Real.log γ by ring,
      Real.exp_nat_mul, Real.exp_log hγpos]

/-- Product-over-unordered-pairs representation of `γ ^ straussClosePairCountFin r s`. -/
theorem straussClosePairCountFin_pow_eq_prod_powersetCard {d : ℕ} (γ r : ℝ)
    (s : Finset (EuclideanSpace ℝ (Fin d))) :
    γ ^ straussClosePairCountFin r s = ∏ p ∈ s.powersetCard 2, by
      classical exact if ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ dist x y ≤ r then γ else 1 := by
  classical
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    straussClosePairCountFin_def]

/-- Product-over-ordered-pairs representation of `γ ^ straussClosePairCountFin r s`. -/
theorem straussClosePairCountFin_pow_eq_prod_fin {d n : ℕ} (γ r : ℝ)
    {s : Finset (EuclideanSpace ℝ (Fin d))} (e : Fin n ≃ s) :
    γ ^ straussClosePairCountFin r s = ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
      straussFactor γ r (e i).1 (e j).1 := by
  classical
  rw [straussClosePairCountFin_pow_eq_prod_powersetCard]
  let I : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  have hprod_bij : (∏ ij ∈ I, straussFactor γ r (e ij.1).1 (e ij.2).1) =
      ∏ p ∈ s.powersetCard 2,
        if ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ dist x y ≤ r then γ else 1 := by
    refine Finset.prod_bij (fun ij _ ↦ ({(e ij.1).1, (e ij.2).1} : Finset _))
      (fun ij hij ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨(e ij.1).2, Finset.singleton_subset_iff.mpr (e ij.2).2⟩,
          Finset.card_pair fun h ↦
            (Finset.mem_filter.mp hij).2.ne (e.injective (Subtype.ext h))⟩)
      (fun ij₁ hij₁ ij₂ hij₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp hij₁).2; have h2 := (Finset.mem_filter.mp hij₂).2
        have hm1 : (e ij₁.1).1 ∈ ({(e ij₂.1).1, (e ij₂.2).1} : Finset _) := heq ▸ by simp
        have hm2 : (e ij₁.2).1 ∈ ({(e ij₂.1).1, (e ij₂.2).1} : Finset _) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
        · exact False.elim (lt_irrefl _
            (e.injective (Subtype.ext h11) ▸ e.injective (Subtype.ext h21) ▸ h1))
        · exact Prod.ext (e.injective (Subtype.ext h11)) (e.injective (Subtype.ext h22))
        · exact False.elim (lt_irrefl ij₁.1 (calc ij₁.1 < ij₁.2 := h1
            _ = ij₂.1 := e.injective (Subtype.ext h21)
            _ < ij₂.2 := h2
            _ = ij₁.1 := (e.injective (Subtype.ext h12)).symm))
        · exact False.elim (lt_irrefl _
            (e.injective (Subtype.ext h12) ▸ e.injective (Subtype.ext h22) ▸ h1)))
      (fun p hp ↦ by
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
        let i := e.symm ⟨x, (Finset.mem_powersetCard.mp hp).1 (by simp)⟩
        let j := e.symm ⟨y, (Finset.mem_powersetCard.mp hp).1 (by simp)⟩
        have hij_ne : i ≠ j := fun h ↦ hxy (by simpa [i, j] using congrArg (fun k ↦ (e k).1) h)
        rcases lt_or_gt_of_ne hij_ne with hlt | hgt
        · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, by simp [i, j]⟩
        · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
            by simp [i, j, Finset.pair_comm]⟩)
      (fun ij hij ↦ by
        have hne : (e ij.1).1 ≠ (e ij.2).1 :=
          fun h ↦ (Finset.mem_filter.mp hij).2.ne (e.injective (Subtype.ext h))
        by_cases hdist : dist (e ij.1).1 (e ij.2).1 ≤ r
        · rw [straussFactor_of_dist_le hdist]; simp only [mem_pair_close_iff hne, hdist, ↓reduceIte]
        · rw [straussFactor_of_lt_dist (lt_of_not_ge hdist)]
          simp only [mem_pair_close_iff hne, hdist, ↓reduceIte])
  rw [← hprod_bij, Finset.prod_filter, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_filter _ _).symm

/-- Local stability with constant `K = 1`: inserting a point `a` does not increase
`straussDensity`. -/
theorem straussDensity_insertPt_le {d : ℕ} (γ r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (a : EuclideanSpace ℝ (Fin d)) :
    straussDensity γ r S (ω.insertPt a) ≤ 1 * straussDensity γ r S ω := by
  rw [one_mul, straussDensity_def, straussDensity_def]
  refine ENNReal.toReal_mono (straussWeightENN_ne_top γ r S ω) ?_
  have hmono := straussClosePairCount_mono_insertPt r S ω a
  classical
  rw [straussWeightENN_def, straussWeightENN_def]
  by_cases hγ : 0 < γ
  · simp only [hγ, ↓reduceIte]; exact expNegENNReal_antitone (mul_le_mul_right hmono _)
  · simp only [hγ, ↓reduceIte]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (le_antisymm (hmono.trans h1.le) bot_le) h2
    · exact bot_le
    · exact le_rfl

end ClosePairsAndDensity

/-! ### 3. Continuum Gibbs bridge and strict positivity of the partition function -/

section GibbsBridge

/-- Pair potential on `ℝ^d` corresponding to the Strauss process: `straussPairPotential r` when
`0 < γ`, and the hard-core potential `⊤ * 1_{dist x y ≤ r}` when `γ ≤ 0`. -/
def straussGibbsPotential {d : ℕ} (γ r : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (0 < γ) (Classical.propDecidable _) (straussPairPotential r x y)
    (@ite ℝ≥0∞ (dist x y ≤ r) (Classical.propDecidable _) ⊤ 0)
theorem straussGibbsPotential_def {d : ℕ} (γ r : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    straussGibbsPotential γ r x y =
      @ite ℝ≥0∞ (0 < γ) (Classical.propDecidable _) (straussPairPotential r x y)
        (@ite ℝ≥0∞ (dist x y ≤ r) (Classical.propDecidable _) ⊤ 0) := (rfl)

/-- `straussGibbsPotential γ r` is symmetric. -/
theorem isSymmetricPairPotential_straussGibbsPotential {d : ℕ} (γ r : ℝ) :
    IsSymmetricPairPotential (straussGibbsPotential (d := d) γ r) :=
  isSymmetricPairPotential_iff.mpr fun x y ↦ by
    classical simp only [straussGibbsPotential_def, dist_comm,
      (isSymmetricPairPotential_straussPairPotential r).symm x y]

/-- `straussGibbsPotential γ r` has finite range `r`. -/
theorem isFiniteRangePotential_straussGibbsPotential {d : ℕ} (γ r : ℝ) :
    IsFiniteRangePotential (straussGibbsPotential (d := d) γ r) r :=
  isFiniteRangePotential_iff.mpr fun _ _ hxy ↦ by
    classical simp [straussGibbsPotential_def, hxy.not_ge, straussPairPotential_of_lt_dist hxy]

/-- Joint measurability of `straussGibbsPotential γ r` on `ℝ^d × ℝ^d`. -/
@[fun_prop] theorem measurable_straussGibbsPotential {d : ℕ} (γ r : ℝ) :
    Measurable (Function.uncurry (straussGibbsPotential (d := d) γ r)) := by
  classical change Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    straussGibbsPotential γ r p.1 p.2
  simp_rw [straussGibbsPotential_def]; by_cases hγ : 0 < γ
  · simp only [hγ, ↓reduceIte]; exact measurable_straussPairPotential r
  · simp only [hγ, ↓reduceIte]; exact measurable_const.ite
      (measurableSet_le (continuous_fst.dist continuous_snd).measurable measurable_const)
      measurable_const

/-- Inverse temperature `β` (`(-log γ)_+` when `0 < γ`, and `1` when `γ ≤ 0`). -/
def straussGibbsBeta (γ : ℝ) : ℝ≥0 :=
  @ite ℝ≥0 (0 < γ) (Classical.propDecidable _) (-Real.log γ).toNNReal 1
theorem straussGibbsBeta_def (γ : ℝ) : straussGibbsBeta γ =
    @ite ℝ≥0 (0 < γ) (Classical.propDecidable _) (-Real.log γ).toNNReal 1 := (rfl)

/-- Identification of `straussWeightENN` with `windowBoltzmannWeight` (`PointConfig.empty`). -/
theorem straussWeightENN_eq_windowBoltzmannWeight {d : ℕ} (γ r : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    straussWeightENN γ r S ω =
      windowBoltzmannWeight (straussGibbsPotential γ r) (straussGibbsBeta γ) S ω
        PointConfig.empty := by
  classical rw [straussWeightENN_def, windowBoltzmannWeight_def, windowPairHamiltonian_def,
    boundaryPairEnergy_empty_right, add_zero]
  by_cases hγ : 0 < γ
  · simp only [hγ, ↓reduceIte, straussGibbsBeta_def, straussClosePairCount_def, ENNReal.ofReal]
    rw [show straussGibbsPotential (d := d) γ r = straussPairPotential r by
      ext x y; simp [straussGibbsPotential_def, hγ]]
  · simp only [hγ, ↓reduceIte, straussGibbsBeta_def, ENNReal.coe_one, one_mul,
      straussClosePairCount_def]
    rw [show straussGibbsPotential (d := d) γ r = fun x y ↦
      @ite ℝ≥0∞ (dist x y ≤ r) (Classical.propDecidable _) ⊤ 0 by
      ext x y; simp [straussGibbsPotential_def, hγ]]
    have h2 : (2 : ℝ≥0∞)⁻¹ ≠ 0 := by norm_num
    by_cases hc : internalPairEnergy (straussPairPotential r) S ω = 0
    · simp only [hc, ↓reduceIte]; rw [internalPairEnergy_def, mul_eq_zero] at hc
      have hsum0 := tsum_eq_zero_iff.mp (hc.resolve_left h2)
      rw [show internalPairEnergy (fun x y ↦
        @ite ℝ≥0∞ (dist x y ≤ r) (Classical.propDecidable _) ⊤ 0) S ω = 0 by
        rw [internalPairEnergy_def, mul_eq_zero]; right; rw [tsum_eq_zero_iff]; intro p
        by_cases hdist : dist (p.1 0) (p.1 1) ≤ r
        · have hp := hsum0 p; simp [hdist] at hp
        · simp [hdist], expNegENNReal_zero]
    · simp only [hc, ↓reduceIte]; rw [internalPairEnergy_def, mul_eq_zero, not_or] at hc
      have hne0 := hc.2; rw [tsum_eq_zero_iff, not_forall] at hne0; obtain ⟨p₀, hp₀⟩ := hne0
      have hdist : dist (p₀.1 0) (p₀.1 1) ≤ r := by
        by_contra hnot; exact hp₀ (straussPairPotential_of_lt_dist (lt_of_not_ge hnot))
      rw [show internalPairEnergy (fun x y ↦
        @ite ℝ≥0∞ (dist x y ≤ r) (Classical.propDecidable _) ⊤ 0) S ω = ⊤ by
        rw [internalPairEnergy_def, ENNReal.mul_eq_top]; refine Or.inl ⟨h2, top_le_iff.mp ?_⟩
        calc (⊤ : ℝ≥0∞) = @ite ℝ≥0∞ (dist (p₀.1 0) (p₀.1 1) ≤ r)
              (Classical.propDecidable _) ⊤ 0 := by simp [hdist]
          _ ≤ ∑' p : distinctTuples 2 (ω.pts ∩ S),
              @ite ℝ≥0∞ (dist (p.1 0) (p.1 1) ≤ r) (Classical.propDecidable _) ⊤ 0 :=
            le_tsum (fun p ↦ @ite ℝ≥0∞ (dist (p.1 0) (p.1 1) ≤ r)
              (Classical.propDecidable _) ⊤ 0) p₀, expNegENNReal_top]

/-- Rejection-sampling target measure for `straussDensity` equals `gibbsSpecMeasure`. -/
theorem rejectionTargetMeasure_straussRefMeasure_eq_gibbsSpecMeasure {d : ℕ} (rate : ℝ≥0)
    (γ r : ℝ) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    rejectionTargetMeasure (straussRefMeasure d rate S) (straussDensity γ r S) =
      gibbsSpecMeasure volume (straussGibbsPotential γ r) rate (straussGibbsBeta γ) S
        PointConfig.empty := by
  have heq_w : (fun ω ↦ ENNReal.ofReal |straussDensity γ r S ω|) =
      fun ω ↦ windowBoltzmannWeight (straussGibbsPotential γ r) (straussGibbsBeta γ) S ω
        PointConfig.empty := funext fun ω ↦ by
    rw [abs_of_nonneg (straussDensity_nonneg γ r S ω), ofReal_straussDensity,
      straussWeightENN_eq_windowBoltzmannWeight]
  have hw_meas : Measurable fun ω ↦ windowBoltzmannWeight (straussGibbsPotential γ r)
      (straussGibbsBeta γ) S ω PointConfig.empty :=
    (measurable_windowBoltzmannWeight (measurable_straussGibbsPotential γ r)
      (straussGibbsBeta γ) hS).of_uncurry_right
  rw [rejectionTargetMeasure_def, normalizedDensityMeasure_def, gibbsSpecMeasure_def,
    straussRefMeasure_def, windowPartitionFun_def, heq_w, ← withDensity_smul _ hw_meas]; rfl

/-- Lower bound `exp (-rate * volume.real S) ≤ ∫ ω, straussDensity γ r S ω ∂(straussRefMeasure)`. -/
theorem exp_neg_mul_volume_le_integral_straussDensity {d : ℕ} (rate : ℝ≥0) (γ r : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_top : volume S ≠ ⊤) :
    Real.exp (-(rate : ℝ) * volume.real S) ≤
      ∫ ω, straussDensity γ r S ω ∂straussRefMeasure d rate S := by
  have hm := measurable_straussDensity (d := d) γ r hS
  have hlin_top : ∫⁻ ω, straussWeightENN γ r S ω ∂straussRefMeasure d rate S ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono fun ω ↦ straussWeightENN_le_one γ r S ω).trans_eq (by simp))
  have hint_eq : ∫ ω, straussDensity γ r S ω ∂straussRefMeasure d rate S =
      (∫⁻ ω, straussWeightENN γ r S ω ∂straussRefMeasure d rate S).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (straussDensity_nonneg γ r S)) hm.aestronglyMeasurable]
    simp_rw [ofReal_straussDensity]
  have hlower : expNegENNReal ((rate : ℝ≥0∞) * volume S) ≤
      ∫⁻ ω, straussWeightENN γ r S ω ∂straussRefMeasure d rate S := by
    calc expNegENNReal ((rate : ℝ≥0∞) * volume S)
        ≤ straussRefMeasure d rate S {PointConfig.empty} :=
          straussRefMeasure_singleton_empty_ge rate hS
      _ = ∫⁻ _ in {PointConfig.empty}, (1 : ℝ≥0∞) ∂straussRefMeasure d rate S := by simp
      _ = ∫⁻ ω in {PointConfig.empty}, straussWeightENN γ r S ω ∂straussRefMeasure d rate S :=
          setLIntegral_congr_fun (measurableSet_singleton PointConfig.empty) fun ω hω ↦ by
            rw [mem_singleton_iff.mp hω, straussWeightENN_empty]
      _ ≤ ∫⁻ ω, straussWeightENN γ r S ω ∂straussRefMeasure d rate S :=
          setLIntegral_le_lintegral _ _
  have hreal := ENNReal.toReal_mono hlin_top hlower
  rwa [toReal_expNegENNReal (ENNReal.mul_ne_top ENNReal.coe_ne_top hS_top), ENNReal.toReal_mul,
    ENNReal.coe_toReal, ← measureReal_def, ← neg_mul, ← hint_eq] at hreal

/-- Strict positivity of `∫ ω, straussDensity γ r S ω ∂(straussRefMeasure)` on finite-volume `S`. -/
theorem integral_straussDensity_pos {d : ℕ} (rate : ℝ≥0) (γ r : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_top : volume S ≠ ⊤) :
    0 < ∫ ω, straussDensity γ r S ω ∂straussRefMeasure d rate S :=
  (Real.exp_pos _).trans_le (exp_neg_mul_volume_le_integral_straussDensity rate γ r hS hS_top)

end GibbsBridge

/-! ### 4. Canonical measurable enumeration and `AR-Strauss(S, γ, r, λ)` -/

section ARStrauss

/-- Finite count `(ω.pts ∩ S).ncard` of points of `ω` inside `S`. -/
def straussPointCount {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : ℕ := windowCount S ω
theorem straussPointCount_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    straussPointCount S ω = (ω.pts ∩ S).ncard := windowCount_apply S ω

/-- When `ω.pts ∩ S` is finite, `straussPointCount S ω` equals `hfin.toFinset.card`. -/
theorem straussPointCount_eq_card_of_finite {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {ω : PointConfig (EuclideanSpace ℝ (Fin d))} (hfin : (ω.pts ∩ S).Finite) :
    straussPointCount S ω = hfin.toFinset.card := by
  conv_lhs => rw [straussPointCount_def, ← hfin.coe_toFinset, Set.ncard_coe_finset]

/-- Measurability of `straussPointCount S` on `PointConfig (ℝ^d)` for measurable `S`. -/
@[fun_prop]
theorem measurable_straussPointCount {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) : Measurable (straussPointCount (d := d) S) :=
  measurable_windowCount hS

private def realDecode {d : ℕ} (t : ℝ) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ x : EuclideanSpace ℝ (Fin d), embeddingReal _ x = t then h.choose else 0

private lemma realDecode_embeddingReal {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    realDecode (embeddingReal (EuclideanSpace ℝ (Fin d)) x) = x := by
  classical
  have h : ∃ y : EuclideanSpace ℝ (Fin d), embeddingReal _ y = embeddingReal _ x := ⟨x, rfl⟩
  rw [realDecode, dite_eq_left_of_eq_true (eq_true h)]
  exact (measurableEmbedding_embeddingReal _).injective h.choose_spec

private lemma measurable_realDecode {d : ℕ} : Measurable (realDecode (d := d)) := by
  classical
  let E := EuclideanSpace ℝ (Fin d); let f : E → ℝ := embeddingReal E
  have hf := measurableEmbedding_embeddingReal E
  intro B hB
  have hpre : realDecode ⁻¹' B = (if (0 : E) ∈ B then (range f)ᶜ else ∅) ∪ (f '' B) := by
    ext t; simp only [mem_preimage, mem_union, mem_image]
    by_cases hex : ∃ x : E, f x = t
    · rw [realDecode, dite_eq_left_of_eq_true (eq_true hex)]
      have hnot : t ∉ (if (0 : E) ∈ B then (range f)ᶜ else ∅) := by split_ifs <;> simp [hex]
      refine ⟨fun hm ↦ Or.inr ⟨hex.choose, hm, hex.choose_spec⟩, fun h ↦ h.elim
        (fun h0 ↦ False.elim (hnot h0)) fun ⟨_, hyB, hy⟩ ↦
          (hf.injective (hex.choose_spec.trans hy.symm)) ▸ hyB⟩
    · rw [realDecode, dite_eq_right_of_eq_false (eq_false hex)]; split_ifs with h0
      · exact ⟨fun _ ↦ Or.inl (by simp [hex]), fun _ ↦ h0⟩
      · exact ⟨fun h ↦ absurd h h0, fun h ↦
          h.elim False.elim fun ⟨x, _, hfx⟩ ↦ False.elim (hex ⟨x, hfx⟩)⟩
  rw [hpre]
  have hcompl : MeasurableSet (if (0 : E) ∈ B then (range f)ᶜ else ∅) := by
    split_ifs
    · exact image_univ (f := f) ▸ (hf.measurableSet_image.mpr MeasurableSet.univ).compl
    · exact MeasurableSet.empty
  exact hcompl.union (hf.measurableSet_image.mpr hB)

private def straussOrderedReal {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (i : ℕ) : ℝ := by
  classical
  exact if h : (ω.pts ∩ S).Finite then
    let R : Finset ℝ := h.toFinset.image (embeddingReal _)
    if hi : i < R.card then ((R.orderIsoOfFin rfl) ⟨i, hi⟩).1 else 0 else 0

private lemma measurableSet_finite_inter {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) :
    MeasurableSet {ω : PointConfig (EuclideanSpace ℝ (Fin d)) | (ω.pts ∩ S).Finite} := by
  have heq : {ω : PointConfig (EuclideanSpace ℝ (Fin d)) | (ω.pts ∩ S).Finite} =
      (fun ω ↦ (ω.pts ∩ S).encard) ⁻¹' {e : ℕ∞ | e < ⊤} := by ext ω; simp [Set.encard_lt_top_iff]
  rw [heq]; exact (measurable_encard_inter_pointConfig hS) MeasurableSet.of_discrete

private lemma orderIsoOfFin_le_iff_card_filter {R : Finset ℝ} {i : ℕ} (hi : i < R.card)
    (c : ℝ) : ((R.orderIsoOfFin rfl) ⟨i, hi⟩).1 ≤ c ↔ i + 1 ≤ (R.filter (· ≤ c)).card := by
  let e : Fin R.card ≃o R := R.orderIsoOfFin rfl
  have hfilt : (R.filter (· ≤ c)).card =
      (Finset.univ.filter (fun j : Fin R.card ↦ (e j).1 ≤ c)).card := by
    symm; refine Finset.card_bij (fun j _ ↦ (e j).1)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨(e j).2, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) (fun r hr ↦ ?_)
    have hr' := Finset.mem_filter.mp hr
    exact ⟨e.symm ⟨r, hr'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hr'.2⟩,
      by simp⟩
  rw [hfilt]; constructor
  · intro hle; let g : Fin (i + 1) → Fin R.card := fun k ↦ ⟨k.1, k.2.trans_le hi⟩
    have hsub : Finset.univ.image g ⊆ Finset.univ.filter (fun j : Fin R.card ↦ (e j).1 ≤ c) :=
      Finset.image_subset_iff.mpr fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (show (e (g k)).1 ≤ (e ⟨i, hi⟩).1 from
          e.monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp k.2))).trans hle⟩
    calc i + 1 = (Finset.univ : Finset (Fin (i + 1))).card := (Finset.card_fin _).symm
      _ = (Finset.univ.image g).card := (Finset.card_image_of_injective (f := g) Finset.univ
          fun a b hab ↦ Fin.ext (congrArg (Fin.val : Fin R.card → ℕ) hab)).symm
      _ ≤ _ := Finset.card_le_card hsub
  · intro hge; by_contra hnot; have hlt : c < (e ⟨i, hi⟩).1 := lt_of_not_ge hnot
    let g : Fin i → Fin R.card := fun k ↦ ⟨k.1, k.2.trans hi⟩
    have hsub : Finset.univ.filter (fun j : Fin R.card ↦ (e j).1 ≤ c) ⊆ Finset.univ.image g :=
      fun j hj ↦ Finset.mem_image.mpr
        ⟨⟨j.1, (e.strictMono.lt_iff_lt).mp ((Finset.mem_filter.mp hj).2.trans_lt hlt)⟩,
          Finset.mem_univ _, rfl⟩
    have hle_i :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_fin i))
    omega

private lemma measurable_straussOrderedReal {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (i : ℕ) :
    Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦ straussOrderedReal S ω i := by
  classical
  let E := EuclideanSpace ℝ (Fin d); let f : E → ℝ := embeddingReal E
  have hf := measurableEmbedding_embeddingReal E
  let F : Set (PointConfig E) := {ω | (ω.pts ∩ S).Finite ∧ i < straussPointCount S ω}
  have hF : MeasurableSet F :=
    (measurableSet_finite_inter hS).inter ((measurable_straussPointCount hS) measurableSet_Ioi)
  refine measurable_of_Iic fun c ↦ ?_
  let S_c : Set E := S ∩ f ⁻¹' Set.Iic c
  let G_c : Set (PointConfig E) := {ω | i + 1 ≤ (ω.pts ∩ S_c).ncard}
  have hG_c : MeasurableSet G_c :=
    (measurable_ncard_inter_pointConfig (hS.inter (hf.measurable measurableSet_Iic)))
      measurableSet_Ici
  have heq : {ω : PointConfig E | straussOrderedReal S ω i ≤ c} =
      (F ∩ G_c) ∪ (Fᶜ ∩ {ω : PointConfig E | (0 : ℝ) ≤ c}) := by
    ext ω; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
    by_cases hωF : ω ∈ F
    · rcases hωF with ⟨hfin, hi_cnt⟩
      have hiR : i < (hfin.toFinset.image f).card := by
        rw [Finset.card_image_of_injective _ hf.injective,
          ← straussPointCount_eq_card_of_finite hfin]; exact hi_cnt
      have hval : straussOrderedReal S ω i =
          (((hfin.toFinset.image f).orderIsoOfFin rfl) ⟨i, hiR⟩).1 := by
        rw [straussOrderedReal, dite_eq_left_of_eq_true (eq_true hfin),
          dite_eq_left_of_eq_true (eq_true hiR)]
      have hncard : (ω.pts ∩ S_c).ncard = ((hfin.toFinset.image f).filter (· ≤ c)).card := by
        have hset : ω.pts ∩ S_c = ↑(hfin.toFinset.filter (fun x ↦ f x ≤ c)) := by
          ext x; simp only [S_c, mem_inter_iff, mem_preimage, mem_Iic, Finset.mem_coe,
            Finset.mem_filter, hfin.mem_toFinset]; tauto
        rw [hset, Set.ncard_coe_finset, ← Finset.card_image_of_injective _ hf.injective,
          Finset.filter_image]
      have hiff := hval ▸ hncard ▸ orderIsoOfFin_le_iff_card_filter hiR c
      exact ⟨fun hle ↦ Or.inl ⟨⟨hfin, hi_cnt⟩, hiff.mp hle⟩,
        fun h ↦ h.elim (fun ⟨_, hG⟩ ↦ hiff.mpr hG) (fun ⟨hnot, _⟩ ↦ absurd ⟨hfin, hi_cnt⟩ hnot)⟩
    · have hzero : straussOrderedReal S ω i = 0 := by
        rw [straussOrderedReal]; by_cases hfin : (ω.pts ∩ S).Finite
        · have hnot_lt : ¬ i < (hfin.toFinset.image f).card := by
            rw [Finset.card_image_of_injective _ hf.injective,
              ← straussPointCount_eq_card_of_finite hfin]; exact fun h ↦ hωF ⟨hfin, h⟩
          rw [dite_eq_left_of_eq_true (eq_true hfin), dite_eq_right_of_eq_false (eq_false hnot_lt)]
        · rw [dite_eq_right_of_eq_false (eq_false hfin)]
      rw [hzero]
      exact ⟨fun h ↦ Or.inr ⟨hωF, h⟩, fun h ↦ h.elim (fun h1 ↦ absurd h1.1 hωF) And.right⟩
  change MeasurableSet {ω : PointConfig E | straussOrderedReal S ω i ≤ c}
  rw [heq]; exact (hF.inter hG_c).union (hF.compl.inter (MeasurableSet.const _))

/-- Canonical `i`-th point of `ω.pts ∩ S` ordered by `embeddingReal (EuclideanSpace ℝ (Fin d))`. -/
def straussOrderedPt {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (i : ℕ) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : (ω.pts ∩ S).Finite then
    let R : Finset ℝ := h.toFinset.image (embeddingReal _)
    if hi : i < R.card then
      if hex : ∃ x : EuclideanSpace ℝ (Fin d),
          embeddingReal _ x = ((R.orderIsoOfFin rfl) ⟨i, hi⟩).1
      then hex.choose else 0
    else 0
  else 0
theorem straussOrderedPt_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (i : ℕ) :
    straussOrderedPt S ω i = by
      classical
      exact if h : (ω.pts ∩ S).Finite then
        let R : Finset ℝ := h.toFinset.image (embeddingReal _)
        if hi : i < R.card then
          if hex : ∃ x : EuclideanSpace ℝ (Fin d),
              embeddingReal _ x = ((R.orderIsoOfFin rfl) ⟨i, hi⟩).1
          then hex.choose else 0
        else 0
      else 0 := (rfl)

private lemma straussOrderedPt_eq_realDecode {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (i : ℕ) :
    straussOrderedPt S ω i =
      @ite (EuclideanSpace ℝ (Fin d)) ((ω.pts ∩ S).Finite ∧ i < straussPointCount S ω)
        (Classical.propDecidable _) (realDecode (straussOrderedReal S ω i)) 0 := by
  classical
  rw [straussOrderedPt_def]; by_cases hfin : (ω.pts ∩ S).Finite
  · have hcard : (hfin.toFinset.image (embeddingReal _)).card = straussPointCount S ω := by
      rw [Finset.card_image_of_injective _ (measurableEmbedding_embeddingReal _).injective,
        ← straussPointCount_eq_card_of_finite hfin]
    by_cases hi : i < straussPointCount S ω
    · have hiR : i < (hfin.toFinset.image (embeddingReal _)).card := hcard ▸ hi
      rw [dite_eq_left_of_eq_true (eq_true hfin), dite_eq_left_of_eq_true (eq_true hiR),
        realDecode, straussOrderedReal, dite_eq_left_of_eq_true (eq_true hfin),
        dite_eq_left_of_eq_true (eq_true hiR)]
      simp only [hfin, hi, and_self, ↓reduceIte]
    · have hnotR : ¬ i < (hfin.toFinset.image (embeddingReal _)).card := hcard ▸ hi
      rw [dite_eq_left_of_eq_true (eq_true hfin), dite_eq_right_of_eq_false (eq_false hnotR)]
      have hcond : ¬ ((ω.pts ∩ S).Finite ∧ i < straussPointCount S ω) := fun h ↦ hi h.2
      simp only [hcond, ↓reduceIte]
  · rw [dite_eq_right_of_eq_false (eq_false hfin)]
    have hcond : ¬ ((ω.pts ∩ S).Finite ∧ i < straussPointCount S ω) := fun h ↦ hfin h.1
    simp only [hcond, ↓reduceIte]

/-- Measurability of `ω ↦ straussOrderedPt S ω i` for measurable `S`. -/
@[fun_prop] theorem measurable_straussOrderedPt {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (i : ℕ) :
    Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦ straussOrderedPt S ω i := by
  classical
  have hF : MeasurableSet {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
      (ω.pts ∩ S).Finite ∧ i < straussPointCount S ω} :=
    (measurableSet_finite_inter hS).inter ((measurable_straussPointCount hS) measurableSet_Ioi)
  simp_rw [straussOrderedPt_eq_realDecode]
  exact (measurable_realDecode.comp (measurable_straussOrderedReal hS i)).ite hF measurable_const

private lemma straussOrderedPt_eq_orderIso {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {ω : PointConfig (EuclideanSpace ℝ (Fin d))} (hfin : (ω.pts ∩ S).Finite) {i : ℕ}
    (hi : i < straussPointCount S ω) :
    straussOrderedPt S ω i ∈ hfin.toFinset ∧
      embeddingReal (EuclideanSpace ℝ (Fin d)) (straussOrderedPt S ω i) =
        (((hfin.toFinset.image (embeddingReal _)).orderIsoOfFin rfl) ⟨i, by
          rw [Finset.card_image_of_injective _ (measurableEmbedding_embeddingReal _).injective,
            ← straussPointCount_eq_card_of_finite hfin]; exact hi⟩).1 := by
  classical
  have hf := measurableEmbedding_embeddingReal (EuclideanSpace ℝ (Fin d))
  let R : Finset ℝ := hfin.toFinset.image (embeddingReal _)
  have hiR : i < R.card := by
    dsimp only [R]; rw [Finset.card_image_of_injective _ hf.injective,
      ← straussPointCount_eq_card_of_finite hfin]; exact hi
  obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp ((R.orderIsoOfFin rfl) ⟨i, hiR⟩).2
  have hex : ∃ y : EuclideanSpace ℝ (Fin d),
      embeddingReal _ y = ((R.orderIsoOfFin rfl) ⟨i, hiR⟩).1 := ⟨x, hfx⟩
  have hpt : straussOrderedPt S ω i = x := by
    rw [straussOrderedPt_def, dite_eq_left_of_eq_true (eq_true hfin)]; dsimp only [R] at hex ⊢
    rw [dite_eq_left_of_eq_true (eq_true hiR), dite_eq_left_of_eq_true (eq_true hex)]
    exact hf.injective (hex.choose_spec.trans hfx.symm)
  exact ⟨hpt ▸ hx, hpt ▸ hfx⟩

/-- Membership of `straussOrderedPt S ω i` in `hfin.toFinset` for `i < straussPointCount S ω`. -/
theorem straussOrderedPt_mem_of_finite {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {ω : PointConfig (EuclideanSpace ℝ (Fin d))} (hfin : (ω.pts ∩ S).Finite) {i : ℕ}
    (hi : i < straussPointCount S ω) : straussOrderedPt S ω i ∈ hfin.toFinset :=
  (straussOrderedPt_eq_orderIso hfin hi).1

/-- Injectivity of `i ↦ straussOrderedPt S ω i` on `i < straussPointCount S ω`. -/
theorem straussOrderedPt_inj {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {ω : PointConfig (EuclideanSpace ℝ (Fin d))} (hfin : (ω.pts ∩ S).Finite)
    {i j : ℕ} (hi : i < straussPointCount S ω) (hj : j < straussPointCount S ω)
    (hij : straussOrderedPt S ω i = straussOrderedPt S ω j) : i = j :=
  congrArg Fin.val (((hfin.toFinset.image (embeddingReal _)).orderIsoOfFin rfl).injective
    (Subtype.ext ((straussOrderedPt_eq_orderIso hfin hi).2.symm.trans
      ((congrArg (embeddingReal _) hij).trans (straussOrderedPt_eq_orderIso hfin hj).2))))

/-- Canonical bijection `Fin (straussPointCount S ω) ≃ hfin.toFinset`. -/
def straussOrderedEquiv {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {ω : PointConfig (EuclideanSpace ℝ (Fin d))} (hfin : (ω.pts ∩ S).Finite) :
    Fin (straussPointCount S ω) ≃ hfin.toFinset :=
  Equiv.ofBijective (fun i ↦ ⟨straussOrderedPt S ω i.1, straussOrderedPt_mem_of_finite hfin i.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ Fin.ext (straussOrderedPt_inj hfin i.2 j.2 (congrArg Subtype.val hij)),
       by simp [straussPointCount_eq_card_of_finite hfin]⟩)

@[simp, grind =] theorem coe_straussOrderedEquiv_apply {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {ω : PointConfig (EuclideanSpace ℝ (Fin d))}
    (hfin : (ω.pts ∩ S).Finite) (i : Fin (straussPointCount S ω)) :
    (straussOrderedEquiv hfin i).1 = straussOrderedPt S ω i.1 := (rfl)

/-- Single-trial measure `(straussRefMeasure d rate S).prod (Measure.infinitePi ...)`. -/
def arStraussTrialMeasure (d : ℕ) (rate : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (PointConfig (EuclideanSpace ℝ (Fin d)) × (ℕ × ℕ → ℝ)) :=
  (straussRefMeasure d rate S).prod
    (Measure.infinitePi fun _ : ℕ × ℕ ↦ TauCeti.Probability.uniformMeasure 0 1)
theorem arStraussTrialMeasure_def (d : ℕ) (rate : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin d))) :
    arStraussTrialMeasure d rate S = (straussRefMeasure d rate S).prod
      (Measure.infinitePi fun _ : ℕ × ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) := (rfl)

/-- `arStraussTrialMeasure d rate S` is a probability measure. -/
instance instIsProbabilityMeasureArStraussTrialMeasure (d : ℕ) (rate : ℝ≥0)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsProbabilityMeasure (arStraussTrialMeasure d rate S) := by
  rw [arStraussTrialMeasure_def]; infer_instance

/-- Acceptance condition for a single `AR-Strauss` proposal `(X, U)`. -/
def arStraussAccept {d : ℕ} (γ r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (X : PointConfig (EuclideanSpace ℝ (Fin d))) (U : ℕ × ℕ → ℝ) : Prop :=
  ∀ i j, i < j → j < straussPointCount S X →
    U (i, j) ≤ straussFactor γ r (straussOrderedPt S X i) (straussOrderedPt S X j)
@[grind =]
theorem arStraussAccept_iff {d : ℕ} {γ r : ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {X : PointConfig (EuclideanSpace ℝ (Fin d))} {U : ℕ × ℕ → ℝ} :
    arStraussAccept γ r S X U ↔ ∀ i j, i < j → j < straussPointCount S X →
      U (i, j) ≤ straussFactor γ r (straussOrderedPt S X i) (straussOrderedPt S X j) :=
  Iff.rfl

/-- Joint measurability of the single-trial `AR-Strauss` acceptance event for measurable `S`. -/
theorem measurableSet_arStraussAccept {d : ℕ} (γ r : ℝ) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) :
    MeasurableSet {p : PointConfig (EuclideanSpace ℝ (Fin d)) × (ℕ × ℕ → ℝ) |
      arStraussAccept γ r S p.1 p.2} := by
  let T (i j : ℕ) : Set (PointConfig (EuclideanSpace ℝ (Fin d)) × (ℕ × ℕ → ℝ)) :=
    if i < j then {p | straussPointCount S p.1 ≤ j} ∪
      {p | p.2 (i, j) ≤ straussFactor γ r (straussOrderedPt S p.1 i) (straussOrderedPt S p.1 j)}
    else univ
  have heq : {p : PointConfig (EuclideanSpace ℝ (Fin d)) × (ℕ × ℕ → ℝ) |
      arStraussAccept γ r S p.1 p.2} = ⋂ (i : ℕ) (j : ℕ), T i j := by
    ext p; simp only [mem_ofPred_eq, arStraussAccept_iff, mem_iInter]
    refine ⟨fun h i j ↦ ?_, fun h i j hij hj ↦ ?_⟩
    · by_cases hij : i < j
      · dsimp only [T]; simp only [hij, ↓reduceIte]
        exact (lt_or_ge j (straussPointCount S p.1)).elim (fun hj ↦ Or.inr (h i j hij hj)) Or.inl
      · dsimp only [T]; simp only [hij, ↓reduceIte]; exact mem_univ _
    · have hij' := h i j; dsimp only [T] at hij'; simp only [hij, ↓reduceIte] at hij'
      exact hij'.elim (fun hle ↦ absurd hj hle.not_gt) id
  rw [heq]; refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  dsimp only [T]; by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    have hdist : Measurable fun p : PointConfig (EuclideanSpace ℝ (Fin d)) × (ℕ × ℕ → ℝ) ↦
        dist (straussOrderedPt S p.1 i) (straussOrderedPt S p.1 j) :=
      ((measurable_straussOrderedPt hS i).comp measurable_fst).dist
        ((measurable_straussOrderedPt hS j).comp measurable_fst)
    have hm2 : Measurable fun p : PointConfig (EuclideanSpace ℝ (Fin d)) × (ℕ × ℕ → ℝ) ↦
        straussFactor γ r (straussOrderedPt S p.1 i) (straussOrderedPt S p.1 j) := by
      simp_rw [straussFactor_def]
      exact measurable_const.ite (measurableSet_le hdist measurable_const) measurable_const
    exact ((measurable_straussPointCount hS).comp measurable_fst measurableSet_Iic).union
      (measurableSet_le ((measurable_pi_apply (i, j)).comp measurable_snd) hm2)
  · simp only [hij, ↓reduceIte]; exact MeasurableSet.univ

private lemma uniformMeasure_zero_one_Iic {c : ℝ} (hc1 : c ≤ 1) :
    TauCeti.Probability.uniformMeasure 0 1 (Set.Iic c) = ENNReal.ofReal c := by
  have hinter : Set.Iic c ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 c := by
    ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun ⟨htc, ht0, _⟩ ↦ ⟨ht0, htc⟩, fun ⟨ht0, htc⟩ ↦ ⟨htc, ht0, htc.trans hc1⟩⟩
  rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
    hinter, Real.volume_Ioc, sub_zero]

/-- Conditional on a configuration `X` with `(X.pts ∩ S).Finite`, the uniform trials accept
with probability `straussDensity γ r S X`. -/
theorem infinitePi_uniform_arStraussAccept {d : ℕ} {γ r : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {X : PointConfig (EuclideanSpace ℝ (Fin d))}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hfin : (X.pts ∩ S).Finite) :
    (Measure.infinitePi fun _ : ℕ × ℕ ↦ TauCeti.Probability.uniformMeasure 0 1)
        {U | arStraussAccept γ r S X U} = ENNReal.ofReal (straussDensity γ r S X) := by
  let n := straussPointCount S X
  let I : Finset (ℕ × ℕ) := (Finset.range n ×ˢ Finset.range n).filter (fun ij ↦ ij.1 < ij.2)
  let t : ℕ × ℕ → Set ℝ :=
    fun ij ↦ Set.Iic (straussFactor γ r (straussOrderedPt S X ij.1) (straussOrderedPt S X ij.2))
  have hset : {U : ℕ × ℕ → ℝ | arStraussAccept γ r S X U} = (I : Set (ℕ × ℕ)).pi t := by
    ext U; simp only [mem_ofPred_eq, arStraussAccept_iff, Set.mem_pi, Finset.mem_coe, I,
      Finset.mem_filter, Finset.mem_product, Finset.mem_range, t, mem_Iic]
    exact ⟨fun h ij ⟨⟨_, hj⟩, hij⟩ ↦ h ij.1 ij.2 hij hj,
      fun h i j hij hj ↦ h (i, j) ⟨⟨hij.trans hj, hj⟩, hij⟩⟩
  rw [hset, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_Iic)]
  have hfac : (∏ ij ∈ I, TauCeti.Probability.uniformMeasure 0 1 (t ij)) =
      ∏ ij ∈ I, ENNReal.ofReal (straussFactor γ r (straussOrderedPt S X ij.1)
        (straussOrderedPt S X ij.2)) := Finset.prod_congr rfl fun ij _ ↦
    uniformMeasure_zero_one_Iic (straussFactor_nonneg_and_le_one hγ0 hγ1 _ _).2
  have hofReal := (ENNReal.ofReal_prod_of_nonneg (s := I)
    (f := fun ij ↦ straussFactor γ r (straussOrderedPt S X ij.1) (straussOrderedPt S X ij.2))
    fun ij _ ↦ (straussFactor_nonneg_and_le_one hγ0 hγ1 _ _).1).symm
  rw [hfac, hofReal]
  have hprod_fin :
      (∏ ij ∈ I, straussFactor γ r (straussOrderedPt S X ij.1) (straussOrderedPt S X ij.2)) =
        ∏ ij ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij ↦ ij.1 < ij.2),
          straussFactor γ r ((straussOrderedEquiv hfin) ij.1).1
            ((straussOrderedEquiv hfin) ij.2).1 := by
    refine Finset.prod_bij (fun (ij : ℕ × ℕ) hij ↦
      let h' := Finset.mem_product.mp (Finset.mem_filter.mp hij).1
      (⟨ij.1, Finset.mem_range.mp h'.1⟩, ⟨ij.2, Finset.mem_range.mp h'.2⟩))
      (fun ij hij ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg (Fin.val ∘ Prod.fst) h)
        (congrArg (Fin.val ∘ Prod.snd) h))
      (fun p hp ↦ ⟨(p.1.1, p.2.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr p.1.2, Finset.mem_range.mpr p.2.2⟩,
        (Finset.mem_filter.mp hp).2⟩, rfl⟩) (fun _ _ ↦ rfl)
  rw [hprod_fin, Finset.prod_filter, Fintype.prod_prod_type]
  have hprod_eq : (∏ i : Fin n, ∏ j : Fin n, if i < j then straussFactor γ r
      ((straussOrderedEquiv hfin) i).1 ((straussOrderedEquiv hfin) j).1 else 1) =
      γ ^ straussClosePairCountFin r hfin.toFinset := by
    rw [straussClosePairCountFin_pow_eq_prod_fin γ r (straussOrderedEquiv hfin)]
    exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_filter _ _).symm
  rw [hprod_eq, straussDensity_eq_pow_of_finite hfin hγ0 hγ1]

private lemma arStraussTrialMeasure_accept_inter_eq {d : ℕ} (rate : ℝ≥0) {γ r : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_top : volume S ≠ ⊤)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {B : Set (PointConfig (EuclideanSpace ℝ (Fin d)))}
    (hB : MeasurableSet B) :
    arStraussTrialMeasure d rate S ({p | arStraussAccept γ r S p.1 p.2} ∩ B ×ˢ univ) =
      ∫⁻ X in B, ENNReal.ofReal (straussDensity γ r S X) ∂straussRefMeasure d rate S := by
  rw [arStraussTrialMeasure_def,
    Measure.prod_apply ((measurableSet_arStraussAccept γ r hS).inter (hB.prod MeasurableSet.univ))]
  have hslice : (fun X ↦ (Measure.infinitePi fun _ : ℕ × ℕ ↦
        TauCeti.Probability.uniformMeasure 0 1)
        (Prod.mk X ⁻¹' ({p | arStraussAccept γ r S p.1 p.2} ∩ B ×ˢ univ))) =
      B.indicator (fun X ↦ (Measure.infinitePi fun _ : ℕ × ℕ ↦
        TauCeti.Probability.uniformMeasure 0 1) {U | arStraussAccept γ r S X U}) := by
    ext X; by_cases hX : X ∈ B
    · rw [indicator_of_mem hX]; congr 1; ext U; simp [hX]
    · rw [indicator_of_notMem hX, show Prod.mk X ⁻¹'
        ({p | arStraussAccept γ r S p.1 p.2} ∩ B ×ˢ univ) = ∅ by ext U; simp [hX], measure_empty]
  rw [hslice, lintegral_indicator hB]; refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_finite_inter_straussRefMeasure rate hS hS_top)]
    with X hfin; exact infinitePi_uniform_arStraussAccept hγ0 hγ1 hfin

/-- Exact `ℝ≥0∞` single-trial acceptance probability of `AR-Strauss`. -/
theorem arStraussTrialMeasure_accept_eq {d : ℕ} (rate : ℝ≥0) {γ r : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_top : volume S ≠ ⊤)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    arStraussTrialMeasure d rate S {p | arStraussAccept γ r S p.1 p.2} =
      ENNReal.ofReal (∫ ω, straussDensity γ r S ω ∂straussRefMeasure d rate S) := by
  have hint : Integrable (straussDensity γ r S) (straussRefMeasure d rate S) :=
    Integrable.of_bound (measurable_straussDensity γ r hS).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (straussDensity_nonneg γ r S ω)]
        exact straussDensity_le_one γ r S ω)
  calc arStraussTrialMeasure d rate S {p | arStraussAccept γ r S p.1 p.2}
      = arStraussTrialMeasure d rate S ({p | arStraussAccept γ r S p.1 p.2} ∩ univ ×ˢ univ) := by
        rw [univ_prod_univ, inter_univ]
    _ = ∫⁻ X, ENNReal.ofReal (straussDensity γ r S X) ∂straussRefMeasure d rate S := by
        simpa [Measure.restrict_univ] using
          arStraussTrialMeasure_accept_inter_eq rate hS hS_top hγ0 hγ1 MeasurableSet.univ
    _ = ENNReal.ofReal (∫ ω, straussDensity γ r S ω ∂straussRefMeasure d rate S) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall (straussDensity_nonneg γ r S))).symm

/-- Real-valued single-trial acceptance probability of `AR-Strauss`. -/
theorem arStraussTrialMeasure_real_accept_eq {d : ℕ} (rate : ℝ≥0) {γ r : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_top : volume S ≠ ⊤)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (arStraussTrialMeasure d rate S).real {p | arStraussAccept γ r S p.1 p.2} =
      ∫ ω, straussDensity γ r S ω ∂straussRefMeasure d rate S := by
  rw [Measure.real, arStraussTrialMeasure_accept_eq rate hS hS_top hγ0 hγ1,
    ENNReal.toReal_ofReal (integral_nonneg (straussDensity_nonneg γ r S))]

/-- Strict positivity of the single-trial acceptance probability of `AR-Strauss`. -/
theorem arStraussTrialMeasure_real_accept_pos {d : ℕ} (rate : ℝ≥0) {γ r : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_top : volume S ≠ ⊤)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    0 < (arStraussTrialMeasure d rate S).real {p | arStraussAccept γ r S p.1 p.2} := by
  rw [arStraussTrialMeasure_real_accept_eq rate hS hS_top hγ0 hγ1]
  exact integral_straussDensity_pos rate γ r hS hS_top

/-- Infinite-stream probability measure of i.i.d. single trials for `AR-Strauss`. -/
def arStraussStreamMeasure (d : ℕ) (rate : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (ℕ → PointConfig (EuclideanSpace ℝ (Fin d)) × (ℕ × ℕ → ℝ)) :=
  Measure.infinitePi fun _ : ℕ ↦ arStraussTrialMeasure d rate S

theorem arStraussStreamMeasure_def (d : ℕ) (rate : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin d))) :
    arStraussStreamMeasure d rate S =
      Measure.infinitePi fun _ : ℕ ↦ arStraussTrialMeasure d rate S := (rfl)

/-- `arStraussStreamMeasure d rate S` is a probability measure. -/
instance instIsProbabilityMeasureArStraussStreamMeasure (d : ℕ) (rate : ℝ≥0)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsProbabilityMeasure (arStraussStreamMeasure d rate S) := by
  rw [arStraussStreamMeasure_def]; infer_instance

/-- The trials in `arStraussStreamMeasure d rate S` form an independent family. -/
theorem iIndepFun_arStraussStream (d : ℕ) (rate : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin d))) :
    iIndepFun (fun n (s : ℕ → PointConfig (EuclideanSpace ℝ (Fin d)) × (ℕ × ℕ → ℝ)) ↦ s n)
      (arStraussStreamMeasure d rate S) := TauCeti.Probability.iIndepFun_eval_infinitePi _

/-- Splitting the first trial `s 0` from the tail stream `fun n ↦ s (n + 1)` gives the
product law `(arStraussTrialMeasure d rate S).prod (arStraussStreamMeasure d rate S)`. -/
theorem map_head_tail_arStraussStreamMeasure (d : ℕ) (rate : ℝ≥0)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    (arStraussStreamMeasure d rate S).map (fun s ↦ (s 0, fun n ↦ s (n + 1))) =
      (arStraussTrialMeasure d rate S).prod (arStraussStreamMeasure d rate S) := by
  let e : Option ℕ → ℕ := Option.elim' 0 Nat.succ
  have he : Function.Injective e := fun a b hab ↦ by
    cases a <;> cases b <;> first | rfl | exact False.elim (Nat.zero_ne_add_one _ hab) |
      exact False.elim (Nat.add_one_ne_zero _ hab) | exact congrArg some (Nat.succ.inj hab)
  have hm1 : Measurable fun y : Option ℕ →
      PointConfig (EuclideanSpace ℝ (Fin d)) × (ℕ × ℕ → ℝ) ↦ (y none, fun n ↦ y (some n)) :=
    (measurable_pi_apply none).prodMk (Measurable.of_eval fun n ↦ measurable_pi_apply (some n))
  have hm2 : Measurable fun s : ℕ → PointConfig (EuclideanSpace ℝ (Fin d)) × (ℕ × ℕ → ℝ) ↦
      fun o ↦ s (e o) := Measurable.of_eval fun o ↦ measurable_pi_apply (e o)
  rw [show (fun s : ℕ → PointConfig (EuclideanSpace ℝ (Fin d)) × (ℕ × ℕ → ℝ) ↦
        (s 0, fun n ↦ s (n + 1))) = (fun y : Option ℕ → _ ↦ (y none, fun n ↦ y (some n))) ∘
      (fun s o ↦ s (e o)) from rfl, arStraussStreamMeasure_def, ← Measure.map_map hm1 hm2,
    Measure.map_infinitePi_infinitePi_of_inj he,
    TauCeti.MeasureTheory.Measure.infinitePi_map_none_some]

/-- Output of `AR-Strauss(S, γ, r, λ)` along an infinite trial stream `s`. -/
def arStraussOutput (d : ℕ) (γ r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (s : ℕ → PointConfig (EuclideanSpace ℝ (Fin d)) × (ℕ × ℕ → ℝ)) :
    PointConfig (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if h : ∃ k : ℕ, arStraussAccept γ r S (s k).1 (s k).2 then
    (s (Nat.find h)).1 else PointConfig.empty

theorem arStraussOutput_def (d : ℕ) (γ r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (s : ℕ → PointConfig (EuclideanSpace ℝ (Fin d)) × (ℕ × ℕ → ℝ)) :
    arStraussOutput d γ r S s = by
      classical
      exact if h : ∃ k : ℕ, arStraussAccept γ r S (s k).1 (s k).2 then
        (s (Nat.find h)).1 else PointConfig.empty := (rfl)

/-- One-step recursive characterization of `arStraussOutput`. -/
theorem arStraussOutput_step (d : ℕ) (γ r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (s : ℕ → PointConfig (EuclideanSpace ℝ (Fin d)) × (ℕ × ℕ → ℝ)) :
    arStraussOutput d γ r S s = by
      classical
      exact if arStraussAccept γ r S (s 0).1 (s 0).2 then (s 0).1
        else arStraussOutput d γ r S (fun n ↦ s (n + 1)) := by
  classical
  rw [arStraussOutput_def]; by_cases h0 : arStraussAccept γ r S (s 0).1 (s 0).2
  · have hex : ∃ k : ℕ, arStraussAccept γ r S (s k).1 (s k).2 := ⟨0, h0⟩
    simp only [hex, h0, ↓reduceDIte, ↓reduceIte,
      (Nat.find_eq_iff hex).mpr ⟨h0, fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩]
  · simp only [h0, ↓reduceIte]; rw [arStraussOutput_def]
    by_cases hex : ∃ k : ℕ, arStraussAccept γ r S (s k).1 (s k).2
    · have hex' : ∃ k : ℕ, arStraussAccept γ r S (s (k + 1)).1 (s (k + 1)).2 := by
        rcases hex with ⟨k, hk⟩; cases k with | zero => exact absurd hk h0 | succ k => exact ⟨k, hk⟩
      have hfind : Nat.find hex = Nat.find hex' + 1 := by
        refine (Nat.find_eq_iff hex).mpr ⟨Nat.find_spec hex', fun m hm ↦ ?_⟩
        cases m with
        | zero => exact h0
        | succ m => exact Nat.find_min hex' (Nat.lt_of_succ_lt_succ hm)
      simp only [hex, hex', ↓reduceDIte, hfind]
    · have hnot' : ¬ ∃ k : ℕ, arStraussAccept γ r S (s (k + 1)).1 (s (k + 1)).2 :=
        fun ⟨k, hk⟩ ↦ hex ⟨k + 1, hk⟩
      simp only [hex, hnot', ↓reduceDIte]

private def arStraussFirstHit {d : ℕ} (γ r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    Set (ℕ → PointConfig (EuclideanSpace ℝ (Fin d)) × (ℕ × ℕ → ℝ)) :=
  {s | (∀ j < k, ¬ arStraussAccept γ r S (s j).1 (s j).2) ∧ arStraussAccept γ r S (s k).1 (s k).2}

private lemma measurableSet_arStraussFirstHit {d : ℕ} (γ r : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (k : ℕ) :
    MeasurableSet (arStraussFirstHit γ r S k) := by
  have hA := measurableSet_arStraussAccept γ r hS
  rw [show arStraussFirstHit γ r S k =
      (⋂ j ∈ Finset.range k, (fun s ↦ s j) ⁻¹' {p | arStraussAccept γ r S p.1 p.2}ᶜ) ∩
        ((fun s ↦ s k) ⁻¹' {p | arStraussAccept γ r S p.1 p.2}) by ext s; simp [arStraussFirstHit]]
  exact (Finset.measurableSet_biInter _ fun j _ ↦ hA.compl.preimage (measurable_pi_apply j)).inter
    (hA.preimage (measurable_pi_apply k))

private lemma pairwise_disjoint_arStraussFirstHit {d : ℕ} (γ r : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : Pairwise (Disjoint on arStraussFirstHit γ r S) := by
  intro j k hne; rw [Function.onFun, Set.disjoint_left]; intro s hsj hsk
  wlog hlt : j < k generalizing j k
  · exact this hne.symm hsk hsj (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  exact hsk.1 j hlt hsj.2

private lemma iUnion_arStraussFirstHit {d : ℕ} (γ r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    (⋃ k : ℕ, arStraussFirstHit γ r S k) =
      {s | ∃ k : ℕ, arStraussAccept γ r S (s k).1 (s k).2} := by
  classical
  ext s; simp only [mem_iUnion, mem_ofPred_eq, arStraussFirstHit]
  exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩,
    fun h ↦ ⟨Nat.find h, fun j hj ↦ Nat.find_min h hj, Nat.find_spec h⟩⟩

private lemma arStraussOutput_eq_on_firstHit {d : ℕ} (γ r : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d)))
    {s : ℕ → PointConfig (EuclideanSpace ℝ (Fin d)) × (ℕ × ℕ → ℝ)} {k : ℕ}
    (hs : s ∈ arStraussFirstHit γ r S k) : arStraussOutput d γ r S s = (s k).1 := by
  classical
  have hex : ∃ m : ℕ, arStraussAccept γ r S (s m).1 (s m).2 := ⟨k, hs.2⟩
  rw [arStraussOutput_def, dite_eq_left_of_eq_true (eq_true hex),
    (Nat.find_eq_iff hex).mpr ⟨hs.2, hs.1⟩]

/-- Measurability of `arStraussOutput d γ r S` on the stream space when `S` is measurable. -/
@[fun_prop] theorem measurable_arStraussOutput {d : ℕ} (γ r : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    Measurable (arStraussOutput d γ r S) := by
  classical
  intro B hB
  have hpre : arStraussOutput d γ r S ⁻¹' B =
      (⋃ k : ℕ, arStraussFirstHit γ r S k ∩ (fun s ↦ (s k).1) ⁻¹' B) ∪
        ((⋃ k : ℕ, arStraussFirstHit γ r S k)ᶜ ∩
          (if PointConfig.empty ∈ B then (univ : Set _) else ∅)) := by
    ext s; simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff]
    by_cases hterm : ∃ k : ℕ, arStraussAccept γ r S (s k).1 (s k).2
    · have hU : s ∈ ⋃ k : ℕ, arStraussFirstHit γ r S k :=
        (iUnion_arStraussFirstHit γ r S).symm ▸ hterm
      obtain ⟨k, hk⟩ := mem_iUnion.mp hU
      refine ⟨fun hsB ↦ Or.inl (mem_iUnion.mpr ⟨k, hk, ?_⟩), fun h ↦ h.elim (fun hI ↦ ?_)
        fun ⟨hnotU, _⟩ ↦ absurd hU hnotU⟩
      · change (s k).1 ∈ B; rwa [← arStraussOutput_eq_on_firstHit γ r S hk]
      · obtain ⟨m, hm, _⟩ := mem_iUnion.mp hI; rwa [arStraussOutput_eq_on_firstHit γ r S hm]
    · have hnotU : s ∉ ⋃ k : ℕ, arStraussFirstHit γ r S k :=
        fun hU ↦ hterm ((iUnion_arStraussFirstHit γ r S).subset hU)
      have hout : arStraussOutput d γ r S s = PointConfig.empty := by
        rw [arStraussOutput_def, dite_eq_right_of_eq_false (eq_false hterm)]
      rw [hout]; split_ifs with h0
      · exact ⟨fun _ ↦ Or.inr ⟨hnotU, mem_univ _⟩, fun _ ↦ h0⟩
      · exact ⟨fun h ↦ absurd h h0, fun h ↦ h.elim
          (fun hI ↦ absurd (mem_iUnion.mpr (let ⟨k, hk, _⟩ := mem_iUnion.mp hI; ⟨k, hk⟩)) hnotU)
          fun ⟨_, hemp⟩ ↦ False.elim hemp⟩
  rw [hpre]; refine (MeasurableSet.iUnion fun k ↦ (measurableSet_arStraussFirstHit γ r hS k).inter
    (hB.preimage (measurable_fst.comp (measurable_pi_apply k)))).union ?_
  have hconst : MeasurableSet (if (PointConfig.empty : PointConfig (EuclideanSpace ℝ (Fin d))) ∈ B
      then (univ : Set (ℕ → PointConfig (EuclideanSpace ℝ (Fin d)) × (ℕ × ℕ → ℝ))) else ∅) := by
    by_cases h0 : (PointConfig.empty : PointConfig (EuclideanSpace ℝ (Fin d))) ∈ B <;> simp [h0]
  exact (MeasurableSet.iUnion (fun k ↦ measurableSet_arStraussFirstHit γ r hS k)).compl.inter hconst

/-- Almost-sure finite termination of `AR-Strauss(S, γ, r, λ)` for `γ ∈ [0, 1]`. -/
theorem ae_terminates_arStrauss {d : ℕ} (rate : ℝ≥0) {γ r : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_top : volume S ≠ ⊤)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∀ᵐ s ∂arStraussStreamMeasure d rate S, ∃ k : ℕ, arStraussAccept γ r S (s k).1 (s k).2 := by
  let A : Set (PointConfig (EuclideanSpace ℝ (Fin d)) × (ℕ × ℕ → ℝ)) :=
    {p | arStraussAccept γ r S p.1 p.2}
  have hA : MeasurableSet A := measurableSet_arStraussAccept γ r hS
  have hpos_real : 0 < (arStraussTrialMeasure d rate S).real A :=
    arStraussTrialMeasure_real_accept_pos rate hS hS_top hγ0 hγ1
  rw [Measure.real] at hpos_real
  have hpos : 0 < arStraussTrialMeasure d rate S A := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (arStraussTrialMeasure d rate S) A)]
    exact ENNReal.ofReal_pos.mpr hpos_real
  have hlt : arStraussTrialMeasure d rate S Aᶜ < 1 := by
    rw [measure_compl hA (measure_ne_top _ A), measure_univ]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
  have htail (N : ℕ) : arStraussStreamMeasure d rate S
      {s | ¬ ∃ k : ℕ, arStraussAccept γ r S (s k).1 (s k).2} ≤
        (arStraussTrialMeasure d rate S Aᶜ) ^ N := by
    have hsub : {s | ¬ ∃ k : ℕ, arStraussAccept γ r S (s k).1 (s k).2} ⊆
        (Finset.range N : Set ℕ).pi (fun _ ↦ Aᶜ) := fun s hs k _ hk ↦ hs ⟨k, hk⟩
    refine (measure_mono hsub).trans_eq ?_
    rw [arStraussStreamMeasure_def, Measure.infinitePi_pi _ (fun _ _ ↦ hA.compl),
      Finset.prod_const, Finset.card_range]
  exact ae_iff.mpr (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) (Filter.Eventually.of_forall htail)) bot_le)

private lemma arStraussStreamMeasure_firstHit_inter {d : ℕ} (rate : ℝ≥0) {γ r : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    {B : Set (PointConfig (EuclideanSpace ℝ (Fin d)))} (hB : MeasurableSet B) (k : ℕ) :
    arStraussStreamMeasure d rate S (arStraussFirstHit γ r S k ∩ (fun s ↦ (s k).1) ⁻¹' B) =
      (arStraussTrialMeasure d rate S {p | arStraussAccept γ r S p.1 p.2}ᶜ) ^ k *
        arStraussTrialMeasure d rate S ({p | arStraussAccept γ r S p.1 p.2} ∩ B ×ˢ univ) := by
  let A : Set (PointConfig (EuclideanSpace ℝ (Fin d)) × (ℕ × ℕ → ℝ)) :=
    {p | arStraussAccept γ r S p.1 p.2}
  have hA : MeasurableSet A := measurableSet_arStraussAccept γ r hS
  let t : ℕ → Set (PointConfig (EuclideanSpace ℝ (Fin d)) × (ℕ × ℕ → ℝ)) :=
    fun j ↦ if j < k then Aᶜ else A ∩ B ×ˢ univ
  have hcyl : arStraussFirstHit γ r S k ∩ (fun s ↦ (s k).1) ⁻¹' B =
      (Finset.range (k + 1) : Set ℕ).pi t := by
    ext s; simp only [mem_inter_iff, arStraussFirstHit, mem_ofPred_eq, mem_preimage, Set.mem_pi,
      Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff, t]
    refine ⟨fun ⟨⟨hprev, hk⟩, hB_k⟩ j hj ↦ ?_, fun hpi ↦ ⟨⟨fun j hj ↦ ?_, ?_⟩, ?_⟩⟩
    · split_ifs with hjk
      · exact hprev j hjk
      · obtain rfl : j = k := Nat.le_antisymm hj (not_lt.mp hjk); exact ⟨hk, hB_k, mem_univ _⟩
    · have hj' := hpi j hj.le; simp only [hj, ↓reduceIte] at hj'; exact hj'
    · have hk' := hpi k le_rfl; simp only [lt_irrefl, ↓reduceIte] at hk'; exact hk'.1
    · have hk' := hpi k le_rfl; simp only [lt_irrefl, ↓reduceIte] at hk'; exact hk'.2.1
  have ht_meas : ∀ j ∈ Finset.range (k + 1), MeasurableSet (t j) := fun j _ ↦ by
    dsimp only [t]; split_ifs <;> [exact hA.compl; exact hA.inter (hB.prod MeasurableSet.univ)]
  have hcongr : ∀ j ∈ Finset.range k,
      arStraussTrialMeasure d rate S (t j) = arStraussTrialMeasure d rate S Aᶜ := fun j hj ↦ by
    simp [t, Finset.mem_range.mp hj]
  have hprod_lt : (∏ j ∈ Finset.range k, arStraussTrialMeasure d rate S (t j)) =
      (arStraussTrialMeasure d rate S Aᶜ) ^ k := by
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_range]
  rw [hcyl, arStraussStreamMeasure_def, Measure.infinitePi_pi _ ht_meas, Finset.prod_range_succ,
    hprod_lt, show t k = A ∩ B ×ˢ univ by simp [t]]

/-- Exactness of `AR-Strauss(S, γ, r, λ)`: the distribution of `arStraussOutput` equals
`gibbsSpecMeasure`. -/
theorem map_arStraussOutput_arStraussStreamMeasure {d : ℕ} (rate : ℝ≥0) {γ r : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_top : volume S ≠ ⊤)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (arStraussStreamMeasure d rate S).map (arStraussOutput d γ r S) =
      gibbsSpecMeasure volume (straussGibbsPotential γ r) rate (straussGibbsBeta γ) S
        PointConfig.empty := by
  rw [← rejectionTargetMeasure_straussRefMeasure_eq_gibbsSpecMeasure rate γ r hS]
  let A : Set (PointConfig (EuclideanSpace ℝ (Fin d)) × (ℕ × ℕ → ℝ)) :=
    {p | arStraussAccept γ r S p.1 p.2}
  have hA : MeasurableSet A := measurableSet_arStraussAccept γ r hS
  ext B hB
  have hterm : arStraussStreamMeasure d rate S (⋃ k : ℕ, arStraussFirstHit γ r S k)ᶜ = 0 := by
    rw [iUnion_arStraussFirstHit]; exact ae_iff.mp (ae_terminates_arStrauss rate hS hS_top hγ0 hγ1)
  have hsub2 : (⋃ k : ℕ, arStraussFirstHit γ r S k ∩ (fun s ↦ (s k).1) ⁻¹' B) ⊆
      arStraussOutput d γ r S ⁻¹' B := fun s hs ↦ by
    obtain ⟨k, hk, hsB⟩ := mem_iUnion.mp hs
    rw [mem_preimage, arStraussOutput_eq_on_firstHit γ r S hk]; exact hsB
  have hpre_eq : arStraussStreamMeasure d rate S (arStraussOutput d γ r S ⁻¹' B) =
      arStraussStreamMeasure d rate S
        (⋃ k : ℕ, arStraussFirstHit γ r S k ∩ (fun s ↦ (s k).1) ⁻¹' B) := by
    have hsub : (arStraussOutput d γ r S ⁻¹' B) \
        (⋃ k : ℕ, arStraussFirstHit γ r S k ∩ (fun s ↦ (s k).1) ⁻¹' B) ⊆
        (⋃ k : ℕ, arStraussFirstHit γ r S k)ᶜ := fun s hs hU ↦ by
      obtain ⟨k, hk⟩ := mem_iUnion.mp hU; exact hs.2 (mem_iUnion.mpr ⟨k, hk, by
        rw [mem_preimage, ← arStraussOutput_eq_on_firstHit γ r S hk]; exact hs.1⟩)
    refine le_antisymm ?_ (measure_mono hsub2); rw [← Set.sdiff_union_of_subset hsub2]
    exact (measure_union_le _ _).trans_eq (by rw [measure_mono_null hsub hterm, zero_add])
  have hdisj : Pairwise (Disjoint on fun k ↦
      arStraussFirstHit γ r S k ∩ (fun s ↦ (s k).1) ⁻¹' B) := fun j k hne ↦
    (pairwise_disjoint_arStraussFirstHit γ r S hne).mono inter_subset_left inter_subset_left
  have hm_piece (k : ℕ) : MeasurableSet (arStraussFirstHit γ r S k ∩ (fun s ↦ (s k).1) ⁻¹' B) :=
    (measurableSet_arStraussFirstHit γ r hS k).inter
      (hB.preimage (measurable_fst.comp (measurable_pi_apply k)))
  rw [Measure.map_apply (measurable_arStraussOutput γ r hS) hB, hpre_eq,
    measure_iUnion hdisj hm_piece]
  simp_rw [arStraussStreamMeasure_firstHit_inter rate hS hB]
  rw [ENNReal.tsum_mul_right, measure_compl hA (measure_ne_top _ A), measure_univ,
    ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one,
    arStraussTrialMeasure_accept_eq rate hS hS_top hγ0 hγ1,
    arStraussTrialMeasure_accept_inter_eq rate hS hS_top hγ0 hγ1 hB,
    rejectionTargetMeasure_apply _ _ hB]
  have hint : Integrable (straussDensity γ r S) (straussRefMeasure d rate S) :=
    Integrable.of_bound (measurable_straussDensity γ r hS).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (straussDensity_nonneg γ r S ω)]
        exact straussDensity_le_one γ r S ω)
  have hZ : ∫⁻ ω, ENNReal.ofReal |straussDensity γ r S ω| ∂straussRefMeasure d rate S =
      ENNReal.ofReal (∫ ω, straussDensity γ r S ω ∂straussRefMeasure d rate S) := by
    simp_rw [fun ω ↦ abs_of_nonneg (straussDensity_nonneg γ r S ω)]
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (straussDensity_nonneg γ r S))).symm
  rw [hZ]; simp_rw [fun ω ↦ abs_of_nonneg (straussDensity_nonneg γ r S ω)]

end ARStrauss

/-! ### 5. Benchmark witnesses on `[0, 1]^2` -/

section Witnesses

/-- Figure 1 hard-core benchmark (`[0, 1]^2`, `λ = 200`, `γ = 0`, `r = 3 / 20`): `Z_h > 0`. -/
theorem integral_straussDensity_fig1_hardCore_pos :
    0 < ∫ ω, straussDensity 0 (3 / 20) (unitCube 2) ω ∂straussRefMeasure 2 200 (unitCube 2) :=
  integral_straussDensity_pos 200 0 (3 / 20) (measurableSet_unitCube 2)
    (volume_unitCube 2 ▸ ENNReal.one_ne_top)

/-- Figure 1 hard-core benchmark (`[0, 1]^2`, `λ = 200`, `γ = 0`, `r = 3 / 20`): exact law. -/
theorem map_arStraussOutput_fig1_hardCore :
    (arStraussStreamMeasure 2 200 (unitCube 2)).map (arStraussOutput 2 0 (3 / 20) (unitCube 2)) =
      gibbsSpecMeasure volume (straussGibbsPotential 0 (3 / 20)) 200 (straussGibbsBeta 0)
        (unitCube 2) PointConfig.empty :=
  map_arStraussOutput_arStraussStreamMeasure 200 (measurableSet_unitCube 2)
    (volume_unitCube 2 ▸ ENNReal.one_ne_top) le_rfl zero_le_one

/-- Soft-core benchmark (`[0, 1]^2`, `λ = 200`, `γ = 1 / 2`, `r = 3 / 20`): `Z_h > 0`. -/
theorem integral_straussDensity_fig1_softCore_pos :
    0 < ∫ ω, straussDensity (1 / 2) (3 / 20) (unitCube 2) ω
      ∂straussRefMeasure 2 200 (unitCube 2) :=
  integral_straussDensity_pos 200 (1 / 2) (3 / 20) (measurableSet_unitCube 2)
    (volume_unitCube 2 ▸ ENNReal.one_ne_top)

/-- Soft-core benchmark (`[0, 1]^2`, `λ = 200`, `γ = 1 / 2`, `r = 3 / 20`): exact law. -/
theorem map_arStraussOutput_fig1_softCore :
    (arStraussStreamMeasure 2 200 (unitCube 2)).map
        (arStraussOutput 2 (1 / 2) (3 / 20) (unitCube 2)) =
      gibbsSpecMeasure volume (straussGibbsPotential (1 / 2) (3 / 20)) 200
        (straussGibbsBeta (1 / 2)) (unitCube 2) PointConfig.empty :=
  map_arStraussOutput_arStraussStreamMeasure 200 (measurableSet_unitCube 2)
    (volume_unitCube 2 ▸ ENNReal.one_ne_top) (by norm_num) (by norm_num)

private lemma powersetCard_two_pair {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ({a, b} : Finset α).powersetCard 2 = {{a, b}} := by
  ext p; rw [Finset.mem_powersetCard, Finset.mem_singleton]
  exact ⟨fun ⟨hs, hc⟩ ↦ Finset.eq_of_subset_of_card_le hs (by rw [hc, Finset.card_pair hab]),
    fun hp ↦ by rw [hp]; exact ⟨Finset.Subset.rfl, Finset.card_pair hab⟩⟩

/-- Pointwise non-tautology witness on `unitCube 2` (`r = 3 / 20`). -/
theorem straussDensity_twoPoint_witness_unitCube :
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 10, 0]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    straussDensity 0 (3 / 20) (unitCube 2) (PointConfig.ofFinset {x₀, x₁}) = 0 ∧
      straussDensity (1 / 2) (3 / 20) (unitCube 2) (PointConfig.ofFinset {x₀, x₁}) = 1 / 2 ∧
      straussDensity 0 (3 / 20) (unitCube 2) (PointConfig.ofFinset {x₀, x₂}) = 1 := by
  classical
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 10, 0]
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx₀ : x₀ ∈ unitCube 2 := mem_unitCube.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hx₁ : x₁ ∈ unitCube 2 := mem_unitCube.mpr fun i ↦ by
    fin_cases i
    · simp [x₁]; norm_num
    · simp [x₁]
  have hx₂ : x₂ ∈ unitCube 2 := mem_unitCube.mpr fun i ↦ by fin_cases i <;> simp [x₂]
  have hne₁ : x₀ ≠ x₁ := fun h ↦ by
    simpa [x₀, x₁] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  have hne₂ : x₀ ≠ x₂ := fun h ↦ by
    simpa [x₀, x₂] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  have hd₁ : dist x₀ x₁ = 1 / 10 := by
    rw [EuclideanSpace.dist_eq]; simp [x₀, x₁, Fin.sum_univ_two, Real.dist_eq]
  have hd₂ : dist x₀ x₂ = 1 := by
    rw [EuclideanSpace.dist_eq]; simp [x₀, x₂, Fin.sum_univ_two, Real.dist_eq]
  have hfin₁ : ((PointConfig.ofFinset ({x₀, x₁} : Finset _)).pts ∩ unitCube 2).Finite :=
    PointConfig.pts_ofFinset (s := ({x₀, x₁} : Finset _)) ▸
      Set.Finite.inter_of_left (Finset.finite_toSet _) _
  have hfin₂ : ((PointConfig.ofFinset ({x₀, x₂} : Finset _)).pts ∩ unitCube 2).Finite :=
    PointConfig.pts_ofFinset (s := ({x₀, x₂} : Finset _)) ▸
      Set.Finite.inter_of_left (Finset.finite_toSet _) _
  have hto {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ unitCube 2)
      (hf : ((PointConfig.ofFinset ({x₀, y} : Finset _)).pts ∩ unitCube 2).Finite) :
      hf.toFinset = ({x₀, y} : Finset _) := by
    ext z; simp only [Set.Finite.mem_toFinset, mem_inter_iff, PointConfig.pts_ofFinset,
      Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨And.left, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
  have hto₁ := hto hx₁ hfin₁; have hto₂ := hto hx₂ hfin₂
  have hc₁ : straussClosePairCountFin (3 / 20) hfin₁.toFinset = 1 := by
    rw [hto₁, straussClosePairCountFin_def, powersetCard_two_pair hne₁, Finset.filter_true_of_mem
      (fun p hp ↦ (Finset.mem_singleton.mp hp) ▸ (mem_pair_close_iff hne₁).mpr (by linarith)),
      Finset.card_singleton]
  have hc₂ : straussClosePairCountFin (3 / 20) hfin₂.toFinset = 0 := by
    rw [hto₂, straussClosePairCountFin_def, powersetCard_two_pair hne₂, Finset.filter_false_of_mem
      (fun p hp ↦ (Finset.mem_singleton.mp hp) ▸ (mem_pair_close_iff hne₂).not.mpr (by linarith)),
      Finset.card_empty]
  exact ⟨by rw [straussDensity_eq_pow_of_finite hfin₁ le_rfl zero_le_one, hc₁, pow_one],
    by rw [straussDensity_eq_pow_of_finite hfin₁ (by norm_num) (by norm_num), hc₁, pow_one],
    by rw [straussDensity_eq_pow_of_finite hfin₂ le_rfl zero_le_one, hc₂, pow_zero]⟩

end Witnesses

end Papers.arxiv_2012_08665
