module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanket S. Kalamkar, François Baccelli, Fuad M. Abinader Jr., Andrea S. Marcano Fani, and
Luis G. Uzeda Garcia, "Beam Management in 5G: A Stochastic Geometry Analysis",
arXiv:2012.03181 (v1), https://arxiv.org/abs/2012.03181. Original paper copyright (c) 2020 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.Laplace
public import TauCeti.Probability.PointProcess.Poisson.Independence
public import TauCeti.Probability.PointProcess.Poisson.IntegerValued
public import TauCeti.Probability.PointProcess.Poisson.Sampling.Mecke
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import TauCeti.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.ProductKernel
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Poisson Point Process, Mecke, and Planar Voronoi Basics

Self-contained Poisson random measure, Campbell–Mecke, Voronoi cell support, planar polar-radial
integration, and typical planar Poisson–Voronoi cell area lemmas built on `TauCeti`, `Mathlib`,
and `PaperLib.Probability.StochasticGeometry.VoronoiTessellation`, using standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_03181

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal NNReal BigOperators

/-! ### Void probability and spherical contact evaluations -/

/-- The void probability of a measurable set `A` under a Poisson random measure with intensity `Λ`
equals `exp(-Λ(A))`. -/
theorem voidProb_eq_expNeg {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {A : Set X} (hA : MeasurableSet A) :
    P {ω | N ω A = 0} = (ENNReal.expNeg (Λ A) : ℝ≥0∞) := by
  rw [← Measure.laplaceFunctional_indicator_top hN.measurable hA,
    hN.laplaceFunctional_eq_expNeg (measurable_const.indicator hA)]
  congr 1
  rw [show (fun x ↦ (1 : ℝ≥0∞) - (ENNReal.expNeg (A.indicator (fun _ ↦ ∞) x) : ℝ≥0∞)) =
      A.indicator 1 from funext fun x ↦ by by_cases hx : x ∈ A <;> simp [hx],
    lintegral_indicator_one hA]

/-- The spherical contact (non-void) probability of a measurable set `A` under a Poisson random
measure with intensity `Λ` equals `1 - exp(-Λ(A))`. -/
theorem sphericalContact_eq_one_sub_expNeg {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {A : Set X} (hA : MeasurableSet A) :
    P {ω | N ω A ≠ 0} = 1 - (ENNReal.expNeg (Λ A) : ℝ≥0∞) := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hm : MeasurableSet {ω | N ω A = 0} :=
    ((Measure.measurable_coe hA).comp hN.measurable) (measurableSet_singleton 0)
  rw [show {ω | N ω A ≠ 0} = {ω | N ω A = 0}ᶜ from rfl, prob_compl_eq_one_sub hm,
    voidProb_eq_expNeg hN hA]

/-! ### Measure-addition measurability -/

/-- Addition of measures on a measurable space is jointly measurable. -/
theorem measurable_add_measure {X : Type*} [MeasurableSpace X] :
    Measurable fun p : Measure X × Measure X ↦ p.1 + p.2 :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp_rw [add_apply]
    exact ((Measure.measurable_coe hs).comp measurable_fst).add
      ((Measure.measurable_coe hs).comp measurable_snd)

/-- Adding a Dirac point mass `Measure.dirac x` to a measure `μ` is jointly measurable in
`(x, μ)`. -/
theorem measurable_add_dirac {X : Type*} [MeasurableSpace X] :
    Measurable fun p : X × Measure X ↦ p.2 + Measure.dirac p.1 :=
  measurable_add_measure.comp (measurable_snd.prodMk (Measure.measurable_dirac.comp measurable_fst))

/-! ### Mecke and Campbell theorems for `IsPoissonRandomMeasure` -/

private abbrev finInd {X : Type*} [MeasurableSpace X] (B : Set X) (f : Measure X → ℝ≥0∞) :
    Measure X → ℝ≥0∞ := ({μ : Measure X | μ B < ∞}).indicator f

private theorem mAdd {α X : Type*} [MeasurableSpace α] [MeasurableSpace X] {f₁ f₂ : α → Measure X}
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) : Measurable fun a ↦ f₁ a + f₂ a :=
  measurable_add_measure.comp (h₁.prodMk h₂)

private theorem measurable_finInd_lintegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : Set X} (hB : MeasurableSet B) {h : X × Y → ℝ≥0∞} (hh : Measurable h) :
    Measurable fun p : Measure X × Y ↦ finInd B (fun μ ↦ ∫⁻ x in B, h (x, p.2) ∂μ) p.1 := by
  let S : ℕ → Set (Measure X × Y) := fun k ↦ {p | (k : ℝ≥0∞) ≤ p.1 B ∧ p.1 B < (k : ℝ≥0∞) + 1}
  let κk : ℕ → Kernel (Measure X × Y) X := fun k ↦
    { toFun := fun p ↦ if p ∈ S k then p.1.restrict B else 0
      measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
        rw [show (fun p : Measure X × Y ↦ (if p ∈ S k then p.1.restrict B else 0) s) =
            (S k).indicator (fun p ↦ p.1 (s ∩ B)) from funext fun p ↦ by
          split_ifs with hp
          · rw [indicator_of_mem hp, Measure.restrict_apply hs]
          · rw [indicator_of_notMem hp]; rfl]
        exact ((Measure.measurable_coe (hs.inter hB)).comp measurable_fst).indicator <|
          (((Measure.measurable_coe hB).comp measurable_fst) measurableSet_Ici).inter
            (((Measure.measurable_coe hB).comp measurable_fst) measurableSet_Iio) }
  have : ∀ k, IsFiniteKernel (κk k) := fun k ↦
    ⟨(k : ℝ≥0∞) + 1, ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top k, ENNReal.one_lt_top⟩,
      fun p ↦ by
        change (if p ∈ S k then p.1.restrict B else 0) univ ≤ _
        split_ifs with hp
        · simpa [Measure.restrict_apply_univ] using hp.2.le
        · simp⟩
  have hκ : ∀ p : Measure X × Y, Kernel.sum κk p = if p.1 B < ∞ then p.1.restrict B else 0 := by
    intro p; ext s hs; rw [Kernel.sum_apply, Measure.sum_apply _ hs]
    by_cases hlt : p.1 B < ∞
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      let k₀ : ℕ := ⌊(p.1 B).toReal⌋₊
      have hk₀ : p ∈ S k₀ := by
        change (k₀ : ℝ≥0∞) ≤ p.1 B ∧ p.1 B < (k₀ : ℝ≥0∞) + 1
        rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (Nat.cast_nonneg k₀) zero_le_one]
        exact ⟨ENNReal.ofReal_le_ofReal (Nat.floor_le ENNReal.toReal_nonneg),
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (Nat.lt_floor_add_one _)⟩
      rw [tsum_eq_single k₀]
      · dsimp [κk]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk₀ h]
      · intro k hne; dsimp [κk]; rw [ite_eq_right_iff.mpr ?_]; · rfl
        rintro ⟨h1, h2⟩
        have : k < k₀ + 1 := by exact_mod_cast lt_of_le_of_lt h1 hk₀.2
        have : k₀ < k + 1 := by exact_mod_cast lt_of_le_of_lt hk₀.1 h2
        omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]; simp [κk, S, top_unique (not_lt.mp hlt)]
  convert Measurable.lintegral_kernel_prod_left' (κ := Kernel.sum κk)
    (hh.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) using 1
  ext ⟨μ, y⟩; by_cases hμ : μ B < ∞ <;> simp [finInd, hκ (μ, y), hμ]

private theorem measurable_finInd_univ {X : Type*} [MeasurableSpace X] {g : X × Measure X → ℝ≥0∞}
    (hg : Measurable g) :
    Measurable fun μ : Measure X ↦ finInd univ (fun ν ↦ ∫⁻ x, g (x, μ) ∂ν) μ := by
  simpa only [Function.comp_def, id_eq, Measure.restrict_univ] using
    (measurable_finInd_lintegral MeasurableSet.univ hg).comp (measurable_id.prodMk measurable_id)

private theorem lintegral_prefix_sum {X : Type*} [MeasurableSpace X] (Q : Measure X)
    [IsProbabilityMeasure Q] (n : ℕ) {F : Measure X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x : ℕ → X, F (∑ i ∈ Finset.range n, Measure.dirac (x i))
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q) =
      ∫⁻ x : Fin n → X, F (∑ i : Fin n, Measure.dirac (x i)) ∂Measure.pi (fun _ ↦ Q) := by
  have hmi : Measurable fun x : Fin n → X ↦ F (∑ i : Fin n, Measure.dirac (x i)) :=
    hF.comp <| Finset.measurable_sum _ fun i _ ↦
      Measure.measurable_dirac.comp (measurable_pi_apply i)
  rw [← show (Measure.infinitePi (fun _ : ℕ ↦ Q)).map (fun x : ℕ → X ↦ fun i : Fin n ↦ x i) =
      Measure.pi (fun _ : Fin n ↦ Q) from
      TauCeti.MeasureTheory.map_prefixProj_infinitePi_const ⟨Q, inferInstance⟩ n,
    lintegral_map hmi (Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ))]
  exact lintegral_congr fun x ↦ by rw [Fin.sum_univ_eq_sum_range (fun i ↦ Measure.dirac (x i)) n]

private theorem lintegral_mecke_finitePoissonLaw {X : Type*} [MeasurableSpace X] (r : ℝ≥0)
    (Q : Measure X) [IsProbabilityMeasure Q] {g : X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ μ, ∫⁻ x, g (x, μ) ∂μ ∂TauCeti.Probability.finitePoissonLaw r Q =
      (r : ℝ≥0∞) * ∫⁻ x, ∫⁻ μ, g (x, μ + Measure.dirac x)
        ∂TauCeti.Probability.finitePoissonLaw r Q ∂Q := by
  let F : Measure X → ℝ≥0∞ := fun μ ↦ finInd univ (fun ν ↦ ∫⁻ x, g (x, μ) ∂ν) μ
  have hFm : Measurable F := measurable_finInd_univ hg
  rw [lintegral_congr_ae ((TauCeti.Probability.ae_isFiniteMeasure_finitePoissonLaw r Q).mono
      fun μ hμ ↦ (indicator_of_mem (show μ ∈ {ν : Measure X | ν univ < ∞} from
        hμ.measure_univ_lt_top) (fun ν ↦ ∫⁻ x, g (x, μ) ∂ν)).symm),
    TauCeti.Probability.lintegral_finitePoissonLaw r Q hFm]
  simp_rw [lintegral_prefix_sum Q _ hFm]
  have hFsum : ∀ (n : ℕ) (x : Fin n → X), F (∑ i, Measure.dirac (x i)) =
      ∫⁻ y, g (y, ∑ i, Measure.dirac (x i)) ∂(∑ i, Measure.dirac (x i)) := fun _ x ↦
    indicator_of_mem (show (∑ i, Measure.dirac (x i)) univ < ∞ by simp) _
  simp_rw [hFsum, Measure.lintegral_finsetSum_dirac_poissonMeasure_pi Q r hg]
  congr 1; refine lintegral_congr fun y ↦ ?_
  have hgy : Measurable fun μ : Measure X ↦ g (y, μ + Measure.dirac y) :=
    hg.comp (measurable_const.prodMk (mAdd measurable_id measurable_const))
  rw [TauCeti.Probability.lintegral_finitePoissonLaw r Q hgy]
  simp_rw [lintegral_prefix_sum Q _ hgy, add_comm (Measure.dirac y)]

private theorem lintegral_mecke_finitePoissonLawOf {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {g : X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ν, ∫⁻ x, g (x, ν) ∂ν ∂μ.finitePoissonLawOf =
      ∫⁻ x, ∫⁻ ν, g (x, ν + Measure.dirac x) ∂μ.finitePoissonLawOf ∂μ := by
  by_cases hμ : μ = 0
  · subst hμ; rw [Measure.finitePoissonLawOf_zero, lintegral_zero_measure]
    have hae0 : ∀ᵐ ν ∂Measure.dirac (0 : Measure X), ν univ < ∞ := by
      rw [ae_iff, Measure.dirac_apply' _ (show MeasurableSet {ν : Measure X | ¬ ν univ < ∞} from
        ((Measure.measurable_coe MeasurableSet.univ) measurableSet_Iio).compl)]; simp
    rw [lintegral_congr_ae (hae0.mono fun ν hν ↦ (indicator_of_mem (show ν ∈
        {κ : Measure X | κ univ < ∞} from hν) (fun κ ↦ ∫⁻ x, g (x, ν) ∂κ)).symm),
      lintegral_dirac' 0 (measurable_finInd_univ hg)]; simp [finInd]
  · have hpos : μ univ ≠ 0 := fun h0 ↦ hμ (Measure.measure_univ_eq_zero.mp h0)
    have htop : μ univ ≠ ∞ := measure_ne_top μ univ
    have : IsProbabilityMeasure ((μ univ)⁻¹ • μ) := ⟨by simp [ENNReal.inv_mul_cancel hpos htop]⟩
    rw [Measure.finitePoissonLawOf_def, lintegral_mecke_finitePoissonLaw (μ univ).toNNReal _ hg,
      ← smul_eq_mul, ← lintegral_smul_measure, smul_smul, ENNReal.coe_toNNReal htop,
      ENNReal.mul_inv_cancel hpos htop, one_smul]

private theorem exists_measurable_lintegral_self {X : Type*} [MeasurableSpace X] (Λ : Measure X)
    [SigmaFinite Λ] {g : X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∃ F : Measure X → ℝ≥0∞, Measurable F ∧
      ∀ μ : Measure X, (∀ k, μ (disjointed (spanningSets Λ) k) < ∞) → F μ = ∫⁻ x, g (x, μ) ∂μ := by
  let B := disjointed (spanningSets Λ)
  have hBm : ∀ k, MeasurableSet (B k) := MeasurableSet.disjointed (measurableSet_spanningSets Λ)
  refine ⟨fun μ ↦ ∑' k, finInd (B k) (fun ν ↦ ∫⁻ x in B k, g (x, μ) ∂ν) μ, ?_, fun μ hμ ↦ ?_⟩
  · rw [show (fun μ : Measure X ↦ ∑' k, finInd (B k) (fun ν ↦ ∫⁻ x in B k, g (x, μ) ∂ν) μ) =
        fun μ ↦ ⨆ N : ℕ, ∑ k ∈ Finset.range N, finInd (B k) (fun ν ↦ ∫⁻ x in B k, g (x, μ) ∂ν) μ
      from funext fun _ ↦ ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun _ ↦ Finset.measurable_sum _ fun k _ ↦
      (measurable_finInd_lintegral (hBm k) hg).comp (measurable_id.prodMk measurable_id)
  · simp_rw [show ∀ k, finInd (B k) (fun ν ↦ ∫⁻ x in B k, g (x, μ) ∂ν) μ =
        ∫⁻ x in B k, g (x, μ) ∂μ from fun k ↦ indicator_of_mem (hμ k) _]
    rw [← lintegral_iUnion hBm (disjoint_disjointed _), iUnion_disjointed, iUnion_spanningSets,
      Measure.restrict_univ]

private theorem ae_lt_top_disj {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
    {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) :
    ∀ᵐ ω ∂P, ∀ k, N ω (disjointed (spanningSets Λ) k) < ∞ :=
  ae_all_iff.mpr fun k ↦ h.ae_lt_top (MeasurableSet.disjointed (measurableSet_spanningSets Λ) k)
    (lt_of_le_of_lt (measure_mono (disjointed_subset _ _)) (measure_spanningSets_lt_top Λ k))

private theorem lintegral_mecke_poissonLaw {X : Type*} [MeasurableSpace X] (Λ : Measure X)
    [SigmaFinite Λ] {g : X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ μ, ∫⁻ x, g (x, μ) ∂μ ∂Λ.poissonLaw =
      ∫⁻ x, ∫⁻ μ, g (x, μ + Measure.dirac x) ∂Λ.poissonLaw ∂Λ := by
  obtain ⟨F, hFm, hFeq⟩ := exists_measurable_lintegral_self Λ hg
  have hlaw : (fun μ ↦ ∫⁻ x, g (x, μ) ∂μ) =ᵐ[Λ.poissonLaw] F :=
    (ae_lt_top_disj (Measure.isPoissonRandomMeasure_poissonLaw Λ)).mono fun μ h ↦ (hFeq μ h).symm
  let ν : ℕ → Measure (Measure X) := fun n ↦ (Λ.poissonPiece n).finitePoissonLawOf
  let Ppi : Measure (ℕ → Measure X) := Measure.infinitePi ν
  have hpi : (fun ξ ↦ ∫⁻ x, g (x, Measure.sum ξ) ∂Measure.sum ξ) =ᵐ[Ppi]
      fun ξ ↦ F (Measure.sum ξ) := by
    rw [Measure.poissonLaw_def Λ] at hlaw
    exact ae_of_ae_map Measure.measurable_sum.aemeasurable hlaw
  rw [lintegral_congr_ae hlaw, Measure.lintegral_poissonLaw Λ hFm, lintegral_congr_ae hpi.symm]
  simp_rw [lintegral_sum_measure]
  have hfin : ∀ n, ∀ᵐ μ₁ ∂ν n, IsFiniteMeasure μ₁ := fun n ↦ by
    rw [show ν n = (Λ.poissonPiece n).finitePoissonLawOf from rfl, Measure.finitePoissonLawOf_def]
    exact TauCeti.Probability.ae_isFiniteMeasure_finitePoissonLaw _ _
  have hcoord : ∀ n, ∀ᵐ ξ ∂Ppi, IsFiniteMeasure (ξ n) := fun n ↦ by
    have hf := hfin n; rw [← Measure.infinitePi_map_eval ν n] at hf
    exact ae_of_ae_map (measurable_pi_apply n).aemeasurable hf
  rw [lintegral_tsum fun n ↦ (show Measurable fun ξ : ℕ → Measure X ↦
      finInd univ (fun μ ↦ ∫⁻ x, g (x, Measure.sum ξ) ∂μ) (ξ n) by
        simpa only [Function.comp_def, Measure.restrict_univ] using
          (measurable_finInd_lintegral MeasurableSet.univ hg).comp
            ((measurable_pi_apply n).prodMk Measure.measurable_sum)).aemeasurable.congr
      ((hcoord n).mono fun ξ hξ ↦ by simp [finInd, hξ.measure_univ_lt_top])]
  have hterm : ∀ n : ℕ, (∫⁻ ξ, ∫⁻ x, g (x, Measure.sum ξ) ∂ξ n ∂Ppi) =
      ∫⁻ x, ∫⁻ μ, g (x, μ + Measure.dirac x) ∂Λ.poissonLaw ∂Λ.poissonPiece n := fun n ↦ by
    let S : Set ℕ := {n}; let T : Set ℕ := Sᶜ
    let rest : (ℕ → Measure X) → Measure X := fun ξ ↦ Measure.sum (T.domRestrict ξ)
    let Prest : Measure (Measure X) := (Measure.infinitePi fun i : T ↦ ν i).map Measure.sum
    have hmdT : Measurable (T.domRestrict : (ℕ → Measure X) → ∀ i : T, Measure X) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.1
    have hmr : Measurable rest := Measure.measurable_sum.comp hmdT
    have hpair : Ppi.map (fun ξ ↦ (ξ n, rest ξ)) = (ν n).prod Prest := by
      have hf : Measurable (fun a : ∀ i : S, Measure X ↦ a ⟨n, rfl⟩) :=
        measurable_pi_apply (⟨n, rfl⟩ : S)
      have hmdS : Measurable (S.domRestrict : (ℕ → Measure X) → ∀ i : S, Measure X) :=
        Measurable.of_eval fun i ↦ measurable_pi_apply i.1
      rw [show (fun ξ : ℕ → Measure X ↦ (ξ n, rest ξ)) =
          Prod.map (fun a : ∀ i : S, Measure X ↦ a ⟨n, rfl⟩) Measure.sum ∘
            (fun ξ ↦ (S.domRestrict ξ, T.domRestrict ξ)) from rfl,
        ← Measure.map_map (hf.prodMap Measure.measurable_sum) (hmdS.prodMk hmdT),
        TauCeti.Probability.infinitePi_map_pair_domRestrict ν (disjoint_compl_right (a := S)),
        ← Measure.map_prod_map _ _ hf Measure.measurable_sum,
        Measure.infinitePi_map_eval (fun i : S ↦ ν i) ⟨n, rfl⟩]
    have hsplit : ∀ ξ : ℕ → Measure X, Measure.sum ξ = ξ n + rest ξ := fun ξ ↦ by
      ext s hs; rw [Measure.sum_apply _ hs, add_apply, Measure.sum_apply _ hs,
        tsum_eq_add_tsum_ite n]; congr 1
      rw [show (∑' k : T, T.domRestrict ξ k s) = ∑' k : T, ξ k.1 s from rfl,
        tsum_subtype T (fun k : ℕ ↦ ξ k s)]
      exact tsum_congr fun k ↦ by by_cases hkn : k = n <;> simp [T, S, hkn]
    let H : Measure X × Measure X → ℝ≥0∞ :=
      fun p ↦ finInd univ (fun μ ↦ ∫⁻ x, g (x, p.1 + p.2) ∂μ) p.1
    have hHm : Measurable H := by
      simpa only [H, Function.comp_def, id_eq, Measure.restrict_univ] using
        (measurable_finInd_lintegral MeasurableSet.univ
          (hg.comp (measurable_fst.prodMk (measurable_add_measure.comp measurable_snd)))).comp
          (measurable_fst.prodMk measurable_id)
    have : IsProbabilityMeasure Prest := ⟨by
      rw [Measure.map_apply Measure.measurable_sum MeasurableSet.univ, preimage_univ, measure_univ]⟩
    calc
      ∫⁻ ξ, ∫⁻ x, g (x, Measure.sum ξ) ∂ξ n ∂Ppi = ∫⁻ ξ, H (ξ n, rest ξ) ∂Ppi :=
        lintegral_congr_ae ((hcoord n).mono fun ξ hξ ↦ by
          simp [H, finInd, hsplit ξ, hξ.measure_univ_lt_top])
      _ = ∫⁻ μ₂, ∫⁻ μ₁, ∫⁻ x, g (x, μ₁ + μ₂) ∂μ₁ ∂ν n ∂Prest := by
        rw [← lintegral_map hHm ((measurable_pi_apply n).prodMk hmr), hpair,
          lintegral_prod_symm _ hHm.aemeasurable]
        exact lintegral_congr fun _ ↦ lintegral_congr_ae
          ((hfin n).mono fun μ₁ hμ₁ ↦ by simp [H, finInd, hμ₁.measure_univ_lt_top])
      _ = ∫⁻ μ₂, ∫⁻ x, ∫⁻ μ₁, g (x, (μ₁ + Measure.dirac x) + μ₂) ∂ν n ∂Λ.poissonPiece n ∂Prest :=
        lintegral_congr fun _ ↦ lintegral_mecke_finitePoissonLawOf (Λ.poissonPiece n)
          (hg.comp (measurable_fst.prodMk (mAdd measurable_snd measurable_const)))
      _ = ∫⁻ x, ∫⁻ μ₂, ∫⁻ μ₁, g (x, (μ₁ + μ₂) + Measure.dirac x) ∂ν n ∂Prest ∂Λ.poissonPiece n := by
        rw [lintegral_lintegral_swap (Measurable.lintegral_prod_right' <| hg.comp <|
          (measurable_snd.comp measurable_fst).prodMk <| mAdd (mAdd measurable_snd
            (Measure.measurable_dirac.comp (measurable_snd.comp measurable_fst)))
            (measurable_fst.comp measurable_fst)).aemeasurable]
        exact lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ by
          rw [add_right_comm]
      _ = ∫⁻ x, ∫⁻ μ, g (x, μ + Measure.dirac x) ∂Λ.poissonLaw ∂Λ.poissonPiece n :=
        lintegral_congr fun x ↦ by
          have hmx : Measurable fun p : Measure X × Measure X ↦
              g (x, (p.1 + p.2) + Measure.dirac x) :=
            hg.comp (measurable_const.prodMk (mAdd measurable_add_measure measurable_const))
          have hmx1 : Measurable fun μ : Measure X ↦ g (x, μ + Measure.dirac x) :=
            hg.comp (measurable_const.prodMk (mAdd measurable_id measurable_const))
          rw [← lintegral_prod_symm _ hmx.aemeasurable, ← hpair,
            lintegral_map hmx ((measurable_pi_apply n).prodMk hmr),
            show (∫⁻ a, g (x, (a n, rest a).1 + (a n, rest a).2 + Measure.dirac x) ∂Ppi) =
              ∫⁻ ξ, g (x, Measure.sum ξ + Measure.dirac x) ∂Ppi from
                lintegral_congr fun ξ ↦ by simp [hsplit ξ], ← Measure.lintegral_poissonLaw Λ hmx1]
  simp_rw [hterm]; rw [← lintegral_sum_measure, Measure.sum_poissonPiece]

/-- The Mecke equation for a Poisson random measure with `σ`-finite intensity `Λ`. -/
theorem lintegral_mecke_of_isPoissonRandomMeasure {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {g : X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, ∫⁻ x, g (x, N ω) ∂N ω ∂P = ∫⁻ x, ∫⁻ ω, g (x, N ω + Measure.dirac x) ∂P ∂Λ := by
  obtain ⟨F, hFm, hFeq⟩ := exists_measurable_lintegral_self Λ hg
  have hlaw : P.map N = Λ.poissonLaw := h.hasLaw_poissonLaw.map_eq
  rw [lintegral_congr_ae ((ae_lt_top_disj h).mono fun ω hω ↦ (hFeq (N ω) hω).symm),
    ← lintegral_map hFm h.measurable, hlaw,
    lintegral_congr_ae ((ae_lt_top_disj (Measure.isPoissonRandomMeasure_poissonLaw Λ)).mono
      fun μ hμ ↦ hFeq μ hμ), lintegral_mecke_poissonLaw Λ hg]
  refine lintegral_congr fun x ↦ ?_
  have hmx : Measurable fun μ : Measure X ↦ g (x, μ + Measure.dirac x) :=
    hg.comp (measurable_const.prodMk (mAdd measurable_id measurable_const))
  rw [← hlaw, lintegral_map hmx h.measurable]

/-- Campbell's formula for a Poisson random measure with `σ`-finite intensity `Λ`. -/
theorem lintegral_lintegral_of_isPoissonRandomMeasure {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f x ∂N ω ∂P = ∫⁻ x, f x ∂Λ := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  simpa using lintegral_mecke_of_isPoissonRandomMeasure h
    (g := fun p : X × Measure X ↦ f p.1) (hf.comp measurable_fst)

/-! ### Voronoi cell support characterizations -/

/-- A point `y` lies in the Voronoi cell of `x` with respect to the topological support of `μ`
if and only if `μ` assigns measure zero to the open ball `Metric.ball y (dist y x)`. -/
theorem mem_voronoiCell_support_iff {X : Type*} [PseudoMetricSpace X]
    [HereditarilyLindelofSpace X] [MeasurableSpace X] (μ : Measure X) (x y : X) :
    y ∈ Metric.voronoiCell μ.support x ↔ μ (Metric.ball y (dist y x)) = 0 := by
  rw [Metric.mem_voronoiCell_iff_disjoint_ball]
  refine ⟨fun hdisj ↦ ?_, fun hzero ↦ Set.disjoint_left.mpr fun z hz hball ↦
    (Measure.notMem_support_iff.mpr <| eventually_smallSets.mpr ⟨Metric.ball y (dist y x),
      Metric.isOpen_ball.mem_nhds hball, fun _ ht ↦ measure_mono_null ht hzero⟩) hz⟩
  have hcov : ∀ z : Metric.ball y (dist y x), ∃ U : Set X, IsOpen U ∧ z.1 ∈ U ∧ μ U = 0 := by
    rintro ⟨z, hz⟩
    obtain ⟨U, hU, h0⟩ := eventually_smallSets.mp
      (Measure.notMem_support_iff.mp (Set.disjoint_right.mp hdisj hz))
    obtain ⟨V, hVU, hVo, hzV⟩ := mem_nhds_iff.mp hU; exact ⟨V, hVo, hzV, h0 V hVU⟩
  choose U hUo hzU hU0 using hcov
  obtain ⟨t, htc, hteq⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
  exact measure_mono_null ((show Metric.ball y (dist y x) ⊆ ⋃ z, U z from
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩).trans hteq.symm.subset)
    ((measure_biUnion_null_iff htc).mpr fun z _ ↦ hU0 z)

/-- Adding a Dirac mass at the seed `x` does not affect the ball-emptiness characterization of the
Voronoi cell of `x`. -/
theorem mem_voronoiCell_support_add_dirac_self_iff {X : Type*} [PseudoMetricSpace X]
    [HereditarilyLindelofSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (x y : X) :
    y ∈ Metric.voronoiCell (μ + Measure.dirac x).support x ↔
      μ (Metric.ball y (dist y x)) = 0 := by
  rw [mem_voronoiCell_support_iff, add_apply,
    Measure.dirac_apply' x Metric.isOpen_ball.measurableSet]
  simp [show x ∉ Metric.ball y (dist y x) by simp [Metric.mem_ball, dist_comm]]

/-! ### Planar polar-radial integration bridge -/

/-- Polar-radial Lebesgue integral formula for radial measurable functions on `ℝ²`. -/
theorem lintegral_radial_fin_two {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 2), g ‖x‖ =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g r := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have he : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hfm : Measurable fun p : ℝ × ℝ ↦ g (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) :=
    hg.comp (Real.continuous_sqrt.measurable.comp
      ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)))
  rw [show ∫⁻ x : EuclideanSpace ℝ (Fin 2), g ‖x‖ =
      ∫⁻ p : ℝ × ℝ, g (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) from by
      rw [← he.map_eq, lintegral_map hfm e.measurable]
      exact lintegral_congr fun x ↦ by
        rw [EuclideanSpace.norm_eq]; simp [e, Fin.sum_univ_two, sq_abs],
    ← lintegral_comp_polarCoord_symm, polarCoord_target,
    setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ by
      rw [smul_eq_mul, polarCoord_symm_apply,
        show (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 by
          nlinarith [Real.sin_sq_add_cos_sq p.2], Real.sqrt_sq (le_of_lt hp.1)],
    Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
    lintegral_prod (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * g p.1)
      ((ENNReal.measurable_ofReal.comp measurable_fst).mul (hg.comp measurable_fst)).aemeasurable,
    ← lintegral_const_mul (f := fun r ↦ ENNReal.ofReal r * g r) _
      (ENNReal.measurable_ofReal.mul hg)]
  refine lintegral_congr fun r ↦ ?_
  dsimp only; rw [setLIntegral_const, Real.volume_Ioo, mul_comm]; ring_nf

/-! ### Typical planar Poisson–Voronoi cell area -/

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private theorem measurableSet_voronoiCell_add_dirac {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → Measure R2} (hN : Measurable N) (x : R2) :
    MeasurableSet {p : Ω × R2 | p.2 ∈ Metric.voronoiCell (N p.1 + Measure.dirac x).support x} := by
  let d := TopologicalSpace.denseSeq R2; let q : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ)⁻¹
  rw [show {p : Ω × R2 | p.2 ∈ Metric.voronoiCell (N p.1 + Measure.dirac x).support x} =
      ⋂ (n : ℕ) (m : ℕ), ({p : Ω × R2 | dist p.2 (d n) + q m < dist p.2 x}ᶜ ∪
        {p : Ω × R2 | N p.1 (Metric.ball (d n) (q m)) = 0}) from by
    ext ⟨ω, y⟩
    simp only [mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq, ← imp_iff_not_or,
      mem_voronoiCell_support_add_dirac_self_iff]
    refine ⟨fun h0 n m hlt ↦ measure_mono_null (fun z hz ↦ by
      rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z (d n) y, dist_comm (d n) y]) h0,
      fun hall ↦ measure_mono_null (t := ⋃ (n : ℕ) (m : ℕ) (_ : dist y (d n) + q m < dist y x),
        Metric.ball (d n) (q m)) (fun z hz ↦ by
          rw [Metric.mem_ball] at hz
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < (dist y x - dist z y) / 3 by linarith)
          have hqm : q m < (dist y x - dist z y) / 3 := by simpa [q, one_div] using hm
          obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq _).exists_dist_lt z
            (by positivity : 0 < q m)
          exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨m, mem_iUnion.mpr
            ⟨by linarith [dist_triangle y z (d n), dist_comm y z, dist_comm z (d n)],
             by simpa [Metric.mem_ball, dist_comm] using hn⟩⟩⟩)
        (measure_iUnion_null_iff.mpr fun n ↦ measure_iUnion_null_iff.mpr fun m ↦
          measure_iUnion_null_iff.mpr fun hlt ↦ hall n m hlt)⟩]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun m ↦ (MeasurableSet.compl <|
    measurableSet_lt
      (((continuous_id.dist continuous_const).measurable.comp measurable_snd).add measurable_const)
      ((continuous_id.dist continuous_const).measurable.comp measurable_snd)).union
    ((((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp hN).comp measurable_fst)
      (measurableSet_singleton 0))

private theorem lintegral_radial_gaussian {c : ℝ} (hc : 0 < c) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (Real.exp (-c * r ^ 2)) =
      ENNReal.ofReal ((2 * c)⁻¹) := by
  let F : ℝ → ℝ := fun r ↦ -(2 * c)⁻¹ * Real.exp (-c * r ^ 2)
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt F (r * Real.exp (-c * r ^ 2)) r := fun r _ ↦ by
    convert ((by simpa using (hasDerivAt_pow 2 r).const_mul (-c) :
      HasDerivAt (fun t : ℝ ↦ -c * t ^ 2) (-c * (2 * r)) r).exp.const_mul (-(2 * c)⁻¹)) using 1
    field_simp [hc.ne']
  have hnn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r * Real.exp (-c * r ^ 2) := fun r hr ↦
    mul_nonneg (le_of_lt hr) (Real.exp_pos _).le
  have hcont : ContinuousWithinAt F (Ici 0) 0 := (by fun_prop : Continuous F).continuousWithinAt
  have htend : Tendsto F atTop (𝓝 0) := by
    simpa [F, neg_mul] using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hc))).const_mul (-(2 * c)⁻¹)
  rw [← (by simpa [F] using integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn htend :
      ∫ r in Ioi (0 : ℝ), r * Real.exp (-c * r ^ 2) = (2 * c)⁻¹),
    ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn htend)
      (ae_restrict_of_forall_mem measurableSet_Ioi hnn)]
  exact setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ (ENNReal.ofReal_mul (le_of_lt hr)).symm

/-- The expected area of the typical Voronoi cell of a homogeneous planar Poisson point process of
positive intensity `rate` equals `rate⁻¹`. -/
theorem integral_volumeReal_voronoiCell_support_add_dirac_fin_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (hrate : 0 < rate) (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, volume.real (Metric.voronoiCell (N ω + Measure.dirac x).support x) ∂P =
      ((rate : ℝ))⁻¹ := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let C : Ω → Set R2 := fun ω ↦ Metric.voronoiCell (N ω + Measure.dirac x).support x
  let S : Set (Ω × R2) := {p | p.2 ∈ C p.1}
  let g : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (Real.exp (-(rate : ℝ) * Real.pi * r ^ 2))
  have hS : MeasurableSet S := measurableSet_voronoiCell_add_dirac hN.measurable x
  have hr : (0 : ℝ) < (rate : ℝ) := NNReal.coe_pos.mpr hrate
  have hvol : ∀ ω, volume (C ω) = ∫⁻ y, S.indicator 1 (ω, y) ∂volume := fun ω ↦ by
    rw [show (fun y ↦ S.indicator (1 : Ω × R2 → ℝ≥0∞) (ω, y)) = (C ω).indicator 1 from
      funext fun _ ↦ by simp only [S, indicator, mem_ofPred_eq, Pi.one_apply],
      lintegral_indicator_one (Metric.isClosed_voronoiCell _ _).measurableSet]
  have hlint : ∫⁻ ω, volume (C ω) ∂P = ENNReal.ofReal ((rate : ℝ)⁻¹) := by
    simp_rw [hvol]
    rw [lintegral_lintegral_swap (f := fun ω y ↦ S.indicator (1 : Ω × R2 → ℝ≥0∞) (ω, y))
      (measurable_const.indicator hS).aemeasurable]
    have h2 : ∀ y : R2, ∫⁻ ω, S.indicator (1 : Ω × R2 → ℝ≥0∞) (ω, y) ∂P = g (dist y x) := fun y ↦ by
      have hmy : MeasurableSet {ω | N ω (Metric.ball y (dist y x)) = 0} :=
        ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp hN.measurable)
          (measurableSet_singleton 0)
      have hball : volume (Metric.ball y (dist y x)) = ENNReal.ofReal (Real.pi * dist y x ^ 2) := by
        rw [EuclideanSpace.volume_ball, Fintype.card_fin, show ((2 : ℕ) : ℝ) = 2 by norm_num,
          show (Real.sqrt Real.pi) ^ 2 / Real.Gamma ((2 : ℝ) / 2 + 1) = Real.pi by
            rw [Real.sq_sqrt Real.pi_pos.le, show (2 : ℝ) / 2 + 1 = (1 : ℕ) + 1 by norm_num,
              Real.Gamma_nat_eq_factorial]; simp,
          ← ENNReal.ofReal_pow dist_nonneg, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
      rw [show (fun ω ↦ S.indicator (1 : Ω × R2 → ℝ≥0∞) (ω, y)) =
          {ω | N ω (Metric.ball y (dist y x)) = 0}.indicator 1 from funext fun ω ↦ by
            simp only [indicator, mem_ofPred_eq, Pi.one_apply, S, C,
              mem_voronoiCell_support_add_dirac_self_iff],
        lintegral_indicator_one hmy, voidProb_eq_expNeg hN Metric.isOpen_ball.measurableSet,
        smul_apply, smul_eq_mul, hball, show (rate : ℝ≥0∞) = ENNReal.ofReal (rate : ℝ) from
          ENNReal.ofReal_coe_nnreal.symm, ← ENNReal.ofReal_mul (NNReal.coe_nonneg rate),
        ENNReal.ofReal_eq_coe_nnreal (by positivity : 0 ≤ (rate : ℝ) * (Real.pi * dist y x ^ 2)),
        ENNReal.expNeg_coe]
      change ENNReal.ofReal (Real.exp (-((rate : ℝ) * (Real.pi * dist y x ^ 2)))) = g (dist y x)
      dsimp [g]; congr 1; ring_nf
    simp_rw [h2]
    rw [show (∫⁻ y : R2, g (dist y x)) = ∫⁻ z : R2, g ‖z‖ from by
        rw [← lintegral_add_right_eq_self (fun y : R2 ↦ g (dist y x)) x]
        exact lintegral_congr fun _ ↦ by simp [dist_eq_norm],
      lintegral_radial_fin_two (by fun_prop : Measurable g),
      show ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g r =
        ENNReal.ofReal ((2 * ((rate : ℝ) * Real.pi))⁻¹) by
          simpa [g, neg_mul] using lintegral_radial_gaussian (mul_pos hr Real.pi_pos),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [Real.pi_ne_zero, hr.ne']
  have hmv : Measurable fun ω ↦ volume (C ω) := by
    simp_rw [hvol]; exact Measurable.lintegral_prod_right' (measurable_const.indicator hS)
  simp_rw [Measure.real_def]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    hmv.ennreal_toReal.aestronglyMeasurable,
    lintegral_congr_ae ((ae_lt_top hmv (by rw [hlint]; exact ENNReal.ofReal_ne_top)).mono
      fun _ hω ↦ ENNReal.ofReal_toReal hω.ne), hlint, ENNReal.toReal_ofReal (by positivity)]

end Papers.arxiv_2012_03181
end
end
