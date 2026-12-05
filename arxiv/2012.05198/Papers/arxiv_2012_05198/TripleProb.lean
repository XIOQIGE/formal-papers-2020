module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Vuksanovic, A. J. Hildebrand, "On
   cyclic and nontransitive probabilities", arXiv:2012.05198v3, https://arxiv.org/abs/2012.05198v3,
   DOI: https://doi.org/10.2140/involve.2021.14.327. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_05198.Defs
public import Papers.arxiv_2012_05198.Auxiliary

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Exact Cyclic and Nontransitive Probabilities for Triples (Theorem 1)

Exact volume computation for the regions $C_3$ and $C_3^*$ of cyclic and nontransitive triples
in $[0, 1]^3$, establishing Theorem 1 of Vuksanovic and Hildebrand (`arXiv:2012.05198v3`).

## Main declarations

* `volume_cyclicSet_three`, `volume_nontransitiveSet_three`: volume identities relating
  `cyclicSet 3`, `nontransitiveSet 3` to `cyclicTripleSet`, `nontransitiveTripleSet`.
* `measurableSet_cyclicTripleSet`, `measurableSet_nontransitiveTripleSet`,
  `measurableSet_cyclicTriplePartI`, `measurableSet_cyclicTriplePartII`,
  `measurableSet_orderedCyclicTripleSet`: measurability of the triple regions.
* `measurePreserving_swapYZTriple`, `measurePreserving_swapXYTriple`,
  `measurePreserving_rotateTriple`, `measurePreserving_rotateTriple'`,
  `measurePreserving_reverseTriple`, `measurePreserving_complTriple`: measure-preserving
  coordinate symmetries and complementation on `ℝ × ℝ × ℝ`.
* `volume_plane_fst_eq`, `volume_plane_snd_eq`, `volume_plane_thd_eq`, `volume_diag_fst_snd`,
  `volume_diag_fst_thd`, `volume_diag_snd_thd`: nullity of coordinate and diagonal planes.
* `volume_real_nontransitiveTripleSet`, `volume_real_cyclicTripleSet`: symmetry decomposition
  into the fundamental domains $C_3^{(I)}$ and $C_3^{(II)}$ (Lemma 3.1).
* `mem_cyclicTriplePartI_iff_bounds`, `mem_cyclicTriplePartII_iff_bounds`: explicit inequality
  characterizations of $C_3^{(I)}$ and $C_3^{(II)}$ (Lemma 3.2).
* `volume_real_cyclicTriplePartII`, `volume_real_cyclicTriplePartI`: exact volumes of
  $C_3^{(II)}$ and $C_3^{(I)}$ (Lemmas 3.3 and 3.4).
* `cyclicProb_three`, `nontransitiveProb_three`, `cyclicProb_three_pos`,
  `nontransitiveProb_three_pos`: exact closed forms and positivity of $p_3$ and $p_3^*$
  (Theorem 1).

## Source correspondence

* Lemma 3.1 (`lem:volume3-splitup`, `eq:volumeI-splitup`, `eq:volume-splitup`):
  `volume_real_nontransitiveTripleSet`, `volume_real_cyclicTripleSet` in
  `cyclic-triples-final3.tex`.
* Lemma 3.2 (`lem:CthreeI-II-characterization`, `eq:CthreeI-characterization`,
  `eq:CthreeII-characterization`): `mem_cyclicTriplePartI_iff_bounds`,
  `mem_cyclicTriplePartII_iff_bounds`.
* Lemma 3.3 (`lem:vol-CthreeII`, `eq:vol-CthreeII`): `volume_real_cyclicTriplePartII`.
* Lemma 3.4 (`lem:vol-CthreeI`, `eq:vol-CthreeI`): `volume_real_cyclicTriplePartI`.
* Theorem 1 (`thm:main1`, `eq:vol-cyclic3tuples`, `eq:vol-nontransitive3tuples`):
  `cyclicProb_three`, `nontransitiveProb_three`.
-/

public section

namespace Papers.arxiv_2012_05198

open MeasureTheory ProbabilityTheory Set

/-! ### Equivalence with `ℝ × ℝ × ℝ`, measurability, and coordinate symmetries -/

private theorem preimage_cyclicTripleSet :
    (TauCeti.finThreeArrow (β := ℝ)) ⁻¹' cyclicTripleSet = cyclicSet 3 := by
  ext x
  simp only [mem_preimage, mem_cyclicTripleSet_iff, TauCeti.finThreeArrow_apply,
    mem_cyclicSet_iff, isCyclicTriple_iff]
  have hx : ![x 0, x 1, x 2] = x := by
    ext i
    fin_cases i <;> rfl
  rw [hx]

private theorem preimage_nontransitiveTripleSet :
    (TauCeti.finThreeArrow (β := ℝ)) ⁻¹' nontransitiveTripleSet = nontransitiveSet 3 := by
  ext x
  simp only [mem_preimage, mem_nontransitiveTripleSet_iff, TauCeti.finThreeArrow_apply,
    mem_nontransitiveSet_iff, isNontransitiveTriple_iff, isNontransitiveTuple_iff,
    isCyclicTriple_iff, Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true]
  have hx : ![x 0, x 1, x 2] = x := by
    ext i
    fin_cases i <;> rfl
  rw [hx]
  rfl

private theorem measurePreserving_finThreeArrow_volume :
    MeasurePreserving (TauCeti.finThreeArrow (β := ℝ)) volume volume := by
  rw [MeasureTheory.volume_pi, Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod ℝ ℝ]
  exact TauCeti.measurePreserving_finThreeArrow (volume : Measure ℝ)

/-- The Lebesgue volume of `cyclicSet 3` equals that of `cyclicTripleSet`. -/
theorem volume_cyclicSet_three : volume (cyclicSet 3) = volume cyclicTripleSet := by
  rw [← preimage_cyclicTripleSet]
  exact measurePreserving_finThreeArrow_volume.measure_preimage_equiv cyclicTripleSet

/-- The cyclic triple probability $p_3$ equals `volume.real cyclicTripleSet`. -/
theorem cyclicProb_three_eq : cyclicProb 3 = volume.real cyclicTripleSet := by
  simp only [cyclicProb_def, Measure.real, volume_cyclicSet_three]

/-- The Lebesgue volume of `nontransitiveSet 3` equals that of `nontransitiveTripleSet`. -/
theorem volume_nontransitiveSet_three :
    volume (nontransitiveSet 3) = volume nontransitiveTripleSet := by
  rw [← preimage_nontransitiveTripleSet]
  exact measurePreserving_finThreeArrow_volume.measure_preimage_equiv nontransitiveTripleSet

/-- The nontransitive triple probability $p_3^*$ equals `volume.real nontransitiveTripleSet`. -/
theorem nontransitiveProb_three_eq : nontransitiveProb 3 = volume.real nontransitiveTripleSet := by
  simp only [nontransitiveProb_def, Measure.real, volume_nontransitiveSet_three]

private theorem cyclicTripleSet_eq_trybula :
    cyclicTripleSet =
      {p : ℝ × ℝ × ℝ | (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2.1 ∧ p.2.1 ≤ 1) ∧
        (0 ≤ p.2.2 ∧ p.2.2 ≤ 1) ∧
        min (p.1 + p.2.1 * p.2.2)
          (min (p.2.1 + p.2.2 * p.1) (p.2.2 + p.1 * p.2.1)) ≤ 1 ∧
        min ((1 - p.1) + (1 - p.2.1) * (1 - p.2.2))
          (min ((1 - p.2.1) + (1 - p.2.2) * (1 - p.1))
            ((1 - p.2.2) + (1 - p.1) * (1 - p.2.1))) ≤ 1} := by
  ext ⟨x, y, z⟩
  simp only [mem_cyclicTripleSet_iff, mem_ofPred_eq]
  constructor
  · intro h
    have hx : x ∈ Icc (0 : ℝ) 1 := by simpa using h.mem_Icc 0
    have hy : y ∈ Icc (0 : ℝ) 1 := by simpa using h.mem_Icc 1
    have hz : z ∈ Icc (0 : ℝ) 1 := by simpa using h.mem_Icc 2
    exact ⟨hx, hy, hz, (isCyclicTriple_iff_trybula hx hy hz).mp h⟩
  · rintro ⟨hx, hy, hz, h1, h2⟩
    exact (isCyclicTriple_iff_trybula hx hy hz).mpr ⟨h1, h2⟩

/-- `cyclicTripleSet` is closed, hence measurable. -/
theorem measurableSet_cyclicTripleSet : MeasurableSet cyclicTripleSet := by
  rw [cyclicTripleSet_eq_trybula]
  have hp1 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.1) := continuous_fst
  have hp2 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
  have hp3 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := continuous_snd.comp continuous_snd
  let S₁ : Set (ℝ × ℝ × ℝ) := {p | 0 ≤ p.1} ∩ {p | p.1 ≤ 1}
  let S₂ : Set (ℝ × ℝ × ℝ) := {p | 0 ≤ p.2.1} ∩ {p | p.2.1 ≤ 1}
  let S₃ : Set (ℝ × ℝ × ℝ) := {p | 0 ≤ p.2.2} ∩ {p | p.2.2 ≤ 1}
  let S₄ : Set (ℝ × ℝ × ℝ) :=
    {p | min (p.1 + p.2.1 * p.2.2) (min (p.2.1 + p.2.2 * p.1) (p.2.2 + p.1 * p.2.1)) ≤ 1}
  let S₅ : Set (ℝ × ℝ × ℝ) :=
    {p | min ((1 - p.1) + (1 - p.2.1) * (1 - p.2.2))
      (min ((1 - p.2.1) + (1 - p.2.2) * (1 - p.1))
        ((1 - p.2.2) + (1 - p.1) * (1 - p.2.1))) ≤ 1}
  have hS₁ : IsClosed S₁ :=
    (isClosed_le continuous_const hp1).inter (isClosed_le hp1 continuous_const)
  have hS₂ : IsClosed S₂ :=
    (isClosed_le continuous_const hp2).inter (isClosed_le hp2 continuous_const)
  have hS₃ : IsClosed S₃ :=
    (isClosed_le continuous_const hp3).inter (isClosed_le hp3 continuous_const)
  have hS₄ : IsClosed S₄ := isClosed_le
    (Continuous.min (hp1.add (hp2.mul hp3))
      (Continuous.min (hp2.add (hp3.mul hp1)) (hp3.add (hp1.mul hp2))))
    continuous_const
  have hS₅ : IsClosed S₅ := isClosed_le
    (Continuous.min ((continuous_const.sub hp1).add
      ((continuous_const.sub hp2).mul (continuous_const.sub hp3)))
      (Continuous.min ((continuous_const.sub hp2).add
        ((continuous_const.sub hp3).mul (continuous_const.sub hp1)))
        ((continuous_const.sub hp3).add
          ((continuous_const.sub hp1).mul (continuous_const.sub hp2)))))
    continuous_const
  have heq : {p : ℝ × ℝ × ℝ | (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2.1 ∧ p.2.1 ≤ 1) ∧
      (0 ≤ p.2.2 ∧ p.2.2 ≤ 1) ∧
      min (p.1 + p.2.1 * p.2.2)
        (min (p.2.1 + p.2.2 * p.1) (p.2.2 + p.1 * p.2.1)) ≤ 1 ∧
      min ((1 - p.1) + (1 - p.2.1) * (1 - p.2.2))
        (min ((1 - p.2.1) + (1 - p.2.2) * (1 - p.1))
          ((1 - p.2.2) + (1 - p.1) * (1 - p.2.1))) ≤ 1} =
      S₁ ∩ S₂ ∩ S₃ ∩ S₄ ∩ S₅ := by
    ext ⟨x, y, z⟩
    simp only [S₁, S₂, S₃, S₄, S₅, mem_inter_iff, mem_ofPred_eq]
    tauto
  rw [heq]
  exact ((((hS₁.inter hS₂).inter hS₃).inter hS₄).inter hS₅).measurableSet

/-- `nontransitiveTripleSet` is measurable. -/
theorem measurableSet_nontransitiveTripleSet : MeasurableSet nontransitiveTripleSet := by
  have h : nontransitiveTripleSet =
      cyclicTripleSet ∩ {p : ℝ × ℝ × ℝ | 1 / 2 < p.1} ∩
        {p : ℝ × ℝ × ℝ | 1 / 2 < p.2.1} ∩ {p : ℝ × ℝ × ℝ | 1 / 2 < p.2.2} := by
    ext ⟨x, y, z⟩
    simp only [mem_nontransitiveTripleSet_iff, isNontransitiveTriple_iff, mem_inter_iff,
      mem_cyclicTripleSet_iff, mem_ofPred_eq]
    tauto
  rw [h]
  exact (((measurableSet_cyclicTripleSet.inter
    (measurableSet_lt measurable_const measurable_fst)).inter
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd))).inter
    (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)))

/-- `cyclicTriplePartI` is measurable. -/
theorem measurableSet_cyclicTriplePartI : MeasurableSet cyclicTriplePartI := by
  have h : cyclicTriplePartI =
      cyclicTripleSet ∩ {p : ℝ × ℝ × ℝ | 1 / 2 < p.1} ∩ {p : ℝ × ℝ × ℝ | p.1 ≤ 1} ∩
        {p : ℝ × ℝ × ℝ | p.1 ≤ p.2.1} ∩ {p : ℝ × ℝ × ℝ | p.2.1 ≤ 1} ∩
        {p : ℝ × ℝ × ℝ | p.1 ≤ p.2.2} ∩ {p : ℝ × ℝ × ℝ | p.2.2 ≤ 1} := by
    ext ⟨x, y, z⟩
    simp only [mem_cyclicTriplePartI_iff, mem_inter_iff, mem_ofPred_eq]
    tauto
  rw [h]
  exact ((((((measurableSet_cyclicTripleSet.inter
    (measurableSet_lt measurable_const measurable_fst)).inter
    (measurableSet_le measurable_fst measurable_const)).inter
    (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd))).inter
    (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const)).inter
    (measurableSet_le measurable_fst (measurable_snd.comp measurable_snd))).inter
    (measurableSet_le (measurable_snd.comp measurable_snd) measurable_const))

/-- `cyclicTriplePartII` is measurable. -/
theorem measurableSet_cyclicTriplePartII : MeasurableSet cyclicTriplePartII := by
  have h : cyclicTriplePartII =
      cyclicTripleSet ∩ {p : ℝ × ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ × ℝ | p.1 < 1 / 2} ∩
        {p : ℝ × ℝ × ℝ | 1 / 2 < p.2.1} ∩ {p : ℝ × ℝ × ℝ | p.2.1 ≤ 1} ∩
        {p : ℝ × ℝ × ℝ | 1 / 2 < p.2.2} ∩ {p : ℝ × ℝ × ℝ | p.2.2 ≤ 1} := by
    ext ⟨x, y, z⟩
    simp only [mem_cyclicTriplePartII_iff, mem_inter_iff, mem_ofPred_eq]
    tauto
  rw [h]
  exact ((((((measurableSet_cyclicTripleSet.inter
    (measurableSet_le measurable_const measurable_fst)).inter
    (measurableSet_lt measurable_fst measurable_const)).inter
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd))).inter
    (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const)).inter
    (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))).inter
    (measurableSet_le (measurable_snd.comp measurable_snd) measurable_const))

/-- `orderedCyclicTripleSet` is measurable. -/
theorem measurableSet_orderedCyclicTripleSet : MeasurableSet orderedCyclicTripleSet := by
  have h : orderedCyclicTripleSet =
      cyclicTripleSet ∩ {p : ℝ × ℝ × ℝ | p.1 ≤ p.2.1} ∩
        {p : ℝ × ℝ × ℝ | p.2.1 ≤ p.2.2} := by
    ext ⟨x, y, z⟩
    simp only [mem_orderedCyclicTripleSet_iff, mem_inter_iff, mem_ofPred_eq]
    tauto
  rw [h]
  exact ((measurableSet_cyclicTripleSet.inter
    (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd))).inter
    (measurableSet_le (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)))

private theorem cyclicTripleSet_subset_unitCube :
    cyclicTripleSet ⊆ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨x, y, z⟩ h
  simp only [mem_cyclicTripleSet_iff] at h
  exact ⟨by simpa using h.mem_Icc 0,
    by simpa using h.mem_Icc 1, by simpa using h.mem_Icc 2⟩

private theorem volume_unitCube_lt_top :
    volume (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) < ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc]
  norm_num

private theorem volume_cyclicTripleSet_ne_top : volume cyclicTripleSet ≠ ⊤ :=
  ((measure_mono cyclicTripleSet_subset_unitCube).trans_lt volume_unitCube_lt_top).ne

private theorem volume_cyclicTriplePartI_ne_top : volume cyclicTriplePartI ≠ ⊤ := by
  have hsub : cyclicTriplePartI ⊆ cyclicTripleSet := fun _ hp ↦ hp.1
  exact ((measure_mono hsub).trans_lt (lt_top_iff_ne_top.mpr volume_cyclicTripleSet_ne_top)).ne

private theorem volume_cyclicTriplePartII_ne_top : volume cyclicTriplePartII ≠ ⊤ := by
  have hsub : cyclicTriplePartII ⊆ cyclicTripleSet := fun _ hp ↦ hp.1
  exact ((measure_mono hsub).trans_lt (lt_top_iff_ne_top.mpr volume_cyclicTripleSet_ne_top)).ne

/-- Swapping the second and third coordinates preserves Lebesgue measure on `ℝ × ℝ × ℝ`. -/
theorem measurePreserving_swapYZTriple :
    MeasurePreserving (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.2, p.2.1)) volume volume := by
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod ℝ ℝ]
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod Measure.measurePreserving_swap

/-- Swapping the first and second coordinates preserves Lebesgue measure on `ℝ × ℝ × ℝ`. -/
theorem measurePreserving_swapXYTriple :
    MeasurePreserving (fun p : ℝ × ℝ × ℝ ↦ (p.2.1, p.1, p.2.2)) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ).symm
      volume volume :=
    (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).symm
  have h2 : MeasurePreserving (Prod.map (Prod.swap : ℝ × ℝ → ℝ × ℝ) (id : ℝ → ℝ))
      volume volume := by
    rw [Measure.volume_eq_prod (ℝ × ℝ) ℝ, Measure.volume_eq_prod ℝ ℝ]
    exact Measure.measurePreserving_swap.prod (MeasurePreserving.id (volume : Measure ℝ))
  have h3 : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ)
      volume volume :=
    volume_preserving_prodAssoc
  have heq : (MeasurableEquiv.prodAssoc ∘ Prod.map Prod.swap id ∘
      MeasurableEquiv.prodAssoc.symm : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) =
      fun p ↦ (p.2.1, p.1, p.2.2) := by
    ext ⟨x, y, z⟩ <;> rfl
  rw [← heq]
  exact h3.comp (h2.comp h1)

/-- Cyclic rotation `(x, y, z) ↦ (y, z, x)` preserves Lebesgue measure on `ℝ × ℝ × ℝ`. -/
theorem measurePreserving_rotateTriple :
    MeasurePreserving (fun p : ℝ × ℝ × ℝ ↦ (p.2.1, p.2.2, p.1)) volume volume :=
  measurePreserving_swapYZTriple.comp measurePreserving_swapXYTriple

/-- Inverse cyclic rotation `(x, y, z) ↦ (z, x, y)` preserves Lebesgue measure on `ℝ × ℝ × ℝ`. -/
theorem measurePreserving_rotateTriple' :
    MeasurePreserving (fun p : ℝ × ℝ × ℝ ↦ (p.2.2, p.1, p.2.1)) volume volume :=
  measurePreserving_rotateTriple.comp measurePreserving_rotateTriple

/-- Reversal `(x, y, z) ↦ (z, y, x)` preserves Lebesgue measure on `ℝ × ℝ × ℝ`. -/
theorem measurePreserving_reverseTriple :
    MeasurePreserving (fun p : ℝ × ℝ × ℝ ↦ (p.2.2, p.2.1, p.1)) volume volume :=
  measurePreserving_swapYZTriple.comp measurePreserving_rotateTriple'

private theorem measurePreserving_one_sub :
    MeasurePreserving (fun t : ℝ ↦ 1 - t) volume volume := by
  have hadd : MeasurePreserving (fun t : ℝ ↦ t + 1) volume volume :=
    measurePreserving_add_right volume 1
  have hneg : MeasurePreserving (fun t : ℝ ↦ -t) volume volume :=
    (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving
  convert hadd.comp hneg using 1
  ext t
  simp only [Function.comp_apply]
  ring

/-- Complementation `(x, y, z) ↦ (1 - x, 1 - y, 1 - z)` preserves Lebesgue measure on
`ℝ × ℝ × ℝ`. -/
theorem measurePreserving_complTriple :
    MeasurePreserving (fun p : ℝ × ℝ × ℝ ↦ (1 - p.1, 1 - p.2.1, 1 - p.2.2)) volume volume := by
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod ℝ ℝ]
  exact measurePreserving_one_sub.prod (measurePreserving_one_sub.prod measurePreserving_one_sub)

/-- The coordinate hyperplane `{p : ℝ × ℝ × ℝ | p.1 = c}` has zero Lebesgue measure. -/
theorem volume_plane_fst_eq (c : ℝ) :
    volume {p : ℝ × ℝ × ℝ | p.1 = c} = 0 := by
  have h : {p : ℝ × ℝ × ℝ | p.1 = c} = ({c} : Set ℝ) ×ˢ (univ : Set (ℝ × ℝ)) := by
    ext ⟨x, y, z⟩
    simp
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]

/-- The coordinate hyperplane `{p : ℝ × ℝ × ℝ | p.2.1 = c}` has zero Lebesgue measure. -/
theorem volume_plane_snd_eq (c : ℝ) :
    volume {p : ℝ × ℝ × ℝ | p.2.1 = c} = 0 := by
  have h : {p : ℝ × ℝ × ℝ | p.2.1 = c} =
      (fun p : ℝ × ℝ × ℝ ↦ (p.2.1, p.1, p.2.2)) ⁻¹' {p : ℝ × ℝ × ℝ | p.1 = c} := by
    ext ⟨x, y, z⟩
    simp
  have hm : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 = c} :=
    measurableSet_eq_fun measurable_fst measurable_const
  rw [h, measurePreserving_swapXYTriple.measure_preimage hm.nullMeasurableSet, volume_plane_fst_eq]

/-- The coordinate hyperplane `{p : ℝ × ℝ × ℝ | p.2.2 = c}` has zero Lebesgue measure. -/
theorem volume_plane_thd_eq (c : ℝ) :
    volume {p : ℝ × ℝ × ℝ | p.2.2 = c} = 0 := by
  have h : {p : ℝ × ℝ × ℝ | p.2.2 = c} =
      (fun p : ℝ × ℝ × ℝ ↦ (p.2.2, p.1, p.2.1)) ⁻¹' {p : ℝ × ℝ × ℝ | p.1 = c} := by
    ext ⟨x, y, z⟩
    simp
  have hm : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 = c} :=
    measurableSet_eq_fun measurable_fst measurable_const
  rw [h, measurePreserving_rotateTriple'.measure_preimage hm.nullMeasurableSet,
    volume_plane_fst_eq]

/-- The diagonal hyperplane `{p : ℝ × ℝ × ℝ | p.1 = p.2.1}` has zero Lebesgue measure. -/
theorem volume_diag_fst_snd :
    volume {p : ℝ × ℝ × ℝ | p.1 = p.2.1} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 = p.2.1} :=
    measurableSet_eq_fun measurable_fst (measurable_fst.comp measurable_snd)
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun x ↦ ?_)
  have hs : Prod.mk x ⁻¹' {p : ℝ × ℝ × ℝ | p.1 = p.2.1} = ({x} : Set ℝ) ×ˢ (univ : Set ℝ) := by
    ext ⟨y, z⟩
    simp [eq_comm]
  dsimp only
  rw [hs, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  rfl

/-- The diagonal hyperplane `{p : ℝ × ℝ × ℝ | p.1 = p.2.2}` has zero Lebesgue measure. -/
theorem volume_diag_fst_thd :
    volume {p : ℝ × ℝ × ℝ | p.1 = p.2.2} = 0 := by
  have h : {p : ℝ × ℝ × ℝ | p.1 = p.2.2} =
      (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.2, p.2.1)) ⁻¹' {p : ℝ × ℝ × ℝ | p.1 = p.2.1} := by
    ext ⟨x, y, z⟩
    simp
  have hm : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 = p.2.1} :=
    measurableSet_eq_fun measurable_fst (measurable_fst.comp measurable_snd)
  rw [h, measurePreserving_swapYZTriple.measure_preimage hm.nullMeasurableSet, volume_diag_fst_snd]

/-- The diagonal hyperplane `{p : ℝ × ℝ × ℝ | p.2.1 = p.2.2}` has zero Lebesgue measure. -/
theorem volume_diag_snd_thd :
    volume {p : ℝ × ℝ × ℝ | p.2.1 = p.2.2} = 0 := by
  have h : {p : ℝ × ℝ × ℝ | p.2.1 = p.2.2} =
      (fun p : ℝ × ℝ × ℝ ↦ (p.2.1, p.2.2, p.1)) ⁻¹' {p : ℝ × ℝ × ℝ | p.1 = p.2.1} := by
    ext ⟨x, y, z⟩
    simp
  have hm : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 = p.2.1} :=
    measurableSet_eq_fun measurable_fst (measurable_fst.comp measurable_snd)
  rw [h, measurePreserving_rotateTriple.measure_preimage hm.nullMeasurableSet, volume_diag_fst_snd]

/-! ### Lemma 3.1: Symmetry decomposition of $C_3^*$ and $C_3$ -/

private theorem volume_eq_of_subset_diff_null {A B N : Set (ℝ × ℝ × ℝ)}
    (hAB : A ⊆ B) (hBN : B ⊆ A ∪ N) (hN : volume N = 0) :
    volume A = volume B := by
  refine le_antisymm (measure_mono hAB) ?_
  calc volume B ≤ volume (A ∪ N) := measure_mono hBN
    _ ≤ volume A + volume N := measure_union_le A N
    _ = volume A := by rw [hN, add_zero]

/-- Symmetry decomposition of nontransitive triples:
$\mathrm{vol}(C_3^*) = 3\,\mathrm{vol}(C_3^{(I)})$. -/
theorem volume_real_nontransitiveTripleSet :
    volume.real nontransitiveTripleSet = 3 * volume.real cyclicTriplePartI := by
  let B₁ : Set (ℝ × ℝ × ℝ) :=
    {p | p ∈ nontransitiveTripleSet ∧ p.1 < p.2.1 ∧ p.1 < p.2.2}
  let B₂ : Set (ℝ × ℝ × ℝ) :=
    {p | p ∈ nontransitiveTripleSet ∧ p.2.1 < p.1 ∧ p.2.1 < p.2.2}
  let B₃ : Set (ℝ × ℝ × ℝ) :=
    {p | p ∈ nontransitiveTripleSet ∧ p.2.2 < p.1 ∧ p.2.2 < p.2.1}
  have hB₁m : MeasurableSet B₁ := by
    have heq : B₁ = nontransitiveTripleSet ∩ {p : ℝ × ℝ × ℝ | p.1 < p.2.1} ∩
        {p : ℝ × ℝ × ℝ | p.1 < p.2.2} := by
      ext ⟨x, y, z⟩; simp only [B₁, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [heq]
    exact (measurableSet_nontransitiveTripleSet.inter
      (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd))).inter
      (measurableSet_lt measurable_fst (measurable_snd.comp measurable_snd))
  have hB₂m : MeasurableSet B₂ := by
    have heq : B₂ = nontransitiveTripleSet ∩ {p : ℝ × ℝ × ℝ | p.2.1 < p.1} ∩
        {p : ℝ × ℝ × ℝ | p.2.1 < p.2.2} := by
      ext ⟨x, y, z⟩; simp only [B₂, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [heq]
    exact (measurableSet_nontransitiveTripleSet.inter
      (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst)).inter
      (measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))
  have hB₃m : MeasurableSet B₃ := by
    have heq : B₃ = nontransitiveTripleSet ∩ {p : ℝ × ℝ × ℝ | p.2.2 < p.1} ∩
        {p : ℝ × ℝ × ℝ | p.2.2 < p.2.1} := by
      ext ⟨x, y, z⟩; simp only [B₃, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [heq]
    exact (measurableSet_nontransitiveTripleSet.inter
      (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_fst)).inter
      (measurableSet_lt (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd))
  have hB₁_eq_partI : volume B₁ = volume cyclicTriplePartI := by
    refine volume_eq_of_subset_diff_null ?_ ?_
      (measure_union_null volume_diag_fst_snd volume_diag_fst_thd)
    · rintro ⟨x, y, z⟩ ⟨hnt, hxy, hxz⟩
      simp only [mem_nontransitiveTripleSet_iff, isNontransitiveTriple_iff] at hnt
      have hx := hnt.1.mem_Icc 0
      have hy := hnt.1.mem_Icc 1
      have hz := hnt.1.mem_Icc 2
      simp only [mem_cyclicTriplePartI_iff, mem_cyclicTripleSet_iff]
      exact ⟨hnt.1, hnt.2.1, hx.2, hxy.le, hy.2, hxz.le, hz.2⟩
    · rintro ⟨x, y, z⟩ ⟨hcyc, hx2, _, hxy, _, hxz, _⟩
      by_cases hxy' : x = y
      · exact Or.inr (Or.inl hxy')
      · by_cases hxz' : x = z
        · exact Or.inr (Or.inr hxz')
        · refine Or.inl ⟨?_, lt_of_le_of_ne hxy hxy', lt_of_le_of_ne hxz hxz'⟩
          simp only [mem_nontransitiveTripleSet_iff, isNontransitiveTriple_iff,
            mem_cyclicTripleSet_iff] at hcyc ⊢
          exact ⟨hcyc, hx2, lt_of_lt_of_le hx2 hxy, lt_of_lt_of_le hx2 hxz⟩
  have hB₂_pre : B₂ = (fun p : ℝ × ℝ × ℝ ↦ (p.2.1, p.2.2, p.1)) ⁻¹' B₁ := by
    ext ⟨x, y, z⟩
    simp only [B₁, B₂, mem_preimage, mem_ofPred_eq, mem_nontransitiveTripleSet_iff,
      isNontransitiveTriple_iff]
    exact ⟨fun ⟨⟨h, hx, hy, hz⟩, hyx, hyz⟩ ↦ ⟨⟨h.rotate, hy, hz, hx⟩, hyz, hyx⟩,
      fun ⟨⟨h, hy, hz, hx⟩, hyz, hyx⟩ ↦ ⟨⟨h.rotate', hx, hy, hz⟩, hyx, hyz⟩⟩
  have hB₃_pre : B₃ = (fun p : ℝ × ℝ × ℝ ↦ (p.2.2, p.1, p.2.1)) ⁻¹' B₁ := by
    ext ⟨x, y, z⟩
    simp only [B₁, B₃, mem_preimage, mem_ofPred_eq, mem_nontransitiveTripleSet_iff,
      isNontransitiveTriple_iff]
    exact ⟨fun ⟨⟨h, hx, hy, hz⟩, hzx, hzy⟩ ↦ ⟨⟨h.rotate', hz, hx, hy⟩, hzx, hzy⟩,
      fun ⟨⟨h, hz, hx, hy⟩, hzx, hzy⟩ ↦ ⟨⟨h.rotate, hx, hy, hz⟩, hzx, hzy⟩⟩
  have hvB₂ : volume B₂ = volume cyclicTriplePartI := by
    rw [hB₂_pre, measurePreserving_rotateTriple.measure_preimage hB₁m.nullMeasurableSet,
      hB₁_eq_partI]
  have hvB₃ : volume B₃ = volume cyclicTriplePartI := by
    rw [hB₃_pre, measurePreserving_rotateTriple'.measure_preimage hB₁m.nullMeasurableSet,
      hB₁_eq_partI]
  have hdisj12 : Disjoint B₁ B₂ := by
    rw [disjoint_left]; rintro ⟨x, y, z⟩ ⟨_, h1, _⟩ ⟨_, h2, _⟩; linarith
  have hdisj13 : Disjoint B₁ B₃ := by
    rw [disjoint_left]; rintro ⟨x, y, z⟩ ⟨_, _, h1⟩ ⟨_, h3, _⟩; linarith
  have hdisj23 : Disjoint B₂ B₃ := by
    rw [disjoint_left]; rintro ⟨x, y, z⟩ ⟨_, _, h2⟩ ⟨_, _, h3⟩; linarith
  have hunion : volume (B₁ ∪ B₂ ∪ B₃) = volume nontransitiveTripleSet := by
    refine volume_eq_of_subset_diff_null ?_ ?_
      (measure_union_null (measure_union_null volume_diag_fst_snd volume_diag_fst_thd)
        volume_diag_snd_thd)
    · rintro p ((hp | hp) | hp) <;> exact hp.1
    · rintro ⟨x, y, z⟩ hp
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · rcases lt_trichotomy x z with hxz | rfl | hzx
        · exact Or.inl (Or.inl (Or.inl ⟨hp, hxy, hxz⟩))
        · exact Or.inr (Or.inl (Or.inr rfl))
        · exact Or.inl (Or.inr ⟨hp, hzx, hzx.trans hxy⟩)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · rcases lt_trichotomy y z with hyz | rfl | hzy
        · exact Or.inl (Or.inl (Or.inr ⟨hp, hyx, hyz⟩))
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (Or.inr ⟨hp, hzy.trans hyx, hzy⟩)
  have hvol : volume nontransitiveTripleSet =
      volume cyclicTriplePartI + volume cyclicTriplePartI + volume cyclicTriplePartI := by
    rw [← hunion, measure_union (Disjoint.union_left hdisj13 hdisj23) hB₃m,
      measure_union hdisj12 hB₂m, hB₁_eq_partI, hvB₂, hvB₃]
  have hreal := congr_arg ENNReal.toReal hvol
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr
      ⟨volume_cyclicTriplePartI_ne_top, volume_cyclicTriplePartI_ne_top⟩)
    volume_cyclicTriplePartI_ne_top,
    ENNReal.toReal_add volume_cyclicTriplePartI_ne_top volume_cyclicTriplePartI_ne_top] at hreal
  change volume.real nontransitiveTripleSet =
    volume.real cyclicTriplePartI + volume.real cyclicTriplePartI + volume.real cyclicTriplePartI
    at hreal
  linarith

private def cyclicTripleSig (s₁ s₂ s₃ : Bool) : Set (ℝ × ℝ × ℝ) :=
  {p | p ∈ cyclicTripleSet ∧
    (if s₁ then 1 / 2 < p.1 else p.1 < 1 / 2) ∧
    (if s₂ then 1 / 2 < p.2.1 else p.2.1 < 1 / 2) ∧
    (if s₃ then 1 / 2 < p.2.2 else p.2.2 < 1 / 2)}

private theorem measurableSet_cyclicTripleSig (s₁ s₂ s₃ : Bool) :
    MeasurableSet (cyclicTripleSig s₁ s₂ s₃) := by
  have h1 : MeasurableSet {p : ℝ × ℝ × ℝ | if s₁ then 1 / 2 < p.1 else p.1 < 1 / 2} := by
    cases s₁
    · exact measurableSet_lt measurable_fst measurable_const
    · exact measurableSet_lt measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ × ℝ | if s₂ then 1 / 2 < p.2.1 else p.2.1 < 1 / 2} := by
    cases s₂
    · exact measurableSet_lt (measurable_fst.comp measurable_snd) measurable_const
    · exact measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)
  have h3 : MeasurableSet {p : ℝ × ℝ × ℝ | if s₃ then 1 / 2 < p.2.2 else p.2.2 < 1 / 2} := by
    cases s₃
    · exact measurableSet_lt (measurable_snd.comp measurable_snd) measurable_const
    · exact measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)
  have heq : cyclicTripleSig s₁ s₂ s₃ =
      cyclicTripleSet ∩ {p : ℝ × ℝ × ℝ | if s₁ then 1 / 2 < p.1 else p.1 < 1 / 2} ∩
        {p : ℝ × ℝ × ℝ | if s₂ then 1 / 2 < p.2.1 else p.2.1 < 1 / 2} ∩
        {p : ℝ × ℝ × ℝ | if s₃ then 1 / 2 < p.2.2 else p.2.2 < 1 / 2} := by
    ext ⟨x, y, z⟩
    simp only [cyclicTripleSig, mem_inter_iff, mem_ofPred_eq]
    tauto
  rw [heq]
  exact ((measurableSet_cyclicTripleSet.inter h1).inter h2).inter h3

private theorem cyclicTripleSig_ttt :
    cyclicTripleSig true true true = nontransitiveTripleSet := by
  ext ⟨x, y, z⟩
  simp [cyclicTripleSig]

private theorem cyclicTripleSig_ftt :
    cyclicTripleSig false true true = cyclicTriplePartII := by
  ext ⟨x, y, z⟩
  simp only [cyclicTripleSig, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq,
    mem_cyclicTriplePartII_iff, mem_cyclicTripleSet_iff]
  constructor
  · rintro ⟨h, hx, hy, hz⟩
    have hx01 := h.mem_Icc 0
    have hy01 := h.mem_Icc 1
    have hz01 := h.mem_Icc 2
    exact ⟨h, by simpa using hx01.1, hx, hy, by simpa using hy01.2, hz, by simpa using hz01.2⟩
  · rintro ⟨h, _, hx, hy, _, hz, _⟩
    exact ⟨h, hx, hy, hz⟩

private theorem volume_cyclicTripleSig_fff :
    volume (cyclicTripleSig false false false) = volume nontransitiveTripleSet := by
  have hpre : cyclicTripleSig false false false =
      (fun p : ℝ × ℝ × ℝ ↦ (1 - p.1, 1 - p.2.1, 1 - p.2.2)) ⁻¹' nontransitiveTripleSet := by
    ext ⟨x, y, z⟩
    simp only [cyclicTripleSig, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq, mem_preimage,
      mem_nontransitiveTripleSet_iff, isNontransitiveTriple_iff, mem_cyclicTripleSet_iff]
    constructor
    · rintro ⟨h, hx, hy, hz⟩
      exact ⟨h.compl, by linarith, by linarith, by linarith⟩
    · rintro ⟨h, hx, hy, hz⟩
      have hc := h.compl
      simp only [sub_sub_cancel] at hc
      exact ⟨hc, by linarith, by linarith, by linarith⟩
  rw [hpre, measurePreserving_complTriple.measure_preimage
    measurableSet_nontransitiveTripleSet.nullMeasurableSet]

private theorem volume_cyclicTripleSig_tft :
    volume (cyclicTripleSig true false true) = volume cyclicTriplePartII := by
  have hpre : cyclicTripleSig true false true =
      (fun p : ℝ × ℝ × ℝ ↦ (p.2.1, p.2.2, p.1)) ⁻¹' cyclicTripleSig false true true := by
    ext ⟨x, y, z⟩
    simp only [cyclicTripleSig, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq, mem_preimage,
      mem_cyclicTripleSet_iff]
    exact ⟨fun ⟨h, hx, hy, hz⟩ ↦ ⟨h.rotate, hy, hz, hx⟩,
      fun ⟨h, hy, hz, hx⟩ ↦ ⟨h.rotate', hx, hy, hz⟩⟩
  rw [hpre, measurePreserving_rotateTriple.measure_preimage
    (measurableSet_cyclicTripleSig false true true).nullMeasurableSet, cyclicTripleSig_ftt]

private theorem volume_cyclicTripleSig_ttf :
    volume (cyclicTripleSig true true false) = volume cyclicTriplePartII := by
  have hpre : cyclicTripleSig true true false =
      (fun p : ℝ × ℝ × ℝ ↦ (p.2.2, p.1, p.2.1)) ⁻¹' cyclicTripleSig false true true := by
    ext ⟨x, y, z⟩
    simp only [cyclicTripleSig, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq, mem_preimage,
      mem_cyclicTripleSet_iff]
    exact ⟨fun ⟨h, hx, hy, hz⟩ ↦ ⟨h.rotate', hz, hx, hy⟩,
      fun ⟨h, hz, hx, hy⟩ ↦ ⟨h.rotate, hx, hy, hz⟩⟩
  rw [hpre, measurePreserving_rotateTriple'.measure_preimage
    (measurableSet_cyclicTripleSig false true true).nullMeasurableSet, cyclicTripleSig_ftt]

private theorem volume_cyclicTripleSig_tff :
    volume (cyclicTripleSig true false false) = volume cyclicTriplePartII := by
  have hpre : cyclicTripleSig true false false =
      (fun p : ℝ × ℝ × ℝ ↦ (1 - p.1, 1 - p.2.1, 1 - p.2.2)) ⁻¹'
        cyclicTripleSig false true true := by
    ext ⟨x, y, z⟩
    simp only [cyclicTripleSig, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq, mem_preimage,
      mem_cyclicTripleSet_iff]
    constructor
    · rintro ⟨h, hx, hy, hz⟩
      exact ⟨h.compl, by linarith, by linarith, by linarith⟩
    · rintro ⟨h, hx, hy, hz⟩
      have hc := h.compl
      simp only [sub_sub_cancel] at hc
      exact ⟨hc, by linarith, by linarith, by linarith⟩
  rw [hpre, measurePreserving_complTriple.measure_preimage
    (measurableSet_cyclicTripleSig false true true).nullMeasurableSet, cyclicTripleSig_ftt]

private theorem volume_cyclicTripleSig_ftf :
    volume (cyclicTripleSig false true false) = volume cyclicTriplePartII := by
  have hpre : cyclicTripleSig false true false =
      (fun p : ℝ × ℝ × ℝ ↦ (p.2.1, p.2.2, p.1)) ⁻¹' cyclicTripleSig true false false := by
    ext ⟨x, y, z⟩
    simp only [cyclicTripleSig, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq, mem_preimage,
      mem_cyclicTripleSet_iff]
    exact ⟨fun ⟨h, hx, hy, hz⟩ ↦ ⟨h.rotate, hy, hz, hx⟩,
      fun ⟨h, hy, hz, hx⟩ ↦ ⟨h.rotate', hx, hy, hz⟩⟩
  rw [hpre, measurePreserving_rotateTriple.measure_preimage
    (measurableSet_cyclicTripleSig true false false).nullMeasurableSet,
    volume_cyclicTripleSig_tff]

private theorem volume_cyclicTripleSig_fft :
    volume (cyclicTripleSig false false true) = volume cyclicTriplePartII := by
  have hpre : cyclicTripleSig false false true =
      (fun p : ℝ × ℝ × ℝ ↦ (p.2.2, p.1, p.2.1)) ⁻¹' cyclicTripleSig true false false := by
    ext ⟨x, y, z⟩
    simp only [cyclicTripleSig, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq, mem_preimage,
      mem_cyclicTripleSet_iff]
    exact ⟨fun ⟨h, hx, hy, hz⟩ ↦ ⟨h.rotate', hz, hx, hy⟩,
      fun ⟨h, hz, hx, hy⟩ ↦ ⟨h.rotate, hx, hy, hz⟩⟩
  rw [hpre, measurePreserving_rotateTriple'.measure_preimage
    (measurableSet_cyclicTripleSig true false false).nullMeasurableSet,
    volume_cyclicTripleSig_tff]

private theorem disjoint_cyclicTripleSig {a₁ a₂ a₃ b₁ b₂ b₃ : Bool}
    (hne : (a₁, a₂, a₃) ≠ (b₁, b₂, b₃)) :
    Disjoint (cyclicTripleSig a₁ a₂ a₃) (cyclicTripleSig b₁ b₂ b₃) := by
  rw [disjoint_left]
  rintro ⟨x, y, z⟩ ⟨_, ha₁, ha₂, ha₃⟩ ⟨_, hb₁, hb₂, hb₃⟩
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> cases a₃ <;> cases b₃ <;>
    simp only [ne_eq, Prod.mk.injEq, and_self, not_true_eq_false, ↓reduceIte,
      Bool.false_eq_true] at hne ha₁ ha₂ ha₃ hb₁ hb₂ hb₃ <;> linarith

/-- Symmetry decomposition of cyclic triples:
$\mathrm{vol}(C_3) = 6\,\mathrm{vol}(C_3^{(I)}) + 6\,\mathrm{vol}(C_3^{(II)})$. -/
theorem volume_real_cyclicTripleSet :
    volume.real cyclicTripleSet =
      6 * volume.real cyclicTriplePartI + 6 * volume.real cyclicTriplePartII := by
  let U : Set (ℝ × ℝ × ℝ) :=
    ⋃ σ ∈ (Finset.univ : Finset (Bool × Bool × Bool)), cyclicTripleSig σ.1 σ.2.1 σ.2.2
  have hunion : volume U = volume cyclicTripleSet := by
    refine volume_eq_of_subset_diff_null ?_ ?_
      (measure_union_null (measure_union_null (volume_plane_fst_eq (1 / 2))
        (volume_plane_snd_eq (1 / 2))) (volume_plane_thd_eq (1 / 2)))
    · intro p hp
      simp only [U, mem_iUnion, Finset.mem_univ, exists_true_left] at hp
      obtain ⟨σ, hσ⟩ := hp
      exact hσ.1
    · rintro ⟨x, y, z⟩ hp
      have hmem : ∀ s₁ s₂ s₃, (x, y, z) ∈ cyclicTripleSig s₁ s₂ s₃ → (x, y, z) ∈ U :=
        fun s₁ s₂ s₃ hs ↦ mem_iUnion₂.mpr ⟨(s₁, s₂, s₃), Finset.mem_univ _, hs⟩
      rcases lt_trichotomy x (1 / 2) with hx1 | hx0 | hx2
      · rcases lt_trichotomy y (1 / 2) with hy1 | hy0 | hy2
        · rcases lt_trichotomy z (1 / 2) with hz1 | hz0 | hz2
          · exact Or.inl (hmem false false false ⟨hp, hx1, hy1, hz1⟩)
          · exact Or.inr (Or.inr hz0)
          · exact Or.inl (hmem false false true ⟨hp, hx1, hy1, hz2⟩)
        · exact Or.inr (Or.inl (Or.inr hy0))
        · rcases lt_trichotomy z (1 / 2) with hz1 | hz0 | hz2
          · exact Or.inl (hmem false true false ⟨hp, hx1, hy2, hz1⟩)
          · exact Or.inr (Or.inr hz0)
          · exact Or.inl (hmem false true true ⟨hp, hx1, hy2, hz2⟩)
      · exact Or.inr (Or.inl (Or.inl hx0))
      · rcases lt_trichotomy y (1 / 2) with hy1 | hy0 | hy2
        · rcases lt_trichotomy z (1 / 2) with hz1 | hz0 | hz2
          · exact Or.inl (hmem true false false ⟨hp, hx2, hy1, hz1⟩)
          · exact Or.inr (Or.inr hz0)
          · exact Or.inl (hmem true false true ⟨hp, hx2, hy1, hz2⟩)
        · exact Or.inr (Or.inl (Or.inr hy0))
        · rcases lt_trichotomy z (1 / 2) with hz1 | hz0 | hz2
          · exact Or.inl (hmem true true false ⟨hp, hx2, hy2, hz1⟩)
          · exact Or.inr (Or.inr hz0)
          · exact Or.inl (hmem true true true ⟨hp, hx2, hy2, hz2⟩)
  have hsum : volume U = ∑ σ : Bool × Bool × Bool, volume (cyclicTripleSig σ.1 σ.2.1 σ.2.2) := by
    exact measure_biUnion_finset (fun σ _ τ _ hne ↦ disjoint_cyclicTripleSig hne)
      (fun σ _ ↦ measurableSet_cyclicTripleSig σ.1 σ.2.1 σ.2.2)
  have hne : ∀ σ : Bool × Bool × Bool, volume (cyclicTripleSig σ.1 σ.2.1 σ.2.2) ≠ ⊤ := by
    intro σ
    have hsub : cyclicTripleSig σ.1 σ.2.1 σ.2.2 ⊆ cyclicTripleSet := fun _ hp ↦ hp.1
    exact ((measure_mono hsub).trans_lt (lt_top_iff_ne_top.mpr volume_cyclicTripleSet_ne_top)).ne
  have hreal : volume.real cyclicTripleSet =
      ∑ σ : Bool × Bool × Bool, volume.real (cyclicTripleSig σ.1 σ.2.1 σ.2.2) := by
    simp only [Measure.real, ← hunion, hsum, ENNReal.toReal_sum (fun σ _ ↦ hne σ)]
  have hsum_eval :
      (∑ σ : Bool × Bool × Bool, volume.real (cyclicTripleSig σ.1 σ.2.1 σ.2.2)) =
        2 * volume.real nontransitiveTripleSet + 6 * volume.real cyclicTriplePartII := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Measure.real,
      cyclicTripleSig_ttt, cyclicTripleSig_ftt, volume_cyclicTripleSig_fff,
      volume_cyclicTripleSig_tft, volume_cyclicTripleSig_ttf, volume_cyclicTripleSig_tff,
      volume_cyclicTripleSig_ftf, volume_cyclicTripleSig_fft]
    ring
  rw [hreal, hsum_eval, volume_real_nontransitiveTripleSet]
  ring

/-! ### Lemma 3.2: Explicit inequality characterizations of $C_3^{(I)}$ and $C_3^{(II)}$ -/

private theorem sq_add_le_one_iff_le_goldenOmega {x : ℝ} (_hx : 0 ≤ x) :
    x + x ^ 2 ≤ 1 ↔ x ≤ goldenOmega := by
  have hfac : x + x ^ 2 - 1 = (x - goldenOmega) * (x + goldenOmega + 1) := by
    have hω := goldenOmega_sq
    nlinarith
  have hpos : 0 < x + goldenOmega + 1 := by linarith [goldenOmega_pos]
  constructor
  · intro h
    have hle : (x - goldenOmega) * (x + goldenOmega + 1) ≤ 0 := by linarith
    have hle0 : x - goldenOmega ≤ 0 := nonpos_of_mul_nonpos_left hle hpos
    linarith
  · intro h
    have hle : (x - goldenOmega) * (x + goldenOmega + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hpos.le
    linarith

/-- Explicit coordinate bounds characterizing the fundamental domain $C_3^{(I)}$. -/
theorem mem_cyclicTriplePartI_iff_bounds {x y z : ℝ} :
    (x, y, z) ∈ cyclicTriplePartI ↔
      1 / 2 < x ∧ x ≤ goldenOmega ∧ x ≤ y ∧ y ≤ (1 - x) / x ∧ x ≤ z ∧ z ≤ (1 - x) / y := by
  constructor
  · rintro ⟨hcyc, hx_half, hx1, hxy, hy1, hxz, hz1⟩
    simp only [mem_cyclicTripleSet_iff] at hcyc
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    have htry := (isCyclicTriple_iff_of_min_ge_half ⟨hx0.le, hx1⟩ ⟨hy0.le, hy1⟩
      ⟨by linarith, hz1⟩ hxy hxz (by linarith) (by linarith)).mp hcyc
    have hsq : x + x ^ 2 ≤ 1 := by nlinarith
    have hω : x ≤ goldenOmega := (sq_add_le_one_iff_le_goldenOmega hx0.le).mp hsq
    have hy_ub : y ≤ (1 - x) / x := (le_div_iff₀ hx0).mpr (by nlinarith)
    have hz_ub : z ≤ (1 - x) / y := (le_div_iff₀ hy0).mpr (by linarith)
    exact ⟨hx_half, hω, hxy, hy_ub, hxz, hz_ub⟩
  · rintro ⟨hx_half, hxω, hxy, hy_ub, hxz, hz_ub⟩
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    have hx1 : x ≤ 1 := hxω.trans goldenOmega_lt_one.le
    have hy_div_lt1 : (1 - x) / x < 1 := (div_lt_one hx0).mpr (by linarith)
    have hy1 : y ≤ 1 := hy_ub.trans hy_div_lt1.le
    have hz_div_lt1 : (1 - x) / y < 1 := (div_lt_one hy0).mpr (by linarith)
    have hz1 : z ≤ 1 := hz_ub.trans hz_div_lt1.le
    have hmul : x + y * z ≤ 1 := by
      have hyz : y * z ≤ 1 - x := by linarith [mul_comm y z, (le_div_iff₀ hy0).mp hz_ub]
      linarith
    have hcyc : IsCyclicTriple x y z :=
      (isCyclicTriple_iff_of_min_ge_half ⟨hx0.le, hx1⟩ ⟨hy0.le, hy1⟩ ⟨by linarith, hz1⟩
        hxy hxz (by linarith) (by linarith)).mpr hmul
    exact ⟨hcyc, hx_half, hx1, hxy, hy1, hxz, hz1⟩

/-- Explicit coordinate bounds characterizing the fundamental domain $C_3^{(II)}$. -/
theorem mem_cyclicTriplePartII_iff_bounds {x y z : ℝ} :
    (x, y, z) ∈ cyclicTriplePartII ↔
      (0 ≤ x ∧ x < 1 / 2 ∧ 1 / 2 < y ∧ y ≤ 1 - x ∧ 1 / 2 < z ∧ z ≤ 1) ∨
      (0 ≤ x ∧ x < 1 / 2 ∧ 1 - x < y ∧ y ≤ 1 ∧ 1 / 2 < z ∧ z ≤ (1 - x) / y) := by
  constructor
  · rintro ⟨hcyc, hx0, hx_half, hy_half, hy1, hz_half, hz1⟩
    simp only [mem_cyclicTripleSet_iff] at hcyc
    have htry := (isCyclicTriple_iff_of_min_ge_half ⟨hx0, by linarith⟩ ⟨by linarith, hy1⟩
      ⟨by linarith, hz1⟩ (by linarith) (by linarith) hy_half.le hz_half.le).mp hcyc
    rcases le_or_gt y (1 - x) with hy_le | hy_gt
    · exact Or.inl ⟨hx0, hx_half, hy_half, hy_le, hz_half, hz1⟩
    · have hy0 : 0 < y := by linarith
      exact Or.inr ⟨hx0, hx_half, hy_gt, hy1, hz_half, (le_div_iff₀ hy0).mpr (by linarith)⟩
  · rintro (⟨hx0, hx_half, hy_half, hy_le, hz_half, hz1⟩ |
        ⟨hx0, hx_half, hy_gt, hy1, hz_half, hz_ub⟩)
    · have hy1 : y ≤ 1 := by linarith
      have hmul : x + y * z ≤ 1 := by nlinarith
      have hcyc : IsCyclicTriple x y z :=
        (isCyclicTriple_iff_of_min_ge_half ⟨hx0, by linarith⟩ ⟨by linarith, hy1⟩
          ⟨by linarith, hz1⟩ (by linarith) (by linarith) hy_half.le hz_half.le).mpr hmul
      exact ⟨hcyc, hx0, hx_half, hy_half, hy1, hz_half, hz1⟩
    · have hy0 : 0 < y := by linarith
      have hz_div_lt1 : (1 - x) / y < 1 := (div_lt_one hy0).mpr (by linarith)
      have hz1 : z ≤ 1 := hz_ub.trans hz_div_lt1.le
      have hmul : x + y * z ≤ 1 := by
        have hyz : y * z ≤ 1 - x := by linarith [mul_comm y z, (le_div_iff₀ hy0).mp hz_ub]
        linarith
      have hcyc : IsCyclicTriple x y z :=
        (isCyclicTriple_iff_of_min_ge_half ⟨hx0, by linarith⟩ ⟨by linarith, hy1⟩
          ⟨by linarith, hz1⟩ (by linarith) (by linarith) (by linarith) hz_half.le).mpr hmul
      exact ⟨hcyc, hx0, hx_half, by linarith, hy1, hz_half, hz1⟩

/-! ### Tonelli slice helpers and Lemma 3.3 -/

private theorem volume_slice2D_of_Ioo {c d : ℝ} (hcd : c ≤ d) {T : Set (ℝ × ℝ)}
    (hT : MeasurableSet T) {l u : ℝ → ℝ}
    (hcont : ContinuousOn (fun y ↦ u y - l y) (Icc c d))
    (hle : ∀ y ∈ Ioo c d, l y ≤ u y)
    (hs_in : ∀ y ∈ Ioo c d,
      Prod.mk y ⁻¹' T = Ioc (l y) (u y) ∨ Prod.mk y ⁻¹' T = Icc (l y) (u y))
    (hs_out : ∀ y ∉ Icc c d, Prod.mk y ⁻¹' T = ∅) :
    volume T = ENNReal.ofReal (∫ y in c..d, u y - l y) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply hT]
  have hae : (fun y : ℝ ↦ volume (Prod.mk y ⁻¹' T)) =ᵐ[volume]
      (Ioc c d).indicator (fun y ↦ ENNReal.ofReal (u y - l y)) := by
    have hnull : volume ({c, d} : Set ℝ) = 0 :=
      measure_union_null (measure_singleton c) (measure_singleton d)
    have hnot : ∀ᵐ y ∂volume, y ∉ ({c, d} : Set ℝ) := by
      rw [ae_iff]
      convert hnull using 2
      ext y
      simp only [mem_insert_iff, mem_singleton_iff, not_or, mem_ofPred_eq]
      tauto
    filter_upwards [hnot] with y hy
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hy
    by_cases hyI : y ∈ Ioc c d
    · have hyIoo : y ∈ Ioo c d := ⟨hyI.1, lt_of_le_of_ne hyI.2 hy.2⟩
      rw [indicator_of_mem hyI]
      rcases hs_in y hyIoo with hEq | hEq
      · rw [hEq, Real.volume_Ioc]
      · rw [hEq, Real.volume_Icc]
    · have hyNotIcc : y ∉ Icc c d := fun h ↦ hyI ⟨lt_of_le_of_ne h.1 (Ne.symm hy.1), h.2⟩
      rw [indicator_of_notMem hyI, hs_out y hyNotIcc, measure_empty]
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioc]
  have hint_on : IntegrableOn (fun y ↦ u y - l y) (Ioc c d) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mp (hcont.intervalIntegrable_of_Icc hcd)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc c d)] (fun y ↦ u y - l y) := by
    have hnull_r : (volume.restrict (Ioc c d)) {d} = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (measure_singleton d).le)
    have hae_ne : ∀ᵐ y ∂(volume.restrict (Ioc c d)), y ≠ d := ae_iff.mpr (by simp [hnull_r])
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne] with y hyI hyd
    exact sub_nonneg.mpr (hle y ⟨hyI.1, lt_of_le_of_ne hyI.2 hyd⟩)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn, intervalIntegral.integral_of_le hcd]

private theorem volume_real_slice3D_of_Ioo {a b : ℝ} (hab : a ≤ b) {S : Set (ℝ × ℝ × ℝ)}
    (hS : MeasurableSet S) {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Icc a b))
    (hnn : ∀ x ∈ Ioo a b, 0 ≤ g x)
    (hs_in : ∀ x ∈ Ioo a b, volume (Prod.mk x ⁻¹' S) = ENNReal.ofReal (g x))
    (hs_out : ∀ x ∉ Icc a b, Prod.mk x ⁻¹' S = ∅) :
    volume.real S = ∫ x in a..b, g x := by
  have hnull_r : (volume.restrict (Ioc a b)) {b} = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (measure_singleton b).le)
  have hae_ne : ∀ᵐ x ∂(volume.restrict (Ioc a b)), x ≠ b := ae_iff.mpr (by simp [hnull_r])
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioc a b)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne] with x hxI hxb
    exact hnn x ⟨hxI.1, lt_of_le_of_ne hxI.2 hxb⟩
  have hvol : volume S = ENNReal.ofReal (∫ x in a..b, g x) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hS]
    have hae : (fun x : ℝ ↦ volume (Prod.mk x ⁻¹' S)) =ᵐ[volume]
        (Ioc a b).indicator (fun x ↦ ENNReal.ofReal (g x)) := by
      have hnull : volume ({a, b} : Set ℝ) = 0 :=
        measure_union_null (measure_singleton a) (measure_singleton b)
      have hnot : ∀ᵐ x ∂volume, x ∉ ({a, b} : Set ℝ) := by
        rw [ae_iff]
        convert hnull using 2
        ext x
        simp only [mem_insert_iff, mem_singleton_iff, not_or, mem_ofPred_eq]
        tauto
      filter_upwards [hnot] with x hx
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
      by_cases hxI : x ∈ Ioc a b
      · rw [indicator_of_mem hxI, hs_in x ⟨hxI.1, lt_of_le_of_ne hxI.2 hx.2⟩]
      · have hxNotIcc : x ∉ Icc a b := fun h ↦ hxI ⟨lt_of_le_of_ne h.1 (Ne.symm hx.1), h.2⟩
        rw [indicator_of_notMem hxI, hs_out x hxNotIcc, measure_empty]
    rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioc]
    have hint_on : IntegrableOn g (Ioc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hcont.intervalIntegrable_of_Icc hab)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn_ae, intervalIntegral.integral_of_le hab]
  have hint_nn : 0 ≤ ∫ x in a..b, g x := by
    rw [intervalIntegral.integral_of_le hab]
    exact integral_nonneg_of_ae hnn_ae
  simp only [Measure.real, hvol, ENNReal.toReal_ofReal hint_nn]

/-- Exact Lebesgue volume $\mathrm{vol}(C_3^{(II)}) = \frac{3}{16} - \frac{\ln 2}{8}$. -/
theorem volume_real_cyclicTriplePartII :
    volume.real cyclicTriplePartII = 3 / 16 - Real.log 2 / 8 := by
  let S₁ : Set (ℝ × ℝ × ℝ) :=
    {p | 0 ≤ p.1 ∧ p.1 < 1 / 2 ∧ 1 / 2 < p.2.1 ∧ p.2.1 ≤ 1 - p.1 ∧
      1 / 2 < p.2.2 ∧ p.2.2 ≤ 1}
  let S₂ : Set (ℝ × ℝ × ℝ) :=
    {p | 0 ≤ p.1 ∧ p.1 < 1 / 2 ∧ 1 - p.1 < p.2.1 ∧ p.2.1 ≤ 1 ∧
      1 / 2 < p.2.2 ∧ p.2.2 ≤ (1 - p.1) / p.2.1}
  have hS₁m : MeasurableSet S₁ := by
    have h : S₁ = {p : ℝ × ℝ × ℝ | 0 ≤ p.1} ∩ {p | p.1 < 1 / 2} ∩
        {p | 1 / 2 < p.2.1} ∩ {p | p.2.1 ≤ 1 - p.1} ∩
        {p | 1 / 2 < p.2.2} ∩ {p | p.2.2 ≤ 1} := by
      ext ⟨x, y, z⟩; simp only [S₁, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [h]
    exact (((((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)).inter
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd))).inter
      (measurableSet_le (measurable_fst.comp measurable_snd)
        (measurable_const.sub measurable_fst))).inter
      (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))).inter
      (measurableSet_le (measurable_snd.comp measurable_snd) measurable_const)
  have hS₂m : MeasurableSet S₂ := by
    have h : S₂ = {p : ℝ × ℝ × ℝ | 0 ≤ p.1} ∩ {p | p.1 < 1 / 2} ∩
        {p | 1 - p.1 < p.2.1} ∩ {p | p.2.1 ≤ 1} ∩
        {p | 1 / 2 < p.2.2} ∩ {p | p.2.2 ≤ (1 - p.1) / p.2.1} := by
      ext ⟨x, y, z⟩; simp only [S₂, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [h]
    exact (((((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)).inter
      (measurableSet_lt (measurable_const.sub measurable_fst)
        (measurable_fst.comp measurable_snd))).inter
      (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const)).inter
      (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))).inter
      (measurableSet_le (measurable_snd.comp measurable_snd)
        ((measurable_const.sub measurable_fst).div (measurable_fst.comp measurable_snd)))
  have hpartII_eq : cyclicTriplePartII = S₁ ∪ S₂ := by
    ext ⟨x, y, z⟩; exact mem_cyclicTriplePartII_iff_bounds
  have hdisj : Disjoint S₁ S₂ := by
    rw [disjoint_left]; rintro ⟨x, y, z⟩ h1 h2; linarith [h1.2.2.2.1, h2.2.2.1]
  have hS₁_lt_top : volume S₁ ≠ ⊤ := by
    have hsub : S₁ ⊆ cyclicTriplePartII := hpartII_eq ▸ subset_union_left
    exact ((measure_mono hsub).trans_lt
      (lt_top_iff_ne_top.mpr volume_cyclicTriplePartII_ne_top)).ne
  have hS₂_lt_top : volume S₂ ≠ ⊤ := by
    have hsub : S₂ ⊆ cyclicTriplePartII := hpartII_eq ▸ subset_union_right
    exact ((measure_mono hsub).trans_lt
      (lt_top_iff_ne_top.mpr volume_cyclicTriplePartII_ne_top)).ne
  have hsplit : volume.real cyclicTriplePartII = volume.real S₁ + volume.real S₂ := by
    simp only [Measure.real, hpartII_eq, measure_union hdisj hS₂m,
      ENNReal.toReal_add hS₁_lt_top hS₂_lt_top]
  have hvol1 : volume.real S₁ = ∫ x in (0 : ℝ)..(1 / 2), (1 / 2 - x) / 2 := by
    refine volume_real_slice3D_of_Ioo (by norm_num) hS₁m ?_ ?_ ?_ ?_
    · exact (continuous_const.sub continuous_id).div_const 2 |>.continuousOn
    · intro x hx; linarith [hx.2]
    · intro x hx
      have hslice : Prod.mk x ⁻¹' S₁ = Ioc (1 / 2 : ℝ) (1 - x) ×ˢ Ioc (1 / 2 : ℝ) 1 := by
        ext ⟨y, z⟩
        simp only [S₁, mem_preimage, mem_ofPred_eq, mem_prod, mem_Ioc]
        exact ⟨fun ⟨_, _, hy1, hy2, hz1, hz2⟩ ↦ ⟨⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩,
          fun ⟨⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩ ↦ ⟨hx.1.le, hx.2, hy1, hy2, hz1, hz2⟩⟩
      rw [hslice, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
        ← ENNReal.ofReal_mul (by linarith [hx.2])]
      congr 1; ring
    · intro x hx
      ext ⟨y, z⟩; simp only [S₁, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; exact hx ⟨h.1, h.2.1.le⟩
  have hinner2 : ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
      ∫ y in (1 - x)..1, (1 - x) / y - 1 / 2 = -(1 - x) * Real.log (1 - x) - x / 2 := by
    intro x hx
    have hx_pos : 0 < 1 - x := by linarith [hx.2]
    have hsub_le : (1 - x) ≤ (1 : ℝ) := by linarith [hx.1]
    have hcont1 : ContinuousOn (fun y : ℝ ↦ (1 - x) / y) (uIcc (1 - x) 1) :=
      continuous_const.continuousOn.div continuousOn_id fun y hy ↦ by
        rw [uIcc_of_le hsub_le] at hy; dsimp at hy ⊢; linarith [hy.1]
    rw [intervalIntegral.integral_sub
      hcont1.intervalIntegrable continuousOn_const.intervalIntegrable]
    have hdiv_fn : (fun y : ℝ ↦ (1 - x) / y) = fun y ↦ (1 - x) * y⁻¹ := by ext y; ring
    rw [hdiv_fn, intervalIntegral.integral_const_mul, integral_inv_of_pos hx_pos one_pos,
      one_div, Real.log_inv, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hvol2 : volume.real S₂ =
      ∫ x in (0 : ℝ)..(1 / 2), -(1 - x) * Real.log (1 - x) - x / 2 := by
    refine volume_real_slice3D_of_Ioo (by norm_num) hS₂m ?_ ?_ ?_ ?_
    · have hcont_log : ContinuousOn (fun x : ℝ ↦ Real.log (1 - x)) (Icc 0 (1 / 2)) :=
        ContinuousOn.comp Real.continuousOn_log (continuous_const.sub continuous_id).continuousOn
          fun x hx ↦ ne_of_gt (by linarith [hx.2])
      exact (((continuous_const.sub continuous_id).continuousOn.neg.mul hcont_log).sub
        (continuous_id.div_const 2).continuousOn)
    · intro x hx
      have hx_pos : 0 < 1 - x := by linarith [hx.2]
      have hsub_le : (1 - x) ≤ (1 : ℝ) := by linarith [hx.1]
      rw [← hinner2 x hx, intervalIntegral.integral_of_le hsub_le]
      refine setIntegral_nonneg measurableSet_Ioc fun y hy ↦ ?_
      have hy_pos : 0 < y := lt_trans hx_pos hy.1
      have hdiv : 1 / 2 ≤ (1 - x) / y := (le_div_iff₀ hy_pos).mpr (by nlinarith [hy.2, hx.2])
      linarith
    · intro x hx
      have hT : MeasurableSet (Prod.mk x ⁻¹' S₂) := (measurable_prodMk_left (x := x)) hS₂m
      have hx_pos : 0 < 1 - x := by linarith [hx.2]
      have hsub_le : 1 - x ≤ (1 : ℝ) := by linarith [hx.1]
      have hcont : ContinuousOn (fun y : ℝ ↦ (1 - x) / y - 1 / 2) (Icc (1 - x) 1) :=
        (continuous_const.continuousOn.div continuousOn_id fun y hy ↦ by
          dsimp at hy ⊢; linarith [hy.1]).sub continuousOn_const
      have hv := volume_slice2D_of_Ioo hsub_le hT hcont
        (fun y hy ↦ by
          have hy_pos : 0 < y := lt_trans hx_pos hy.1
          have hdiv : 1 / 2 ≤ (1 - x) / y := (le_div_iff₀ hy_pos).mpr (by nlinarith [hy.2, hx.2])
          linarith)
        (fun y hy ↦ Or.inl (by
          ext z; simp only [S₂, mem_preimage, mem_ofPred_eq, mem_Ioc]
          exact ⟨fun h ↦ h.2.2.2.2, fun hz ↦ ⟨hx.1.le, hx.2, hy.1, hy.2.le, hz⟩⟩))
        (fun y hy ↦ by
          ext z; simp only [S₂, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro h; exact hy ⟨h.2.2.1.le, h.2.2.2.1⟩)
      rw [hv, hinner2 x hx]
    · intro x hx
      ext ⟨y, z⟩; simp only [S₂, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; exact hx ⟨h.1, h.2.1.le⟩
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ (1 / 2 - x) / 2) volume 0 (1 / 2) :=
    ((continuous_const.sub continuous_id).div_const 2).continuousOn.intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ -(1 - x) * Real.log (1 - x) - x / 2) volume 0 (1 / 2) := by
    have hcont_log : ContinuousOn (fun x : ℝ ↦ Real.log (1 - x)) (uIcc 0 (1 / 2)) :=
      ContinuousOn.comp Real.continuousOn_log (continuous_const.sub continuous_id).continuousOn
        fun x hx ↦ by
          rw [uIcc_of_le (by norm_num)] at hx
          exact ne_of_gt (by linarith [hx.2])
    exact (((continuous_const.sub continuous_id).continuousOn.neg.mul hcont_log).sub
      (continuous_id.div_const 2).continuousOn).intervalIntegrable
  rw [hsplit, hvol1, hvol2, ← intervalIntegral.integral_add hint1 hint2]
  let F : ℝ → ℝ := fun x ↦ -((1 - x) ^ 2 / 4) * (1 - 2 * Real.log (1 - x)) + (x / 4 - x ^ 2 / 2)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (1 / 2),
      HasDerivAt F ((1 / 2 - x) / 2 + (-(1 - x) * Real.log (1 - x) - x / 2)) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have h_1x := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h_sq := ((h_1x.pow 2).div_const 4).neg
    have h_log := (hasDerivAt_const x (1 : ℝ)).sub
      (((Real.hasDerivAt_log h1x).comp x h_1x).const_mul 2)
    have h_poly := ((hasDerivAt_id x).div_const 4).sub (((hasDerivAt_id x).pow 2).div_const 2)
    have hraw := (h_sq.mul h_log).add h_poly
    refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · dsimp [F]
    · dsimp; field_simp [h1x]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)]
  dsimp only [F]
  have hlog_half : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
  rw [hlog_half]
  norm_num
  ring

/-! ### Lemma 3.4: Exact volume of $C_3^{(I)}$ -/

/-- Exact Lebesgue volume
$\mathrm{vol}(C_3^{(I)}) = \frac{\ln 2}{8} - \ln(2\omega) + \frac{11\omega}{12} - \frac{7}{16}$. -/
theorem volume_real_cyclicTriplePartI :
    volume.real cyclicTriplePartI =
      Real.log 2 / 8 - Real.log (2 * goldenOmega) + 11 * goldenOmega / 12 - 7 / 16 := by
  let g : ℝ → ℝ := fun x ↦ (1 - x) * Real.log ((1 - x) / x ^ 2) - (1 - x - x ^ 2)
  have h_le : (1 / 2 : ℝ) ≤ goldenOmega := one_half_lt_goldenOmega.le
  have hg_cont : ContinuousOn g (Icc (1 / 2) goldenOmega) := by
    have h1 : ContinuousOn (fun x : ℝ ↦ (1 - x) / x ^ 2) (Icc (1 / 2) goldenOmega) :=
      (continuous_const.sub continuous_id).continuousOn.div
        (continuous_id.pow 2).continuousOn fun x hx ↦ pow_ne_zero 2 (by linarith [hx.1])
    have hlog : ContinuousOn (fun x : ℝ ↦ Real.log ((1 - x) / x ^ 2)) (Icc (1 / 2) goldenOmega) :=
      ContinuousOn.comp Real.continuousOn_log h1 fun x hx ↦ by
        have hx0 : 0 < x := by linarith [hx.1]
        have h1x : 0 < 1 - x := by linarith [hx.2, goldenOmega_lt_one]
        exact ne_of_gt (div_pos h1x (sq_pos_of_pos hx0))
    exact (((continuous_const.sub continuous_id).continuousOn.mul hlog).sub
      ((continuous_const.sub continuous_id).sub (continuous_id.pow 2)).continuousOn)
  have hinner : ∀ x ∈ Ioo (1 / 2 : ℝ) goldenOmega,
      ∫ y in x..((1 - x) / x), (1 - x) / y - x = g x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h1x : 0 < 1 - x := by linarith [hx.2, goldenOmega_lt_one]
    have hsub_le : x ≤ (1 - x) / x := by
      rw [le_div_iff₀ hx0]
      have hsq : x + x ^ 2 ≤ 1 := (sq_add_le_one_iff_le_goldenOmega hx0.le).mpr hx.2.le
      linarith
    have hcont1 : ContinuousOn (fun y : ℝ ↦ (1 - x) / y) (uIcc x ((1 - x) / x)) :=
      continuous_const.continuousOn.div continuousOn_id fun y hy ↦ by
        rw [uIcc_of_le hsub_le] at hy; dsimp at hy ⊢; linarith [hy.1]
    rw [intervalIntegral.integral_sub
      hcont1.intervalIntegrable continuousOn_const.intervalIntegrable]
    have hdiv_fn : (fun y : ℝ ↦ (1 - x) / y) = fun y ↦ (1 - x) * y⁻¹ := by ext y; ring
    rw [hdiv_fn, intervalIntegral.integral_const_mul, integral_inv_of_pos hx0 (div_pos h1x hx0),
      div_div, ← sq, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [g]
    field_simp [hx0.ne']
  have hvol : volume.real cyclicTriplePartI = ∫ x in (1 / 2)..goldenOmega, g x := by
    refine volume_real_slice3D_of_Ioo h_le measurableSet_cyclicTriplePartI hg_cont ?_ ?_ ?_
    · intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hsub_le : x ≤ (1 - x) / x := by
        rw [le_div_iff₀ hx0]
        have hsq : x + x ^ 2 ≤ 1 := (sq_add_le_one_iff_le_goldenOmega hx0.le).mpr hx.2.le
        linarith
      rw [← hinner x hx, intervalIntegral.integral_of_le hsub_le]
      refine setIntegral_nonneg measurableSet_Ioc fun y hy ↦ ?_
      have hy0 : 0 < y := lt_trans hx0 hy.1
      have hdiv : x ≤ (1 - x) / y := (le_div_iff₀ hy0).mpr
        (by linarith [mul_comm x y, (le_div_iff₀ hx0).mp hy.2])
      linarith
    · intro x hx
      have hT : MeasurableSet (Prod.mk x ⁻¹' cyclicTriplePartI) :=
        (measurable_prodMk_left (x := x)) measurableSet_cyclicTriplePartI
      have hx0 : 0 < x := by linarith [hx.1]
      have hsub_le : x ≤ (1 - x) / x := by
        rw [le_div_iff₀ hx0]
        have hsq : x + x ^ 2 ≤ 1 := (sq_add_le_one_iff_le_goldenOmega hx0.le).mpr hx.2.le
        linarith
      have hcont : ContinuousOn (fun y : ℝ ↦ (1 - x) / y - x) (Icc x ((1 - x) / x)) :=
        (continuous_const.continuousOn.div continuousOn_id fun y hy ↦ by
          dsimp at hy ⊢; linarith [hy.1]).sub continuousOn_const
      have hv := volume_slice2D_of_Ioo hsub_le hT hcont
        (fun y hy ↦ by
          have hy0 : 0 < y := lt_trans hx0 hy.1
          have hdiv : x ≤ (1 - x) / y := (le_div_iff₀ hy0).mpr
            (by linarith [mul_comm x y, (le_div_iff₀ hx0).mp hy.2.le])
          linarith)
        (fun y hy ↦ Or.inr (by
          ext z; simp only [mem_preimage, mem_cyclicTriplePartI_iff_bounds, mem_Icc]
          exact ⟨fun h ↦ h.2.2.2.2, fun hz ↦ ⟨hx.1, hx.2.le, hy.1.le, hy.2.le, hz⟩⟩))
        (fun y hy ↦ by
          ext z; simp only [mem_preimage, mem_cyclicTriplePartI_iff_bounds,
            mem_empty_iff_false, iff_false]
          intro h; exact hy ⟨h.2.2.1, h.2.2.2.1⟩)
      rw [hv, hinner x hx]
    · intro x hx
      ext ⟨y, z⟩; simp only [mem_preimage, mem_cyclicTriplePartI_iff_bounds,
        mem_empty_iff_false, iff_false]
      intro h; exact hx ⟨h.1.le, h.2.1⟩
  let G : ℝ → ℝ := fun x ↦
    -(1 - x) ^ 2 / 2 * (Real.log (1 - x) - 2 * Real.log x) -
      Real.log x + 3 * x / 2 - x ^ 2 / 4 - (x - x ^ 2 / 2 - x ^ 3 / 3)
  let g' : ℝ → ℝ := fun x ↦
    (1 - x) * (Real.log (1 - x) - 2 * Real.log x) - (1 - x - x ^ 2)
  have hg_eq : EqOn g g' (uIcc (1 / 2) goldenOmega) := by
    intro x hx
    rw [uIcc_of_le h_le] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h1x : 0 < 1 - x := by linarith [hx.2, goldenOmega_lt_one]
    dsimp only [g, g']
    rw [Real.log_div h1x.ne' (pow_ne_zero 2 hx0.ne'), Real.log_pow]
    norm_num
  have hderiv : ∀ x ∈ uIcc (1 / 2 : ℝ) goldenOmega, HasDerivAt G (g' x) x := by
    intro x hx
    rw [uIcc_of_le h_le] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h1x : 1 - x ≠ 0 := by linarith [hx.2, goldenOmega_lt_one]
    have h_1x := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h_coeff := ((h_1x.pow 2).neg).div_const 2
    have h_logs := ((Real.hasDerivAt_log h1x).comp x h_1x).sub
      ((Real.hasDerivAt_log hx0).const_mul 2)
    have h_tail1 := ((Real.hasDerivAt_log hx0).neg.add
      (((hasDerivAt_id x).const_mul 3).div_const 2)).sub (((hasDerivAt_id x).pow 2).div_const 4)
    have h_tail2 := ((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).div_const 2)).sub
      (((hasDerivAt_id x).pow 3).div_const 3)
    have hraw := ((h_coeff.mul h_logs).add h_tail1).sub h_tail2
    refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · dsimp [G]; ring
    · dsimp [g']; field_simp [h1x, hx0]; ring
  have hint_g' : IntervalIntegrable g' volume (1 / 2) goldenOmega := by
    have hlog1 : ContinuousOn (fun x : ℝ ↦ Real.log (1 - x)) (uIcc (1 / 2) goldenOmega) :=
      ContinuousOn.comp Real.continuousOn_log (continuous_const.sub continuous_id).continuousOn
        fun x hx ↦ by
          rw [uIcc_of_le h_le] at hx
          exact ne_of_gt (by linarith [hx.2, goldenOmega_lt_one])
    have hlog2 : ContinuousOn (fun x : ℝ ↦ Real.log x) (uIcc (1 / 2) goldenOmega) :=
      ContinuousOn.comp Real.continuousOn_log continuousOn_id fun x hx ↦ by
        rw [uIcc_of_le h_le] at hx
        exact ne_of_gt (by linarith [hx.1])
    have hcont_g' : ContinuousOn g' (uIcc (1 / 2) goldenOmega) :=
      ((continuous_const.sub continuous_id).continuousOn.mul
        (hlog1.sub (continuousOn_const.mul hlog2))).sub
        ((continuous_const.sub continuous_id).sub (continuous_id.pow 2)).continuousOn
    exact hcont_g'.intervalIntegrable
  rw [hvol, intervalIntegral.integral_congr hg_eq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g']
  have hlog_ω : Real.log (1 - goldenOmega) - 2 * Real.log goldenOmega = 0 := by
    rw [← goldenOmega_sq, Real.log_pow]
    norm_num
  have hlog_half : Real.log (1 - (1 / 2 : ℝ)) - 2 * Real.log (1 / 2) = Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    ring
  have hlog_2ω : Real.log (2 * goldenOmega) = Real.log 2 + Real.log goldenOmega :=
    Real.log_mul (by norm_num) goldenOmega_pos.ne'
  dsimp only [G]
  rw [hlog_ω, hlog_half, show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv],
    hlog_2ω, goldenOmega_sq, goldenOmega_cube]
  ring

/-! ### Theorem 1: Exact cyclic and nontransitive probabilities for $n = 3$ -/

/-- Exact probability that a random triple in $[0, 1]^3$ is cyclic:
$p_3 = \frac{11\sqrt{5}}{4} - \frac{17}{4} - 6\ln(\sqrt{5} - 1)$. -/
theorem cyclicProb_three :
    cyclicProb 3 = 11 * Real.sqrt 5 / 4 - 17 / 4 - 6 * Real.log (Real.sqrt 5 - 1) := by
  rw [cyclicProb_three_eq, volume_real_cyclicTripleSet, volume_real_cyclicTriplePartI,
    volume_real_cyclicTriplePartII, goldenOmega_def]
  have h2ω : 2 * ((Real.sqrt 5 - 1) / 2) = Real.sqrt 5 - 1 := by ring
  rw [h2ω]
  ring

/-- Exact probability that a random triple in $[0, 1]^3$ is nontransitive:
$p_3^* = \frac{11\sqrt{5}}{8} - \frac{43}{16} - 3\ln(\sqrt{5} - 1) + \frac{3\ln 2}{8}$. -/
theorem nontransitiveProb_three :
    nontransitiveProb 3 =
      11 * Real.sqrt 5 / 8 - 43 / 16 - 3 * Real.log (Real.sqrt 5 - 1) + 3 * Real.log 2 / 8 := by
  rw [nontransitiveProb_three_eq, volume_real_nontransitiveTripleSet,
    volume_real_cyclicTriplePartI, goldenOmega_def]
  have h2ω : 2 * ((Real.sqrt 5 - 1) / 2) = Real.sqrt 5 - 1 := by ring
  rw [h2ω]
  ring

private theorem volume_real_cyclicTriplePartI_pos : 0 < volume.real cyclicTriplePartI := by
  let B : Set (ℝ × ℝ × ℝ) :=
    Icc (11 / 20 : ℝ) (14 / 25) ×ˢ (Icc (14 / 25 : ℝ) (3 / 5) ×ˢ Icc (14 / 25 : ℝ) (3 / 5))
  have hω : (14 / 25 : ℝ) ≤ goldenOmega := by
    rw [goldenOmega_def]
    have hsq : ((53 / 25 : ℝ) ^ 2) < 5 := by norm_num
    have hlt : (53 / 25 : ℝ) < Real.sqrt 5 :=
      (Real.lt_sqrt (by norm_num)).mpr hsq
    linarith
  have hsub : B ⊆ cyclicTriplePartI := by
    rintro ⟨x, y, z⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩
    rw [mem_cyclicTriplePartI_iff_bounds]
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    refine ⟨by linarith, hx2.trans hω, by linarith, ?_, by linarith, ?_⟩
    · exact (le_div_iff₀ hx0).mpr (by nlinarith)
    · exact (le_div_iff₀ hy0).mpr (by nlinarith)
  have hvolB : volume B = ENNReal.ofReal ((1 / 100 : ℝ) * ((1 / 25 : ℝ) * (1 / 25 : ℝ))) := by
    simp only [B, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hposB : 0 < volume.real B := by
    rw [Measure.real, hvolB, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hle : volume.real B ≤ volume.real cyclicTriplePartI :=
    ENNReal.toReal_mono volume_cyclicTriplePartI_ne_top (measure_mono hsub)
  linarith

/-- Positivity of $p_3^*$: $0 < \mathrm{vol}(C_3^*)$. -/
theorem nontransitiveProb_three_pos : 0 < nontransitiveProb 3 := by
  rw [nontransitiveProb_three_eq, volume_real_nontransitiveTripleSet]
  linarith [volume_real_cyclicTriplePartI_pos]

/-- Positivity of $p_3$: $0 < \mathrm{vol}(C_3)$. -/
theorem cyclicProb_three_pos : 0 < cyclicProb 3 := by
  rw [cyclicProb_three_eq, volume_real_cyclicTripleSet]
  have hnn : 0 ≤ volume.real cyclicTriplePartII := ENNReal.toReal_nonneg
  linarith [volume_real_cyclicTriplePartI_pos]

end Papers.arxiv_2012_05198
