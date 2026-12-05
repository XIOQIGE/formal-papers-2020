module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahbub Alam, Anish Ghosh, Shucheng Yu,
   "Quantitative Diophantine approximation with congruence conditions", arXiv:2011.06360v2
   (congruence_dio_v2.tex), https://arxiv.org/abs/2011.06360v2,
   DOI: https://doi.org/10.5802/jtnb.1161. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Homogeneous.SLParabolicHaar
public import Papers.arxiv_2011_06360.VolumeAndBalls

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Compactness.Compact

/-!
# Parabolic Perturbation Stability and Perturbed Volume Asymptotics

This module establishes the parabolic perturbation stability of the Diophantine target regions
and the exact volume formulas and asymptotic ratios for the perturbed regions (`arXiv:2011.06360v2`,
Section 3), working under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_06360.lowerPerturbedSet`, `Papers.arxiv_2011_06360.upperPerturbedMainSet`,
  `Papers.arxiv_2011_06360.coreAnnulusSet`, `Papers.arxiv_2011_06360.upperPerturbedSet`:
  perturbed target regions `E_{T, ε}^-`, `E'_{T, ε}`, `C_0`, and `E_{T, ε}^+ = E'_{T, ε} ∪ C_0`.
* `Papers.arxiv_2011_06360.parabolicNbhdAux`, `Papers.arxiv_2011_06360.parabolicNbhd`,
  `Papers.arxiv_2011_06360.lemma_parabolic_perturbation`: open symmetric neighborhoods `H_ε` of
  the identity in `Dynamics.blockLowerParabolic m n` and uniform sandwiching inclusions
  `E_{T, ε}^- ⊆ h E_T ⊆ E_{T, ε}^+` for all `h ∈ H_ε` and `T > 10`.
* `Papers.arxiv_2011_06360.volume_lowerPerturbedSet_eq`,
  `Papers.arxiv_2011_06360.volume_upperPerturbedSet_eq`,
  `Papers.arxiv_2011_06360.tendsto_volume_lowerPerturbedSet_div`,
  `Papers.arxiv_2011_06360.tendsto_volume_upperPerturbedSet_div`,
  `Papers.arxiv_2011_06360.tendsto_volume_lowerPerturbedSet_atTop`,
  `Papers.arxiv_2011_06360.tendsto_volume_upperPerturbedSet_atTop`: exact volumes, divergence,
  and asymptotic volume ratios `(1 + ε)⁻¹ ^ 2` and `(1 + ε) ^ 2` relative to `|E_T|`.

## Source correspondence

* Source: `congruence_dio_v2.tex` (`arXiv:2011.06360v2`)
  - Section 3, Lemma: `parabolicNbhd`, `lemma_parabolic_perturbation`
  - Section 3, Remark (, `(equ:volume2)`): `volume_lowerPerturbedSet_eq`,
    `volume_upperPerturbedSet_eq`, `tendsto_volume_lowerPerturbedSet_div`,
    `tendsto_volume_upperPerturbedSet_div`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_06360

open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped ENNReal Matrix Pointwise

/-! ### Part 1: Perturbed Target Sets `E_{T, ε}^-`, `E'_{T, ε}`, `C_0`, `E_{T, ε}^+` -/

/-- The lower perturbed target region `E_{T, ε}^- ⊆ ℝ^(m + n)`. -/
def lowerPerturbedSet {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T ε : ℝ) : Set (Fin (m + n) → ℝ) :=
  {w | (ν₁ (fun i ↦ w (Fin.castAdd n i))) ^ m <
      (1 + ε)⁻¹ * ψ ((1 + ε) * (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n) ∧
    (3 / 2 : ℝ) ≤ (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n ∧
    (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n < (1 + ε)⁻¹ * T}

/-- Definitional unfolding of `lowerPerturbedSet`. -/
theorem lowerPerturbedSet_def {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T ε : ℝ) :
    lowerPerturbedSet ψ ν₁ ν₂ T ε =
      {w | (ν₁ (fun i ↦ w (Fin.castAdd n i))) ^ m <
          (1 + ε)⁻¹ * ψ ((1 + ε) * (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n) ∧
        (3 / 2 : ℝ) ≤ (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n ∧
        (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n < (1 + ε)⁻¹ * T} := rfl

/-- Membership characterization for `lowerPerturbedSet`. -/
@[simp, grind =]
theorem mem_lowerPerturbedSet_iff {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T ε : ℝ) (w : Fin (m + n) → ℝ) :
    w ∈ lowerPerturbedSet ψ ν₁ ν₂ T ε ↔
      (ν₁ (fun i ↦ w (Fin.castAdd n i))) ^ m <
          (1 + ε)⁻¹ * ψ ((1 + ε) * (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n) ∧
        (3 / 2 : ℝ) ≤ (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n ∧
        (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n < (1 + ε)⁻¹ * T := Iff.rfl

/-- The main outer piece `E'_{T, ε} ⊆ ℝ^(m + n)` of the upper perturbed target region. -/
def upperPerturbedMainSet {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T ε : ℝ) : Set (Fin (m + n) → ℝ) :=
  {w | (ν₁ (fun i ↦ w (Fin.castAdd n i))) ^ m <
      (1 + ε) * ψ ((1 + ε)⁻¹ * (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n) ∧
    (3 / 2 : ℝ) ≤ (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n ∧
    (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n < (1 + ε) * T}

/-- Definitional unfolding of `upperPerturbedMainSet`. -/
theorem upperPerturbedMainSet_def {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T ε : ℝ) :
    upperPerturbedMainSet ψ ν₁ ν₂ T ε =
      {w | (ν₁ (fun i ↦ w (Fin.castAdd n i))) ^ m <
          (1 + ε) * ψ ((1 + ε)⁻¹ * (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n) ∧
        (3 / 2 : ℝ) ≤ (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n ∧
        (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n < (1 + ε) * T} := rfl

/-- Membership characterization for `upperPerturbedMainSet`. -/
@[simp, grind =]
theorem mem_upperPerturbedMainSet_iff {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T ε : ℝ) (w : Fin (m + n) → ℝ) :
    w ∈ upperPerturbedMainSet ψ ν₁ ν₂ T ε ↔
      (ν₁ (fun i ↦ w (Fin.castAdd n i))) ^ m <
          (1 + ε) * ψ ((1 + ε)⁻¹ * (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n) ∧
        (3 / 2 : ℝ) ≤ (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n ∧
        (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n < (1 + ε) * T := Iff.rfl

/-- The compactly supported core annulus `C_0 ⊆ ℝ^(m + n)` absorbing boundary perturbations near
`ν₂(y)^n = 1`. -/
def coreAnnulusSet {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) : Set (Fin (m + n) → ℝ) :=
  {w | (ν₁ (fun i ↦ w (Fin.castAdd n i))) ^ m < 2 * ψ 1 ∧
    (1 / 2 : ℝ) < (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n ∧
    (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n ≤ 3 / 2}

/-- Definitional unfolding of `coreAnnulusSet`. -/
theorem coreAnnulusSet_def {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) :
    coreAnnulusSet ψ ν₁ ν₂ =
      {w | (ν₁ (fun i ↦ w (Fin.castAdd n i))) ^ m < 2 * ψ 1 ∧
        (1 / 2 : ℝ) < (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n ∧
        (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n ≤ 3 / 2} := rfl

/-- Membership characterization for `coreAnnulusSet`. -/
@[simp, grind =]
theorem mem_coreAnnulusSet_iff {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (w : Fin (m + n) → ℝ) :
    w ∈ coreAnnulusSet ψ ν₁ ν₂ ↔
      (ν₁ (fun i ↦ w (Fin.castAdd n i))) ^ m < 2 * ψ 1 ∧
        (1 / 2 : ℝ) < (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n ∧
        (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n ≤ 3 / 2 := Iff.rfl

/-- The upper perturbed target region `E_{T, ε}^+ = E'_{T, ε} ∪ C_0 ⊆ ℝ^(m + n)`. -/
def upperPerturbedSet {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T ε : ℝ) : Set (Fin (m + n) → ℝ) :=
  upperPerturbedMainSet ψ ν₁ ν₂ T ε ∪ coreAnnulusSet ψ ν₁ ν₂

/-- Definitional unfolding of `upperPerturbedSet`. -/
theorem upperPerturbedSet_def {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T ε : ℝ) :
    upperPerturbedSet ψ ν₁ ν₂ T ε =
      upperPerturbedMainSet ψ ν₁ ν₂ T ε ∪ coreAnnulusSet ψ ν₁ ν₂ := rfl

/-- Membership characterization for `upperPerturbedSet`. -/
@[simp, grind =]
theorem mem_upperPerturbedSet_iff {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T ε : ℝ) (w : Fin (m + n) → ℝ) :
    w ∈ upperPerturbedSet ψ ν₁ ν₂ T ε ↔
      w ∈ upperPerturbedMainSet ψ ν₁ ν₂ T ε ∨ w ∈ coreAnnulusSet ψ ν₁ ν₂ := Iff.rfl

private theorem measurable_indicator_of_continuousOn_isClosed {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsClosed s) (hf : ContinuousOn f s) :
    Measurable (s.indicator f) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : s.indicator f ⁻¹' U = (s ∩ f ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then sᶜ else ∅) := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  obtain ⟨V, hV, hVs⟩ := isOpen_induced_iff.mp
    ((continuousOn_iff_continuous_domRestrict.mp hf).isOpen_preimage U hU)
  have h1 : s ∩ f ⁻¹' U = s ∩ V := by
    ext x
    constructor <;> rintro ⟨hx, h⟩
    · exact ⟨hx, by change (⟨x, hx⟩ : s) ∈ Subtype.val ⁻¹' V; rwa [hVs]⟩
    · exact ⟨hx, by change (⟨x, hx⟩ : s) ∈ s.domRestrict f ⁻¹' U; rwa [← hVs]⟩
  rw [hpre, h1]
  refine (hs.measurableSet.inter hV.measurableSet).union ?_
  split_ifs
  · exact hs.measurableSet.compl
  · exact MeasurableSet.empty

private theorem rpow_nat_lt_iff {a b : ℝ} {ℓ : ℕ} (ha : 0 ≤ a) (hb : 0 < b) (hℓ : 1 ≤ ℓ) :
    a ^ ℓ < b ↔ a < b ^ ((ℓ : ℝ)⁻¹) := by
  have hℓ0 : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have hpow : (b ^ ((ℓ : ℝ)⁻¹)) ^ (ℓ : ℝ) = b := by
    rw [← Real.rpow_mul hb.le, inv_mul_cancel₀ hℓ0.ne', Real.rpow_one]
  rw [← Real.rpow_natCast a ℓ, ← hpow, Real.rpow_lt_rpow_iff ha (Real.rpow_nonneg hb.le _) hℓ0,
    hpow]

private theorem measurableSet_radial_band {m n : ℕ}
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ))
    {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    MeasurableSet {w : Fin (m + n) → ℝ |
      (ν₁ (fun i ↦ w (Fin.castAdd n i))) ^ m < f ((ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n) ∧
      a ≤ (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n ∧
      (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n < b} := by
  let f' : ℝ → ℝ := (Set.Icc a b).indicator f
  have hf' : Measurable f' := measurable_indicator_of_continuousOn_isClosed isClosed_Icc hf
  have hν₁ : Measurable fun w : Fin (m + n) → ℝ ↦ (ν₁ (fun i ↦ w (Fin.castAdd n i))) ^ m :=
    (((continuous_of_seminorm ν₁).comp
      (continuous_pi fun i ↦ continuous_apply (Fin.castAdd n i))).pow m).measurable
  have hν₂ : Measurable fun w : Fin (m + n) → ℝ ↦ (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n :=
    (((continuous_of_seminorm ν₂).comp
      (continuous_pi fun j ↦ continuous_apply (Fin.natAdd m j))).pow n).measurable
  have hset : {w : Fin (m + n) → ℝ |
        (ν₁ (fun i ↦ w (Fin.castAdd n i))) ^ m < f ((ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n) ∧
        a ≤ (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n ∧
        (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n < b} =
      {w | (ν₁ (fun i ↦ w (Fin.castAdd n i))) ^ m < f' ((ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n)} ∩
        ({w | a ≤ (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n} ∩
          {w | (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n < b}) := by
    ext w
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor <;> rintro ⟨h1, h2, h3⟩
    · exact ⟨by rwa [show f' _ = f _ from
        Set.indicator_of_mem (s := Set.Icc a b) ⟨h2, h3.le⟩ f], h2, h3⟩
    · exact ⟨by rwa [show f' _ = f _ from
        Set.indicator_of_mem (s := Set.Icc a b) ⟨h2, h3.le⟩ f] at h1, h2, h3⟩
  rw [hset]
  exact (measurableSet_lt hν₁ (hf'.comp hν₂)).inter
    ((measurableSet_le measurable_const hν₂).inter (measurableSet_lt hν₂ measurable_const))

private theorem isBounded_of_norm_bounds {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    (B₁ B₂ : ℝ) {S : Set (Fin (m + n) → ℝ)}
    (hS : ∀ w ∈ S, (ν₁ (fun i ↦ w (Fin.castAdd n i))) ^ m < B₁ ∧
      (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n < B₂) :
    Bornology.IsBounded S := by
  obtain ⟨R, hR⟩ := ((isBounded_normBall ν₁ hν₁ ((max B₁ 1) ^ ((m : ℝ)⁻¹))).prod
    (isBounded_normBall ν₂ hν₂ ((max B₂ 1) ^ ((n : ℝ)⁻¹)))).subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : Fin (m + n) → ℝ)) (r := R)).subset fun w hw ↦ ?_
  have hp : (finAppendHomeomorph m n).symm w ∈
      normBall ν₁ ((max B₁ 1) ^ ((m : ℝ)⁻¹)) ×ˢ normBall ν₂ ((max B₂ 1) ^ ((n : ℝ)⁻¹)) :=
    ⟨(rpow_nat_lt_iff (apply_nonneg ν₁ _) (lt_of_lt_of_le one_pos (le_max_right B₁ 1)) hm).mp
        ((hS w hw).1.trans_le (le_max_left B₁ 1)),
      (rpow_nat_lt_iff (apply_nonneg ν₂ _) (lt_of_lt_of_le one_pos (le_max_right B₂ 1)) hn).mp
        ((hS w hw).2.trans_le (le_max_left B₂ 1))⟩
  have hnorm : ‖(finAppendHomeomorph m n).symm w‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hp
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hnorm)).mpr fun k ↦
    Fin.addCases (fun i ↦ (norm_le_pi_norm (fun i' ↦ w (Fin.castAdd n i')) i).trans
        ((le_max_left _ _).trans hnorm))
      (fun j ↦ (norm_le_pi_norm (fun j' ↦ w (Fin.natAdd m j')) j).trans
        ((le_max_right _ _).trans hnorm)) k

/-- `lowerPerturbedSet` is measurable whenever `ψ` is continuous on `[1, ∞)` and `0 ≤ ε`. -/
theorem measurableSet_lowerPerturbedSet {m n : ℕ} {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ))
    (T : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    MeasurableSet (lowerPerturbedSet ψ ν₁ ν₂ T ε) :=
  measurableSet_radial_band ν₁ ν₂ (continuousOn_const.mul
    (hψ_cont.comp (continuousOn_const.mul continuousOn_id) fun r hr ↦ by
      change 1 ≤ (1 + ε) * r; nlinarith [hr.1]))

/-- `coreAnnulusSet` is measurable. -/
theorem measurableSet_coreAnnulusSet {m n : ℕ} (ψ : ℝ → ℝ)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ)) :
    MeasurableSet (coreAnnulusSet ψ ν₁ ν₂) := by
  have hν₁ : Measurable fun w : Fin (m + n) → ℝ ↦ (ν₁ (fun i ↦ w (Fin.castAdd n i))) ^ m :=
    (((continuous_of_seminorm ν₁).comp
      (continuous_pi fun i ↦ continuous_apply (Fin.castAdd n i))).pow m).measurable
  have hν₂ : Measurable fun w : Fin (m + n) → ℝ ↦ (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n :=
    (((continuous_of_seminorm ν₂).comp
      (continuous_pi fun j ↦ continuous_apply (Fin.natAdd m j))).pow n).measurable
  exact (measurableSet_lt hν₁ measurable_const).inter
    ((measurableSet_lt measurable_const hν₂).inter (measurableSet_le hν₂ measurable_const))

/-- `upperPerturbedMainSet` is measurable whenever `ψ` is continuous on `[1, ∞)` and
`0 ≤ ε ≤ 1 / 2`. -/
theorem measurableSet_upperPerturbedMainSet {m n : ℕ} {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ))
    (T : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    MeasurableSet (upperPerturbedMainSet ψ ν₁ ν₂ T ε) :=
  measurableSet_radial_band ν₁ ν₂ (continuousOn_const.mul
    (hψ_cont.comp (continuousOn_const.mul continuousOn_id) fun r hr ↦ by
      change 1 ≤ (1 + ε)⁻¹ * r
      rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]; linarith [hr.1]))

/-- `upperPerturbedSet` is measurable whenever `ψ` is continuous on `[1, ∞)` and
`0 ≤ ε ≤ 1 / 2`. -/
theorem measurableSet_upperPerturbedSet {m n : ℕ} {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ))
    (T : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    MeasurableSet (upperPerturbedSet ψ ν₁ ν₂ T ε) :=
  (measurableSet_upperPerturbedMainSet hψ_cont ν₁ ν₂ T hε0 hε1).union
    (measurableSet_coreAnnulusSet ψ ν₁ ν₂)

/-- `lowerPerturbedSet` is bounded when `1 ≤ m`, `1 ≤ n`, `ψ` is non-increasing on `[1, ∞)`,
`ν₁, ν₂` are positive-definite, and `0 ≤ ε`. -/
theorem isBounded_lowerPerturbedSet {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    (T : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    Bornology.IsBounded (lowerPerturbedSet ψ ν₁ ν₂ T ε) := by
  refine isBounded_of_norm_bounds hm hn ν₁ hν₁ ν₂ hν₂ ((1 + ε)⁻¹ * ψ 1) ((1 + ε)⁻¹ * T) ?_
  rintro w ⟨h1, h2, h3⟩
  have harg : 1 ≤ (1 + ε) * (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n := by nlinarith
  exact ⟨h1.trans_le (mul_le_mul_of_nonneg_left
    (hψ_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr harg) harg)
    (inv_nonneg.mpr (by linarith))), h3⟩

/-- `coreAnnulusSet` is bounded when `1 ≤ m`, `1 ≤ n`, and `ν₁, ν₂` are positive-definite. -/
theorem isBounded_coreAnnulusSet {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (ψ : ℝ → ℝ)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0) :
    Bornology.IsBounded (coreAnnulusSet ψ ν₁ ν₂) :=
  isBounded_of_norm_bounds hm hn ν₁ hν₁ ν₂ hν₂ (2 * ψ 1) 2 fun _ ⟨h1, _, h3⟩ ↦ ⟨h1, by linarith⟩

/-- `upperPerturbedMainSet` is bounded when `1 ≤ m`, `1 ≤ n`, `ψ` is non-increasing on `[1, ∞)`,
`ν₁, ν₂` are positive-definite, and `0 ≤ ε ≤ 1 / 2`. -/
theorem isBounded_upperPerturbedMainSet {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    (T : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    Bornology.IsBounded (upperPerturbedMainSet ψ ν₁ ν₂ T ε) := by
  refine isBounded_of_norm_bounds hm hn ν₁ hν₁ ν₂ hν₂ ((1 + ε) * ψ 1) ((1 + ε) * T) ?_
  rintro w ⟨h1, h2, h3⟩
  have harg : 1 ≤ (1 + ε)⁻¹ * (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n := by
    rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
  exact ⟨h1.trans_le (mul_le_mul_of_nonneg_left
    (hψ_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr harg) harg) (by linarith)), h3⟩

/-- `upperPerturbedSet` is bounded when `1 ≤ m`, `1 ≤ n`, `ψ` is non-increasing on `[1, ∞)`,
`ν₁, ν₂` are positive-definite, and `0 ≤ ε ≤ 1 / 2`. -/
theorem isBounded_upperPerturbedSet {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    (T : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    Bornology.IsBounded (upperPerturbedSet ψ ν₁ ν₂ T ε) :=
  (isBounded_upperPerturbedMainSet hm hn hψ_anti ν₁ hν₁ ν₂ hν₂ T hε0 hε1).union
    (isBounded_coreAnnulusSet hm hn ψ ν₁ hν₁ ν₂ hν₂)

/-- The origin does not belong to `lowerPerturbedSet` whenever `1 ≤ n`. -/
theorem zero_notMem_lowerPerturbedSet {m n : ℕ} (hn : 1 ≤ n) (ψ : ℝ → ℝ)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T ε : ℝ) :
    (0 : Fin (m + n) → ℝ) ∉ lowerPerturbedSet ψ ν₁ ν₂ T ε := fun h ↦ by
  have h1 : (3 / 2 : ℝ) ≤ (ν₂ 0) ^ n := h.2.1
  rw [map_zero, zero_pow (by omega)] at h1; linarith

/-- The origin does not belong to `coreAnnulusSet` whenever `1 ≤ n`. -/
theorem zero_notMem_coreAnnulusSet {m n : ℕ} (hn : 1 ≤ n) (ψ : ℝ → ℝ)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ)) :
    (0 : Fin (m + n) → ℝ) ∉ coreAnnulusSet ψ ν₁ ν₂ := fun h ↦ by
  have h1 : (1 / 2 : ℝ) < (ν₂ 0) ^ n := h.2.1
  rw [map_zero, zero_pow (by omega)] at h1; linarith

/-- The origin does not belong to `upperPerturbedMainSet` whenever `1 ≤ n`. -/
theorem zero_notMem_upperPerturbedMainSet {m n : ℕ} (hn : 1 ≤ n) (ψ : ℝ → ℝ)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T ε : ℝ) :
    (0 : Fin (m + n) → ℝ) ∉ upperPerturbedMainSet ψ ν₁ ν₂ T ε := fun h ↦ by
  have h1 : (3 / 2 : ℝ) ≤ (ν₂ 0) ^ n := h.2.1
  rw [map_zero, zero_pow (by omega)] at h1; linarith

/-- The origin does not belong to `upperPerturbedSet` whenever `1 ≤ n`. -/
theorem zero_notMem_upperPerturbedSet {m n : ℕ} (hn : 1 ≤ n) (ψ : ℝ → ℝ)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ)) (T ε : ℝ) :
    (0 : Fin (m + n) → ℝ) ∉ upperPerturbedSet ψ ν₁ ν₂ T ε := fun h ↦
  h.elim (zero_notMem_upperPerturbedMainSet hn ψ ν₁ ν₂ T ε)
    (zero_notMem_coreAnnulusSet hn ψ ν₁ ν₂)

/-- `lowerPerturbedSet` is monotone in `T` whenever `0 ≤ ε`. -/
theorem lowerPerturbedSet_mono {m n : ℕ} (ψ : ℝ → ℝ)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ)) {ε : ℝ} (hε : 0 ≤ ε) :
    Monotone (fun T ↦ lowerPerturbedSet ψ ν₁ ν₂ T ε) :=
  fun _ _ hT _ hw ↦ ⟨hw.1, hw.2.1,
    hw.2.2.trans_le (mul_le_mul_of_nonneg_left hT (inv_nonneg.mpr (by linarith)))⟩

/-- `upperPerturbedMainSet` is monotone in `T` whenever `0 ≤ ε`. -/
theorem upperPerturbedMainSet_mono {m n : ℕ} (ψ : ℝ → ℝ)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ)) {ε : ℝ} (hε : 0 ≤ ε) :
    Monotone (fun T ↦ upperPerturbedMainSet ψ ν₁ ν₂ T ε) :=
  fun _ _ hT _ hw ↦ ⟨hw.1, hw.2.1, hw.2.2.trans_le (mul_le_mul_of_nonneg_left hT (by linarith))⟩

/-- `upperPerturbedSet` is monotone in `T` whenever `0 ≤ ε`. -/
theorem upperPerturbedSet_mono {m n : ℕ} (ψ : ℝ → ℝ)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ)) {ε : ℝ} (hε : 0 ≤ ε) :
    Monotone (fun T ↦ upperPerturbedSet ψ ν₁ ν₂ T ε) :=
  fun _ _ hT ↦ Set.union_subset_union_left _ (upperPerturbedMainSet_mono ψ ν₁ ν₂ hε hT)

/-! ### Part 2: Parabolic Perturbation Stability -/

/-- Auxiliary one-sided open neighborhood `\tilde{H}_ε` of the identity in
`Dynamics.blockLowerParabolic m n` defined by strict operator-norm bounds on the blocks
`α`, `γ`, and `β`. -/
def parabolicNbhdAux {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (ε : ℝ) : Set (Dynamics.blockLowerParabolic m n) :=
  {h |
    (∀ x : Fin m → ℝ, ν₁ x = 1 →
      (ν₁ ((Dynamics.blockLowerParabolicAlpha h) *ᵥ x)) ^ m < 1 + ε / 2) ∧
    (∀ y : Fin n → ℝ, ν₂ y = 1 →
      (ν₂ ((Dynamics.blockLowerParabolicGamma h) *ᵥ y)) ^ n < 1 + ε / 2) ∧
    (∀ x : Fin m → ℝ, ν₁ x = 1 →
      ν₂ ((Dynamics.blockLowerParabolicBeta h) *ᵥ x) <
        ε / (4 * (n : ℝ) * (ψ 1) ^ ((m : ℝ)⁻¹)))}

/-- Definitional unfolding of `parabolicNbhdAux`. -/
theorem parabolicNbhdAux_def {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (ε : ℝ) :
    parabolicNbhdAux ψ ν₁ ν₂ ε =
      {h |
        (∀ x : Fin m → ℝ, ν₁ x = 1 →
          (ν₁ ((Dynamics.blockLowerParabolicAlpha h) *ᵥ x)) ^ m < 1 + ε / 2) ∧
        (∀ y : Fin n → ℝ, ν₂ y = 1 →
          (ν₂ ((Dynamics.blockLowerParabolicGamma h) *ᵥ y)) ^ n < 1 + ε / 2) ∧
        (∀ x : Fin m → ℝ, ν₁ x = 1 →
          ν₂ ((Dynamics.blockLowerParabolicBeta h) *ᵥ x) <
            ε / (4 * (n : ℝ) * (ψ 1) ^ ((m : ℝ)⁻¹)))} := rfl

/-- Membership characterization for `parabolicNbhdAux`. -/
@[simp, grind =]
theorem mem_parabolicNbhdAux_iff {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (ε : ℝ) (h : Dynamics.blockLowerParabolic m n) :
    h ∈ parabolicNbhdAux ψ ν₁ ν₂ ε ↔
      (∀ x : Fin m → ℝ, ν₁ x = 1 →
        (ν₁ ((Dynamics.blockLowerParabolicAlpha h) *ᵥ x)) ^ m < 1 + ε / 2) ∧
      (∀ y : Fin n → ℝ, ν₂ y = 1 →
        (ν₂ ((Dynamics.blockLowerParabolicGamma h) *ᵥ y)) ^ n < 1 + ε / 2) ∧
      (∀ x : Fin m → ℝ, ν₁ x = 1 →
        ν₂ ((Dynamics.blockLowerParabolicBeta h) *ᵥ x) <
          ε / (4 * (n : ℝ) * (ψ 1) ^ ((m : ℝ)⁻¹))) := Iff.rfl

/-- The symmetric open neighborhood `H_ε = \tilde{H}_ε ∩ \tilde{H}_ε⁻¹` of the identity in
`Dynamics.blockLowerParabolic m n`. -/
def parabolicNbhd {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (ε : ℝ) : Set (Dynamics.blockLowerParabolic m n) :=
  parabolicNbhdAux ψ ν₁ ν₂ ε ∩ (Inv.inv ⁻¹' parabolicNbhdAux ψ ν₁ ν₂ ε)

/-- Definitional unfolding of `parabolicNbhd`. -/
theorem parabolicNbhd_def {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (ε : ℝ) :
    parabolicNbhd ψ ν₁ ν₂ ε =
      parabolicNbhdAux ψ ν₁ ν₂ ε ∩ (Inv.inv ⁻¹' parabolicNbhdAux ψ ν₁ ν₂ ε) := rfl

/-- Membership characterization for `parabolicNbhd`. -/
@[simp, grind =]
theorem mem_parabolicNbhd_iff {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (ε : ℝ) (h : Dynamics.blockLowerParabolic m n) :
    h ∈ parabolicNbhd ψ ν₁ ν₂ ε ↔
      h ∈ parabolicNbhdAux ψ ν₁ ν₂ ε ∧ h⁻¹ ∈ parabolicNbhdAux ψ ν₁ ν₂ ε := Iff.rfl

/-- `parabolicNbhd` is symmetric under group inversion. -/
theorem inv_mem_parabolicNbhd_iff {m n : ℕ} (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (ε : ℝ) (h : Dynamics.blockLowerParabolic m n) :
    h⁻¹ ∈ parabolicNbhd ψ ν₁ ν₂ ε ↔ h ∈ parabolicNbhd ψ ν₁ ν₂ ε := by
  simp only [mem_parabolicNbhd_iff, inv_inv, and_comm]

private theorem isCompact_unitSphere_seminorm {ℓ : ℕ} (ν : Seminorm ℝ (Fin ℓ → ℝ))
    (hν : ∀ x, ν x = 0 → x = 0) :
    IsCompact {x : Fin ℓ → ℝ | ν x = 1} := by
  obtain ⟨c₁, _, hc₁, _, hle⟩ := norm_equiv_piNorm ν hν
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_singleton.preimage (continuous_of_seminorm ν))
    ((Metric.isBounded_closedBall (x := (0 : Fin ℓ → ℝ)) (r := c₁⁻¹)).subset fun x hx ↦ ?_)
  rw [Metric.mem_closedBall, dist_zero_right, inv_eq_one_div, le_div_iff₀' hc₁]
  simpa [Set.mem_ofPred_eq.mp hx] using (hle x).1

private theorem isOpen_setOf_forall_lt_of_isCompact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {S : Set Y} (hS : IsCompact S) {f : X × Y → ℝ}
    (hf : Continuous f) (c : ℝ) :
    IsOpen {x : X | ∀ y ∈ S, f (x, y) < c} := by
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  have hsub : ({x₀} : Set X) ×ˢ S ⊆ {p : X × Y | f p < c} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩; change x = x₀ at hx; rw [hx]; exact hx₀ y hy
  obtain ⟨V, W, hV, _, hxV, hSW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hS (isOpen_lt hf continuous_const) hsub
  exact Filter.mem_of_superset (hV.mem_nhds (hxV rfl)) fun x hx y hy ↦ hVW ⟨hx, hSW hy⟩

private theorem continuous_mulVec_eval {k l : ℕ} :
    Continuous (fun p : Matrix (Fin k) (Fin l) ℝ × (Fin l → ℝ) ↦ p.1 *ᵥ p.2) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun p : Matrix (Fin k) (Fin l) ℝ × (Fin l → ℝ) ↦ ∑ j : Fin l, p.1 i j * p.2 j
  have hsum : ∀ s : Finset (Fin l),
      Continuous fun p : Matrix (Fin k) (Fin l) ℝ × (Fin l → ℝ) ↦ ∑ j ∈ s, p.1 i j * p.2 j := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (((continuous_apply_apply i a).comp continuous_fst).mul
        ((continuous_apply a).comp continuous_snd)).add ih
  exact hsum Finset.univ

private theorem continuous_blockLowerParabolic_val {m n : ℕ} :
    Continuous (fun h : Dynamics.blockLowerParabolic m n ↦ h.1.1) :=
  (continuous_subtype_val :
      Continuous (fun g : Matrix.SpecialLinearGroup (Fin (m + n)) ℝ ↦ g.1)).comp
    continuous_subtype_val

/-- `parabolicNbhdAux` is open in `Dynamics.blockLowerParabolic m n` when `ν₁, ν₂` are
positive-definite. -/
theorem isOpen_parabolicNbhdAux {m n : ℕ} (ψ : ℝ → ℝ)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0) (ε : ℝ) :
    IsOpen (parabolicNbhdAux ψ ν₁ ν₂ ε) := by
  have hα_c : Continuous (Dynamics.blockLowerParabolicAlpha (m := m) (n := n)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp_rw [Dynamics.blockLowerParabolicAlpha_apply]
      exact (continuous_apply_apply (Fin.castAdd n i) (Fin.castAdd n j)).comp
        continuous_blockLowerParabolic_val
  have hβ_c : Continuous (Dynamics.blockLowerParabolicBeta (m := m) (n := n)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp_rw [Dynamics.blockLowerParabolicBeta_apply]
      exact (continuous_apply_apply (Fin.natAdd m i) (Fin.castAdd n j)).comp
        continuous_blockLowerParabolic_val
  have hγ_c : Continuous (Dynamics.blockLowerParabolicGamma (m := m) (n := n)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp_rw [Dynamics.blockLowerParabolicGamma_apply]
      exact (continuous_apply_apply (Fin.natAdd m i) (Fin.natAdd m j)).comp
        continuous_blockLowerParabolic_val
  have hα : Continuous fun p : Dynamics.blockLowerParabolic m n × (Fin m → ℝ) ↦
      (ν₁ ((Dynamics.blockLowerParabolicAlpha p.1) *ᵥ p.2)) ^ m :=
    ((continuous_of_seminorm ν₁).comp
      (continuous_mulVec_eval.comp ((hα_c.comp continuous_fst).prodMk continuous_snd))).pow m
  have hγ : Continuous fun p : Dynamics.blockLowerParabolic m n × (Fin n → ℝ) ↦
      (ν₂ ((Dynamics.blockLowerParabolicGamma p.1) *ᵥ p.2)) ^ n :=
    ((continuous_of_seminorm ν₂).comp
      (continuous_mulVec_eval.comp ((hγ_c.comp continuous_fst).prodMk continuous_snd))).pow n
  have hβ : Continuous fun p : Dynamics.blockLowerParabolic m n × (Fin m → ℝ) ↦
      ν₂ ((Dynamics.blockLowerParabolicBeta p.1) *ᵥ p.2) :=
    (continuous_of_seminorm ν₂).comp
      (continuous_mulVec_eval.comp ((hβ_c.comp continuous_fst).prodMk continuous_snd))
  exact (isOpen_setOf_forall_lt_of_isCompact (isCompact_unitSphere_seminorm ν₁ hν₁) hα
      (1 + ε / 2)).inter
    ((isOpen_setOf_forall_lt_of_isCompact (isCompact_unitSphere_seminorm ν₂ hν₂) hγ
        (1 + ε / 2)).inter
      (isOpen_setOf_forall_lt_of_isCompact (isCompact_unitSphere_seminorm ν₁ hν₁) hβ
        (ε / (4 * (n : ℝ) * (ψ 1) ^ ((m : ℝ)⁻¹)))))

/-- `parabolicNbhd` is open in `Dynamics.blockLowerParabolic m n` when `ν₁, ν₂` are
positive-definite. -/
theorem isOpen_parabolicNbhd {m n : ℕ} (ψ : ℝ → ℝ)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0) (ε : ℝ) :
    IsOpen (parabolicNbhd ψ ν₁ ν₂ ε) :=
  (isOpen_parabolicNbhdAux ψ ν₁ hν₁ ν₂ hν₂ ε).inter
    ((isOpen_parabolicNbhdAux ψ ν₁ hν₁ ν₂ hν₂ ε).preimage continuous_inv)

/-- The identity element belongs to `parabolicNbhdAux` whenever `1 ≤ n`, `0 < ψ 1`,
and `0 < ε`. -/
theorem one_mem_parabolicNbhdAux {m n : ℕ} (hn : 1 ≤ n) {ψ : ℝ → ℝ} (hψ1 : 0 < ψ 1)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    (1 : Dynamics.blockLowerParabolic m n) ∈ parabolicNbhdAux ψ ν₁ ν₂ ε := by
  have hα : Dynamics.blockLowerParabolicAlpha (1 : Dynamics.blockLowerParabolic m n) = 1 := by
    ext i j; simp [Dynamics.blockLowerParabolicAlpha_apply, Matrix.one_apply]
  have hγ : Dynamics.blockLowerParabolicGamma (1 : Dynamics.blockLowerParabolic m n) = 1 := by
    ext i j; simp [Dynamics.blockLowerParabolicGamma_apply, Matrix.one_apply]
  have hβ : Dynamics.blockLowerParabolicBeta (1 : Dynamics.blockLowerParabolic m n) = 0 := by
    ext i j
    have hne : Fin.natAdd m i ≠ Fin.castAdd n j := fun h ↦ by
      have hv := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
    simp [Dynamics.blockLowerParabolicBeta_apply, Matrix.one_apply_ne hne]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_, fun x _ ↦ ?_⟩
  · rw [hα, Matrix.one_mulVec, hx, one_pow]; linarith
  · rw [hγ, Matrix.one_mulVec, hy, one_pow]; linarith
  · rw [hβ, Matrix.zero_mulVec, map_zero]; positivity

/-- The identity element belongs to `parabolicNbhd` whenever `1 ≤ n`, `0 < ψ 1`, and `0 < ε`. -/
theorem one_mem_parabolicNbhd {m n : ℕ} (hn : 1 ≤ n) {ψ : ℝ → ℝ} (hψ1 : 0 < ψ 1)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    (1 : Dynamics.blockLowerParabolic m n) ∈ parabolicNbhd ψ ν₁ ν₂ ε :=
  let h1 := one_mem_parabolicNbhdAux hn hψ1 ν₁ ν₂ hε; ⟨h1, by simpa using h1⟩

private theorem seminorm_mulVec_le_of_sphere {k l : ℕ}
    {ν₁ : Seminorm ℝ (Fin l → ℝ)} (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    {ν₂ : Seminorm ℝ (Fin k → ℝ)} {A : Matrix (Fin k) (Fin l) ℝ} {C : ℝ}
    (hA : ∀ x, ν₁ x = 1 → ν₂ (A *ᵥ x) < C) (x : Fin l → ℝ) :
    ν₂ (A *ᵥ x) ≤ C * ν₁ x := by
  by_cases hx : x = 0
  · subst hx; rw [Matrix.mulVec_zero, map_zero, map_zero, mul_zero]
  · have hpos : 0 < ν₁ x := lt_of_le_of_ne (apply_nonneg ν₁ x) (fun h0 ↦ hx (hν₁ x h0.symm))
    have hu : ν₁ ((ν₁ x)⁻¹ • x) = 1 := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    have hlt := hA ((ν₁ x)⁻¹ • x) hu
    rw [Matrix.mulVec_smul, map_smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos)] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hpos
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm] at hmul
    exact hmul.le

private theorem blockLowerParabolicGamma_inv_mulVec {m n : ℕ}
    (h : Dynamics.blockLowerParabolic m n) (y : Fin n → ℝ) :
    (Dynamics.blockLowerParabolicGamma h⁻¹) *ᵥ ((Dynamics.blockLowerParabolicGamma h) *ᵥ y) =
      y := by
  have hmul : h⁻¹.1.1 * h.1.1 = 1 := by
    have h1 := congrArg (fun g : Dynamics.blockLowerParabolic m n ↦ g.1.1) (inv_mul_cancel h)
    simpa only [Subgroup.coe_mul, Subgroup.coe_one, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_one] using h1
  have hact : h⁻¹.1.1 *ᵥ (h.1.1 *ᵥ Fin.append (0 : Fin m → ℝ) y) =
      Fin.append (0 : Fin m → ℝ) y := by rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  rw [Dynamics.blockLowerParabolic_mulVec_append, Matrix.mulVec_zero, Matrix.mulVec_zero,
    zero_add, Dynamics.blockLowerParabolic_mulVec_append, Matrix.mulVec_zero, Matrix.mulVec_zero,
    zero_add] at hact
  funext j; simpa [Fin.append_right] using congrFun hact (Fin.natAdd m j)

private theorem parabolic_block_bounds {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ1 : 0 < ψ 1)
    {ν₁ : Seminorm ℝ (Fin m → ℝ)} (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    {ν₂ : Seminorm ℝ (Fin n → ℝ)} (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    {ε : ℝ} (hε : 0 < ε) {h : Dynamics.blockLowerParabolic m n}
    (hh : h ∈ parabolicNbhd ψ ν₁ ν₂ ε) {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hx : ν₁ x < (ψ 1) ^ ((m : ℝ)⁻¹)) :
    (ν₁ ((Dynamics.blockLowerParabolicAlpha h) *ᵥ x)) ^ m ≤ (1 + ε / 2) * (ν₁ x) ^ m ∧
    ν₂ ((Dynamics.blockLowerParabolicGamma h) *ᵥ y) ≤ (1 + ε / 2) ^ ((n : ℝ)⁻¹) * ν₂ y ∧
    (1 + ε / 2) ^ (-(n : ℝ)⁻¹) * ν₂ y ≤ ν₂ ((Dynamics.blockLowerParabolicGamma h) *ᵥ y) ∧
    ν₂ ((Dynamics.blockLowerParabolicBeta h) *ᵥ x) < ε / (4 * (n : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1ε : 0 < 1 + ε / 2 := by linarith
  have hα : (ν₁ ((Dynamics.blockLowerParabolicAlpha h) *ᵥ x)) ^ m ≤ (1 + ε / 2) * (ν₁ x) ^ m := by
    have h1 := seminorm_mulVec_le_of_sphere hν₁ (fun u hu ↦
      (rpow_nat_lt_iff (apply_nonneg ν₁ _) h1ε hm).mp (hh.1.1 u hu)) x
    have h2 := pow_le_pow_left₀ (apply_nonneg ν₁ _) h1 m
    rw [mul_pow, ← Real.rpow_natCast ((1 + ε / 2) ^ ((m : ℝ)⁻¹)), ← Real.rpow_mul h1ε.le,
      inv_mul_cancel₀ hm_pos.ne', Real.rpow_one] at h2
    exact h2
  have hγ_up : ∀ g ∈ parabolicNbhdAux ψ ν₁ ν₂ ε, ∀ z,
      ν₂ ((Dynamics.blockLowerParabolicGamma g) *ᵥ z) ≤ (1 + ε / 2) ^ ((n : ℝ)⁻¹) * ν₂ z :=
    fun g hg z ↦ seminorm_mulVec_le_of_sphere hν₂
      (fun u hu ↦ (rpow_nat_lt_iff (apply_nonneg ν₂ _) h1ε hn).mp (hg.2.1 u hu)) z
  have hγ_lo : (1 + ε / 2) ^ (-(n : ℝ)⁻¹) * ν₂ y ≤
      ν₂ ((Dynamics.blockLowerParabolicGamma h) *ᵥ y) := by
    have hstep := hγ_up h⁻¹ hh.2 ((Dynamics.blockLowerParabolicGamma h) *ᵥ y)
    rw [blockLowerParabolicGamma_inv_mulVec] at hstep
    have hinv_pos : 0 < (1 + ε / 2) ^ ((n : ℝ)⁻¹) := Real.rpow_pos_of_pos h1ε _
    rw [Real.rpow_neg h1ε.le]
    have hmul := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hinv_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hinv_pos.ne', one_mul] at hmul
  have hβ : ν₂ ((Dynamics.blockLowerParabolicBeta h) *ᵥ x) < ε / (4 * (n : ℝ)) := by
    have hC_pos : 0 < ε / (4 * (n : ℝ) * (ψ 1) ^ ((m : ℝ)⁻¹)) := by positivity
    have h1 := seminorm_mulVec_le_of_sphere hν₁ hh.1.2.2 x
    have h2 := mul_lt_mul_of_pos_left hx hC_pos
    have h3 : (ε / (4 * (n : ℝ) * (ψ 1) ^ ((m : ℝ)⁻¹))) * (ψ 1) ^ ((m : ℝ)⁻¹) =
        ε / (4 * (n : ℝ)) := by
      have hψ_ne : (ψ 1) ^ ((m : ℝ)⁻¹) ≠ 0 := (Real.rpow_pos_of_pos hψ1 _).ne'
      field_simp [hψ_ne]
    exact h1.trans_lt (h3 ▸ h2)
  exact ⟨hα, hγ_up h hh.1 y, hγ_lo, hβ⟩

private theorem exists_perturbation_threshold {n : ℕ} (hn : 1 ≤ n) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 / 2 ∧
      ∀ ε, 0 < ε → ε < c₀ →
        (1 + ε / 2) ^ ((n : ℝ)⁻¹) + ε / (4 * (n : ℝ)) < (1 + ε) ^ ((n : ℝ)⁻¹) ∧
        (2 : ℝ) ^ (-(n : ℝ)⁻¹) < (1 + ε / 2) ^ (-(n : ℝ)⁻¹) - ε / (4 * (n : ℝ)) ∧
        1 ≤ ((3 / 2 : ℝ) / (1 + ε / 2)) ^ ((n : ℝ)⁻¹) - ε / (4 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let f : ℝ → ℝ := fun t ↦
    (1 + t) ^ ((n : ℝ)⁻¹) - (1 + t / 2) ^ ((n : ℝ)⁻¹) - t / (4 * (n : ℝ))
  have hf_deriv : HasDerivAt f (1 / (4 * (n : ℝ))) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ ((n : ℝ)⁻¹)) ((n : ℝ)⁻¹) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const
        (p := (n : ℝ)⁻¹) (Or.inl (by norm_num))
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t / 2) ^ ((n : ℝ)⁻¹)) ((n : ℝ)⁻¹ * (1 / 2)) 0 := by
      have ha : HasDerivAt (fun t : ℝ ↦ 1 + t / 2) (1 / 2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).const_add 1
      simpa [mul_comm] using ha.rpow_const (p := (n : ℝ)⁻¹) (Or.inl (by norm_num))
    have h3 : HasDerivAt (fun t : ℝ ↦ t / (4 * (n : ℝ))) (1 / (4 * (n : ℝ))) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const (4 * (n : ℝ))
    convert (h1.sub h2).sub h3 using 1; field_simp; ring
  have hev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < slope f 0 ε :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hf_deriv).2.eventually
      (Ioi_mem_nhds (by positivity))
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev1)
  let g : ℝ → ℝ := fun t ↦ (1 + t / 2) ^ (-(n : ℝ)⁻¹) - t / (4 * (n : ℝ))
  have hg_cont : ContinuousAt g 0 :=
    ((continuousAt_const.add (continuousAt_id.div_const 2)).rpow_const
      (Or.inl (by norm_num))).sub (continuousAt_id.div_const (4 * (n : ℝ)))
  have hg0 : (2 : ℝ) ^ (-(n : ℝ)⁻¹) < g 0 := by
    simpa [g] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (neg_lt_zero.mpr (inv_pos.mpr hn_pos))
  obtain ⟨c₂, hc₂_pos, hc₂⟩ :=
    Metric.eventually_nhds_iff.mp (hg_cont.eventually (Ioi_mem_nhds hg0))
  let k : ℝ → ℝ := fun t ↦ ((3 / 2 : ℝ) / (1 + t / 2)) ^ ((n : ℝ)⁻¹) - t / (4 * (n : ℝ))
  have hk_cont : ContinuousAt k 0 :=
    ((continuousAt_const.div (continuousAt_const.add (continuousAt_id.div_const 2))
      (by norm_num)).rpow_const (Or.inl (by norm_num))).sub
      (continuousAt_id.div_const (4 * (n : ℝ)))
  have hk0 : 1 < k 0 := by
    simpa [k] using Real.one_lt_rpow (by norm_num : (1 : ℝ) < 3 / 2) (inv_pos.mpr hn_pos)
  obtain ⟨c₃, hc₃_pos, hc₃⟩ :=
    Metric.eventually_nhds_iff.mp (hk_cont.eventually (Ioi_mem_nhds hk0))
  refine ⟨min (1 / 4) (min c₁ (min c₂ c₃)), by positivity,
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun ε hε0 hεc ↦ ?_⟩
  have hdist : dist ε 0 = ε := by rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
  have hs1 : 0 < slope f 0 ε :=
    hc₁ (by rw [hdist]; exact lt_of_lt_of_le hεc ((min_le_right _ _).trans (min_le_left _ _))) hε0
  rw [slope_def_field, sub_zero, show f 0 = 0 by simp [f], sub_zero,
    div_pos_iff_of_pos_right hε0] at hs1
  have hs2 : (2 : ℝ) ^ (-(n : ℝ)⁻¹) < g ε := hc₂ (by
    rw [hdist]
    exact lt_of_lt_of_le hεc
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hs3 : 1 < k ε := hc₃ (by
    rw [hdist]
    exact lt_of_lt_of_le hεc
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  exact ⟨by dsimp [f] at hs1; linarith, hs2, hs3.le⟩

private theorem parabolic_y_pow_upper {n : ℕ} (hn : 1 ≤ n) {ν₂ : Seminorm ℝ (Fin n → ℝ)}
    {ε : ℝ} (hε0 : 0 < ε) {u v y : Fin n → ℝ}
    (hineq : (1 + ε / 2) ^ ((n : ℝ)⁻¹) + ε / (4 * (n : ℝ)) < (1 + ε) ^ ((n : ℝ)⁻¹))
    (hy1 : 1 ≤ ν₂ y) (hu : ν₂ u < ε / (4 * (n : ℝ)))
    (hv : ν₂ v ≤ (1 + ε / 2) ^ ((n : ℝ)⁻¹) * ν₂ y) :
    (ν₂ (u + v)) ^ n < (1 + ε) * (ν₂ y) ^ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1ε : 0 < 1 + ε := by linarith
  have htri : ν₂ (u + v) ≤ ν₂ u + ν₂ v := map_add_le_add ν₂ u v
  have hstep : ε / (4 * (n : ℝ)) ≤ (ε / (4 * (n : ℝ))) * ν₂ y :=
    le_mul_of_one_le_right (by positivity) hy1
  have hmul_lt : ((1 + ε / 2) ^ ((n : ℝ)⁻¹) + ε / (4 * (n : ℝ))) * ν₂ y <
      (1 + ε) ^ ((n : ℝ)⁻¹) * ν₂ y :=
    mul_lt_mul_of_pos_right hineq (lt_of_lt_of_le one_pos hy1)
  have hlt : ν₂ (u + v) < (1 + ε) ^ ((n : ℝ)⁻¹) * ν₂ y := by linarith
  have hpow := pow_lt_pow_left₀ hlt (apply_nonneg ν₂ _) (by omega : n ≠ 0)
  rw [mul_pow, ← Real.rpow_natCast ((1 + ε) ^ ((n : ℝ)⁻¹)), ← Real.rpow_mul h1ε.le,
    inv_mul_cancel₀ hn_pos.ne', Real.rpow_one] at hpow
  exact hpow

private theorem parabolic_y_lower {n : ℕ} {ν₂ : Seminorm ℝ (Fin n → ℝ)} {u v : Fin n → ℝ} :
    ν₂ v - ν₂ u ≤ ν₂ (u + v) := by
  have h := map_add_le_add ν₂ (u + v) (-u)
  rw [add_neg_cancel_comm, map_neg_eq_map] at h
  linarith

/-- Parabolic perturbation stability of the Diophantine target region: there exists
`0 < c₀ < 1 / 2` such that for every `ε ∈ (0, c₀)`, there is an open neighborhood `H_ε` of the
identity in `Dynamics.blockLowerParabolic m n` satisfying `E_{T, ε}^- ⊆ h E_T ⊆ E_{T, ε}^+`
for all `h ∈ H_ε` and `T > 10`. -/
theorem lemma_parabolic_perturbation {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (hψ_pos : ∀ r, 1 ≤ r → 0 < ψ r)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 / 2 ∧
      ∀ ε, 0 < ε → ε < c₀ →
        ∃ Hε : Set (Dynamics.blockLowerParabolic m n),
          IsOpen Hε ∧ (1 : Dynamics.blockLowerParabolic m n) ∈ Hε ∧
            ∀ h ∈ Hε, ∀ T : ℝ, 10 < T →
              lowerPerturbedSet ψ ν₁ ν₂ T ε ⊆ h.1.1.mulVec '' targetSetVec ψ ν₁ ν₂ T ∧
              h.1.1.mulVec '' targetSetVec ψ ν₁ ν₂ T ⊆ upperPerturbedSet ψ ν₁ ν₂ T ε := by
  obtain ⟨c₀, hc₀_pos, hc₀_lt, hc₀⟩ := exists_perturbation_threshold hn
  have hψ1 : 0 < ψ 1 := hψ_pos 1 le_rfl
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine ⟨c₀, hc₀_pos, hc₀_lt, fun ε hε0 hεc ↦ ?_⟩
  obtain ⟨hineq1, hineq2, hineq3⟩ := hc₀ ε hε0 hεc
  have hε_half : ε < 1 / 2 := hεc.trans hc₀_lt
  have h1ε : 0 < 1 + ε := by linarith
  have h1ε2 : 0 < 1 + ε / 2 := by linarith
  refine ⟨parabolicNbhd ψ ν₁ ν₂ ε, isOpen_parabolicNbhd ψ ν₁ hν₁ ν₂ hν₂ ε,
    one_mem_parabolicNbhd hn hψ1 ν₁ ν₂ hε0, fun h hh T _ ↦ ⟨?_, ?_⟩⟩
  · -- Lower inclusion: `lowerPerturbedSet ⊆ h '' targetSetVec`, via `h⁻¹ w ∈ targetSetVec`.
    intro w hw
    let x : Fin m → ℝ := fun i ↦ w (Fin.castAdd n i)
    let y : Fin n → ℝ := fun j ↦ w (Fin.natAdd m j)
    let k : Dynamics.blockLowerParabolic m n := h⁻¹
    have hkw : k.1.1 *ᵥ w = Fin.append ((Dynamics.blockLowerParabolicAlpha k) *ᵥ x)
        ((Dynamics.blockLowerParabolicBeta k) *ᵥ x +
          (Dynamics.blockLowerParabolicGamma k) *ᵥ y) := by
      rw [← (finAppendHomeomorph m n).apply_symm_apply w, finAppendHomeomorph_apply,
        Dynamics.blockLowerParabolic_mulVec_append]; rfl
    refine ⟨k.1.1 *ᵥ w, ?_, ?_⟩
    · have harg : 1 ≤ (1 + ε) * (ν₂ y) ^ n := by nlinarith [hw.2.1]
      have hψ_le : ψ ((1 + ε) * (ν₂ y) ^ n) ≤ ψ 1 :=
        hψ_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr harg) harg
      have hx_lt : ν₁ x < (ψ 1) ^ ((m : ℝ)⁻¹) :=
        (rpow_nat_lt_iff (apply_nonneg ν₁ x) hψ1 hm).mp (hw.1.trans_le (by
          simpa using mul_le_mul (inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ 1 + ε))
            hψ_le (hψ_pos _ harg).le zero_le_one))
      have ⟨hα, hγ_up, hγ_lo, hβ⟩ := parabolic_block_bounds hm hn hψ1 hν₁ hν₂ hε0
        ((inv_mem_parabolicNbhd_iff ψ ν₁ ν₂ ε h).mpr hh) (y := y) hx_lt
      have hy_rpow : (3 / 2 : ℝ) ^ ((n : ℝ)⁻¹) ≤ ν₂ y :=
        (Real.rpow_le_rpow_iff (Real.rpow_nonneg (by norm_num) _) (apply_nonneg ν₂ y) hn_pos).mp
          (by rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hn_pos.ne', Real.rpow_one,
            Real.rpow_natCast]; exact hw.2.1)
      have hy1 : 1 ≤ ν₂ y :=
        (Real.one_le_rpow (by norm_num) (inv_nonneg.mpr hn_pos.le)).trans hy_rpow
      have hy'_ge1 : 1 ≤ ν₂ ((Dynamics.blockLowerParabolicBeta k) *ᵥ x +
          (Dynamics.blockLowerParabolicGamma k) *ᵥ y) := by
        have htri := parabolic_y_lower (ν₂ := ν₂) (u := (Dynamics.blockLowerParabolicBeta k) *ᵥ x)
          (v := (Dynamics.blockLowerParabolicGamma k) *ᵥ y)
        have hprod : ((3 / 2 : ℝ) / (1 + ε / 2)) ^ ((n : ℝ)⁻¹) =
            (1 + ε / 2) ^ (-(n : ℝ)⁻¹) * (3 / 2 : ℝ) ^ ((n : ℝ)⁻¹) := by
          rw [Real.div_rpow (by norm_num) h1ε2.le, Real.rpow_neg h1ε2.le, div_eq_inv_mul]
        have hmul := mul_le_mul_of_nonneg_left hy_rpow (Real.rpow_nonneg h1ε2.le (-(n : ℝ)⁻¹))
        linarith
      have hy'_pow_lt := parabolic_y_pow_upper hn hε0 hineq1 hy1 hβ hγ_up
      have hy'_pow_ge1 : 1 ≤ (ν₂ ((Dynamics.blockLowerParabolicBeta k) *ᵥ x +
          (Dynamics.blockLowerParabolicGamma k) *ᵥ y)) ^ n := one_le_pow₀ hy'_ge1
      have hy'_pow_lt_T : (ν₂ ((Dynamics.blockLowerParabolicBeta k) *ᵥ x +
          (Dynamics.blockLowerParabolicGamma k) *ᵥ y)) ^ n < T :=
        hy'_pow_lt.trans (by
          simpa [← mul_assoc, mul_inv_cancel₀ h1ε.ne'] using mul_lt_mul_of_pos_left hw.2.2 h1ε)
      have hx'_pow_lt : (ν₁ ((Dynamics.blockLowerParabolicAlpha k) *ᵥ x)) ^ m <
          ψ ((ν₂ ((Dynamics.blockLowerParabolicBeta k) *ᵥ x +
            (Dynamics.blockLowerParabolicGamma k) *ᵥ y)) ^ n) := by
        have hratio : (1 + ε / 2) * (1 + ε)⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ h1ε]; linarith
        calc
          (ν₁ ((Dynamics.blockLowerParabolicAlpha k) *ᵥ x)) ^ m
            ≤ (1 + ε / 2) * (ν₁ x) ^ m := hα
          _ < ((1 + ε / 2) * (1 + ε)⁻¹) * ψ ((1 + ε) * (ν₂ y) ^ n) := by
            simpa [mul_assoc] using mul_lt_mul_of_pos_left hw.1 h1ε2
          _ ≤ ψ ((1 + ε) * (ν₂ y) ^ n) := by
            simpa using mul_le_mul_of_nonneg_right hratio (hψ_pos _ harg).le
          _ ≤ ψ _ := hψ_anti (Set.mem_Ici.mpr hy'_pow_ge1) (Set.mem_Ici.mpr harg) hy'_pow_lt.le
      rw [hkw, mem_targetSetVec_iff]
      simpa [Fin.append_left, Fin.append_right] using ⟨hx'_pow_lt, hy'_pow_ge1, hy'_pow_lt_T⟩
    · rw [Matrix.mulVec_mulVec]
      have hmul : h.1.1 * k.1.1 = 1 := by
        have h1 := congrArg (fun g : Dynamics.blockLowerParabolic m n ↦ g.1.1) (mul_inv_cancel h)
        simpa only [k, Subgroup.coe_mul, Subgroup.coe_one, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.SpecialLinearGroup.coe_one] using h1
      rw [hmul, Matrix.one_mulVec]
  · -- Upper inclusion: `h '' targetSetVec ⊆ upperPerturbedSet`.
    rintro _ ⟨w, hw, rfl⟩
    let x : Fin m → ℝ := fun i ↦ w (Fin.castAdd n i)
    let y : Fin n → ℝ := fun j ↦ w (Fin.natAdd m j)
    let x' : Fin m → ℝ := (Dynamics.blockLowerParabolicAlpha h) *ᵥ x
    let y' : Fin n → ℝ :=
      (Dynamics.blockLowerParabolicBeta h) *ᵥ x + (Dynamics.blockLowerParabolicGamma h) *ᵥ y
    have hhw : h.1.1 *ᵥ w = Fin.append x' y' := by
      rw [← (finAppendHomeomorph m n).apply_symm_apply w, finAppendHomeomorph_apply,
        Dynamics.blockLowerParabolic_mulVec_append]; rfl
    have hψ_le : ψ ((ν₂ y) ^ n) ≤ ψ 1 :=
      hψ_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw.2.1) hw.2.1
    have hx_lt : ν₁ x < (ψ 1) ^ ((m : ℝ)⁻¹) :=
      (rpow_nat_lt_iff (apply_nonneg ν₁ x) hψ1 hm).mp (hw.1.trans_le hψ_le)
    have hy1 : 1 ≤ ν₂ y := by
      by_contra hlt; push Not at hlt
      have : (ν₂ y) ^ n < 1 := by
        simpa using pow_lt_pow_left₀ hlt (apply_nonneg ν₂ y) (by omega : n ≠ 0)
      linarith [hw.2.1]
    have ⟨hα, hγ_up, hγ_lo, hβ⟩ := parabolic_block_bounds hm hn hψ1 hν₁ hν₂ hε0 hh (y := y) hx_lt
    have hy'_pow_lt : (ν₂ y') ^ n < (1 + ε) * (ν₂ y) ^ n :=
      parabolic_y_pow_upper hn hε0 hineq1 hy1 hβ hγ_up
    rw [hhw, mem_upperPerturbedSet_iff]
    by_cases hge : (3 / 2 : ℝ) ≤ (ν₂ y') ^ n
    · left
      rw [mem_upperPerturbedMainSet_iff]; simp only [Fin.append_left, Fin.append_right]
      have harg1 : 1 ≤ (1 + ε)⁻¹ * (ν₂ y') ^ n := by
        rw [inv_mul_eq_div, le_div_iff₀ h1ε]; linarith
      have harg_lt : (1 + ε)⁻¹ * (ν₂ y') ^ n < (ν₂ y) ^ n := by
        rw [inv_mul_eq_div, div_lt_iff₀ h1ε]; simpa [mul_comm] using hy'_pow_lt
      have hx'_lt : (ν₁ x') ^ m < (1 + ε) * ψ ((1 + ε)⁻¹ * (ν₂ y') ^ n) :=
        hα.trans_lt ((mul_lt_mul_of_pos_left hw.1 h1ε2).trans
          ((mul_lt_mul_of_pos_right (by linarith) (hψ_pos _ hw.2.1)).trans_le
            (mul_le_mul_of_nonneg_left
              (hψ_anti (Set.mem_Ici.mpr harg1) (Set.mem_Ici.mpr hw.2.1) harg_lt.le) h1ε.le)))
      exact ⟨hx'_lt, hge, hy'_pow_lt.trans (mul_lt_mul_of_pos_left hw.2.2 h1ε)⟩
    · right
      push Not at hge
      rw [mem_coreAnnulusSet_iff]; simp only [Fin.append_left, Fin.append_right]
      have hx'_lt : (ν₁ x') ^ m < 2 * ψ 1 :=
        hα.trans_lt ((mul_lt_mul_of_pos_left (hw.1.trans_le hψ_le) h1ε2).trans
          (mul_lt_mul_of_pos_right (by linarith) hψ1))
      have hy'_gt : (2 : ℝ) ^ (-(n : ℝ)⁻¹) < ν₂ y' := by
        have htri := parabolic_y_lower (ν₂ := ν₂) (u := (Dynamics.blockLowerParabolicBeta h) *ᵥ x)
          (v := (Dynamics.blockLowerParabolicGamma h) *ᵥ y)
        have hge_base :=
          le_mul_of_one_le_right (Real.rpow_nonneg h1ε2.le (-(n : ℝ)⁻¹)) hy1
        linarith
      have hy'_pow_gt : (1 / 2 : ℝ) < (ν₂ y') ^ n := by
        have hpow := pow_lt_pow_left₀ hy'_gt (Real.rpow_nonneg (by norm_num) _) (by omega : n ≠ 0)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul,
          inv_mul_cancel₀ hn_pos.ne', Real.rpow_neg_one, ← one_div] at hpow
        exact hpow
      exact ⟨hx'_lt, hy'_pow_gt, hge.le⟩

/-! ### Part 3: Volumes and Asymptotic Ratios of Perturbed Target Sets -/

private theorem volume_radial_band_ennreal {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    {f : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hf_nonneg : ∀ r ∈ Set.Icc a b, 0 ≤ f r) :
    volume {w : Fin (m + n) → ℝ |
        (ν₁ (fun i ↦ w (Fin.castAdd n i))) ^ m < f ((ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n) ∧
        a ≤ (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n ∧
        (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n < b} =
      ENNReal.ofReal (unitBallVolume ν₁ * unitBallVolume ν₂ * ∫ r in a..b, f r) := by
  let S : Set (Fin (m + n) → ℝ) := {w |
    (ν₁ (fun i ↦ w (Fin.castAdd n i))) ^ m < f ((ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n) ∧
    a ≤ (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n ∧ (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n < b}
  let Sp : Set ((Fin m → ℝ) × (Fin n → ℝ)) := {p |
    (ν₁ p.1) ^ m < f ((ν₂ p.2) ^ n) ∧ a ≤ (ν₂ p.2) ^ n ∧ (ν₂ p.2) ^ n < b}
  have hpre_eq : finAppendHomeomorph m n ⁻¹' S = Sp := by
    ext p; simp [S, Sp, Fin.append_left, Fin.append_right]
  have hSp_meas : MeasurableSet Sp := by
    rw [← hpre_eq]
    exact (finAppendHomeomorph m n).measurable (measurableSet_radial_band ν₁ ν₂ hf_cont)
  rw [show volume S = volume Sp by
    rw [← hpre_eq, (measurePreserving_finAppend m n).measure_preimage_emb
      (finAppendHomeomorph m n).measurableEmbedding]]
  change (volume.prod volume) Sp = _
  rw [Measure.prod_apply_symm hSp_meas]
  let f' : ℝ → ℝ := (Set.Icc a b).indicator f
  have hf'_meas : Measurable f' :=
    measurable_indicator_of_continuousOn_isClosed isClosed_Icc hf_cont
  let A : Set (Fin n → ℝ) := {y | a ≤ (ν₂ y) ^ n ∧ (ν₂ y) ^ n < b}
  have hslice : ∀ y : Fin n → ℝ,
      volume ((fun x ↦ (x, y)) ⁻¹' Sp) =
        A.indicator (fun y ↦ ENNReal.ofReal (unitBallVolume ν₁) *
          ENNReal.ofReal (f' ((ν₂ y) ^ n))) y := fun y ↦ by
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy,
        show (fun x ↦ (x, y)) ⁻¹' Sp = {x : Fin m → ℝ | (ν₁ x) ^ m < f ((ν₂ y) ^ n)} by
          ext x; simp [Sp, hy.1, hy.2],
        volume_pow_norm_lt hm ν₁, ← ofReal_unitBallVolume ν₁ hν₁, mul_comm,
        show f' ((ν₂ y) ^ n) = f ((ν₂ y) ^ n) from
          Set.indicator_of_mem (s := Set.Icc a b) ⟨hy.1, hy.2.le⟩ f]
    · rw [Set.indicator_of_notMem hy,
        show (fun x ↦ (x, y)) ⁻¹' Sp = ∅ by
          ext x; exact ⟨fun h ↦ (hy ⟨h.2.1, h.2.2⟩).elim, False.elim⟩, measure_empty]
  have hA_meas : MeasurableSet A :=
    (measurableSet_le measurable_const (((continuous_of_seminorm ν₂).pow n).measurable)).inter
      (measurableSet_lt (((continuous_of_seminorm ν₂).pow n).measurable) measurable_const)
  have hf_meas : Measurable fun y : Fin n → ℝ ↦ ENNReal.ofReal (f' ((ν₂ y) ^ n)) :=
    ENNReal.measurable_ofReal.comp
      (hf'_meas.comp (((continuous_of_seminorm ν₂).pow n).measurable))
  simp_rw [hslice]
  rw [lintegral_indicator hA_meas, lintegral_const_mul _ hf_meas,
    lintegral_comp_pow_norm hn ν₂ hν₂ (f := fun r ↦ ENNReal.ofReal (f' r))
      (ENNReal.measurable_ofReal.comp hf'_meas) ha,
    setLIntegral_congr_fun measurableSet_Ico fun r hr ↦ by
      rw [show f' r = f r from Set.indicator_of_mem (s := Set.Icc a b) ⟨hr.1, hr.2.le⟩ f],
    ← ofReal_integral_eq_lintegral_ofReal
      (hf_cont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ico).mono fun r hr ↦ hf_nonneg r ⟨hr.1, hr.2.le⟩),
    restrict_Ico_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hab, ← mul_assoc,
    ← ENNReal.ofReal_mul (unitBallVolume_pos ν₁ hν₁).le,
    ← ENNReal.ofReal_mul (mul_nonneg (unitBallVolume_pos ν₁ hν₁).le
      (unitBallVolume_pos ν₂ hν₂).le)]

/-- Exact `ℝ≥0∞`-valued Lebesgue volume formula for `lowerPerturbedSet`. -/
theorem volume_lowerPerturbedSet_ennreal_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    (hψ_nonneg : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    {T ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hT : 10 < T) :
    volume (lowerPerturbedSet ψ ν₁ ν₂ T ε) =
      ENNReal.ofReal ((1 + ε) ^ (-2 : ℤ) * unitBallVolume ν₁ * unitBallVolume ν₂ *
        ∫ u in ((3 / 2 : ℝ) * (1 + ε))..T, ψ u) := by
  have h1ε : 0 < 1 + ε := by linarith
  have hab : (3 / 2 : ℝ) ≤ (1 + ε)⁻¹ * T := by rw [inv_mul_eq_div, le_div_iff₀ h1ε]; nlinarith
  have hcont : ContinuousOn (fun r ↦ (1 + ε)⁻¹ * ψ ((1 + ε) * r))
      (Set.Icc (3 / 2 : ℝ) ((1 + ε)⁻¹ * T)) :=
    continuousOn_const.mul (hψ_cont.comp (continuousOn_const.mul continuousOn_id) fun _ hr ↦ by
      change 1 ≤ (1 + ε) * _; nlinarith [hr.1])
  have hnn : ∀ r ∈ Set.Icc (3 / 2 : ℝ) ((1 + ε)⁻¹ * T), 0 ≤ (1 + ε)⁻¹ * ψ ((1 + ε) * r) :=
    fun _ hr ↦ mul_nonneg (inv_nonneg.mpr h1ε.le)
      (hψ_nonneg _ (Set.mem_Ici.mpr (by nlinarith [hr.1])))
  rw [lowerPerturbedSet_def, volume_radial_band_ennreal hm hn ν₁ hν₁ ν₂ hν₂
    (by norm_num) hab hcont hnn, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := ψ) h1ε.ne', smul_eq_mul,
    show (1 + ε) * ((1 + ε)⁻¹ * T) = T by field_simp,
    show (1 + ε) * (3 / 2 : ℝ) = (3 / 2 : ℝ) * (1 + ε) by ring]
  congr 1
  rw [show (1 + ε) ^ (-2 : ℤ) = (1 + ε)⁻¹ * (1 + ε)⁻¹ by rw [zpow_neg, zpow_two, mul_inv]]
  ring

/-- `lowerPerturbedSet` has finite Lebesgue measure. -/
theorem volume_lowerPerturbedSet_ne_top {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    (hψ_nonneg : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    {T ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hT : 10 < T) :
    volume (lowerPerturbedSet ψ ν₁ ν₂ T ε) ≠ ⊤ := by
  rw [volume_lowerPerturbedSet_ennreal_eq hm hn hψ_cont hψ_nonneg ν₁ hν₁ ν₂ hν₂ hε0 hε1 hT]
  exact ENNReal.ofReal_ne_top

/-- Real-valued Lebesgue volume formula for `lowerPerturbedSet`. -/
theorem volume_lowerPerturbedSet_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    (hψ_nonneg : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    {T ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hT : 10 < T) :
    (volume (lowerPerturbedSet ψ ν₁ ν₂ T ε)).toReal =
      (1 + ε) ^ (-2 : ℤ) * unitBallVolume ν₁ * unitBallVolume ν₂ *
        ∫ u in ((3 / 2 : ℝ) * (1 + ε))..T, ψ u := by
  rw [volume_lowerPerturbedSet_ennreal_eq hm hn hψ_cont hψ_nonneg ν₁ hν₁ ν₂ hν₂ hε0 hε1 hT]
  have hint_nn : 0 ≤ ∫ u in ((3 / 2 : ℝ) * (1 + ε))..T, ψ u :=
    intervalIntegral.integral_nonneg (by nlinarith) fun u hu ↦
      hψ_nonneg u (Set.mem_Ici.mpr (by nlinarith [hu.1]))
  exact ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg
    (mul_nonneg (zpow_nonneg (by linarith) _) (unitBallVolume_pos ν₁ hν₁).le)
    (unitBallVolume_pos ν₂ hν₂).le) hint_nn)

/-- Exact `ℝ≥0∞`-valued Lebesgue volume formula for `upperPerturbedMainSet`. -/
theorem volume_upperPerturbedMainSet_ennreal_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    (hψ_nonneg : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    {T ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hT : 10 < T) :
    volume (upperPerturbedMainSet ψ ν₁ ν₂ T ε) =
      ENNReal.ofReal ((1 + ε) ^ 2 * unitBallVolume ν₁ * unitBallVolume ν₂ *
        ∫ u in ((3 / 2 : ℝ) / (1 + ε))..T, ψ u) := by
  have h1ε : 0 < 1 + ε := by linarith
  have hcont : ContinuousOn (fun r ↦ (1 + ε) * ψ ((1 + ε)⁻¹ * r))
      (Set.Icc (3 / 2 : ℝ) ((1 + ε) * T)) :=
    continuousOn_const.mul (hψ_cont.comp (continuousOn_const.mul continuousOn_id) fun _ hr ↦ by
      change 1 ≤ (1 + ε)⁻¹ * _; rw [inv_mul_eq_div, le_div_iff₀ h1ε]; linarith [hr.1])
  have hnn : ∀ r ∈ Set.Icc (3 / 2 : ℝ) ((1 + ε) * T), 0 ≤ (1 + ε) * ψ ((1 + ε)⁻¹ * r) :=
    fun _ hr ↦ mul_nonneg h1ε.le (hψ_nonneg _ (Set.mem_Ici.mpr (by
      rw [inv_mul_eq_div, le_div_iff₀ h1ε]; linarith [hr.1])))
  rw [upperPerturbedMainSet_def, volume_radial_band_ennreal hm hn ν₁ hν₁ ν₂ hν₂
    (by norm_num) (by nlinarith) hcont hnn, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := ψ) (inv_ne_zero h1ε.ne'), smul_eq_mul, inv_inv,
    show (1 + ε)⁻¹ * ((1 + ε) * T) = T by field_simp,
    show (1 + ε)⁻¹ * (3 / 2 : ℝ) = (3 / 2 : ℝ) / (1 + ε) by rw [inv_mul_eq_div]]
  congr 1; ring

/-- Exact `ℝ≥0∞`-valued Lebesgue volume of `coreAnnulusSet`. -/
theorem volume_coreAnnulusSet_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ1 : 0 ≤ ψ 1)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0) :
    volume (coreAnnulusSet ψ ν₁ ν₂) =
      ENNReal.ofReal (2 * ψ 1 * unitBallVolume ν₁ * unitBallVolume ν₂) := by
  let φ : (Fin n → ℝ) → ℝ := fun y ↦ (ν₂ y) ^ n
  have hφ : Measurable φ := ((continuous_of_seminorm ν₂).pow n).measurable
  have hpre : finAppendHomeomorph m n ⁻¹' coreAnnulusSet ψ ν₁ ν₂ =
      {x : Fin m → ℝ | (ν₁ x) ^ m < 2 * ψ 1} ×ˢ (φ ⁻¹' Set.Ioc (1 / 2 : ℝ) (3 / 2)) := by
    ext p; simp [coreAnnulusSet_def, φ, Fin.append_left, Fin.append_right]
  rw [← (measurePreserving_finAppend m n).measure_preimage_emb
    (finAppendHomeomorph m n).measurableEmbedding, hpre]
  change (volume.prod volume) _ = _
  rw [Measure.prod_prod, volume_pow_norm_lt hm ν₁, ← ofReal_unitBallVolume ν₁ hν₁,
    ← Measure.map_apply hφ measurableSet_Ioc, map_pow_norm_volume hn ν₂ hν₂,
    smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.mpr (fun r hr ↦ by change (0 : ℝ) ≤ r; linarith [hr.1]),
    Real.volume_Ioc, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, ENNReal.ofReal_one, mul_one,
    ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_mul (mul_nonneg (by linarith) (unitBallVolume_pos ν₁ hν₁).le)]

/-- The intersection `upperPerturbedMainSet ∩ coreAnnulusSet` has Lebesgue measure zero. -/
theorem volume_upperPerturbedMainSet_inter_coreAnnulusSet {m n : ℕ} (hn : 1 ≤ n)
    (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ))
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0) (T ε : ℝ) :
    volume (upperPerturbedMainSet ψ ν₁ ν₂ T ε ∩ coreAnnulusSet ψ ν₁ ν₂) = 0 := by
  let φ : (Fin n → ℝ) → ℝ := fun y ↦ (ν₂ y) ^ n
  have hφ : Measurable φ := ((continuous_of_seminorm ν₂).pow n).measurable
  let Z : Set (Fin (m + n) → ℝ) := {w | (ν₂ (fun j ↦ w (Fin.natAdd m j))) ^ n = 3 / 2}
  have hsub : upperPerturbedMainSet ψ ν₁ ν₂ T ε ∩ coreAnnulusSet ψ ν₁ ν₂ ⊆ Z :=
    fun _ ⟨h1, h2⟩ ↦ le_antisymm h2.2.2 h1.2.1
  refine measure_mono_null hsub ?_
  have hpre : finAppendHomeomorph m n ⁻¹' Z = Set.univ ×ˢ (φ ⁻¹' {(3 / 2 : ℝ)}) := by
    ext p; simp [Z, φ, Fin.append_right]
  rw [← (measurePreserving_finAppend m n).measure_preimage_emb
    (finAppendHomeomorph m n).measurableEmbedding, hpre]
  change (volume.prod volume) _ = 0
  rw [Measure.prod_prod, ← Measure.map_apply hφ (measurableSet_singleton _),
    map_pow_norm_volume hn ν₂ hν₂, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_singleton _),
    measure_mono_null Set.inter_subset_left (by simp : volume ({(3 / 2 : ℝ)}) = 0),
    mul_zero, mul_zero]

private theorem upperPerturbed_terms_nonneg {m n : ℕ}
    {ψ : ℝ → ℝ} (hψ_nonneg : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    {T ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hT : 10 < T) :
    0 ≤ (1 + ε) ^ 2 * unitBallVolume ν₁ * unitBallVolume ν₂ *
        (∫ u in ((3 / 2 : ℝ) / (1 + ε))..T, ψ u) ∧
    0 ≤ 2 * ψ 1 * unitBallVolume ν₁ * unitBallVolume ν₂ := by
  have h1ε : 0 < 1 + ε := by linarith
  have hint_nn : 0 ≤ ∫ u in ((3 / 2 : ℝ) / (1 + ε))..T, ψ u :=
    intervalIntegral.integral_nonneg (by rw [div_le_iff₀ h1ε]; nlinarith) fun u hu ↦
      hψ_nonneg u (Set.mem_Ici.mpr (le_trans (by rw [le_div_iff₀ h1ε]; linarith) hu.1))
  exact ⟨mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (unitBallVolume_pos ν₁ hν₁).le)
      (unitBallVolume_pos ν₂ hν₂).le) hint_nn,
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hψ_nonneg 1 (Set.mem_Ici.mpr le_rfl)))
      (unitBallVolume_pos ν₁ hν₁).le) (unitBallVolume_pos ν₂ hν₂).le⟩

/-- Exact `ℝ≥0∞`-valued Lebesgue volume formula for `upperPerturbedSet`. -/
theorem volume_upperPerturbedSet_ennreal_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    (hψ_nonneg : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    {T ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hT : 10 < T) :
    volume (upperPerturbedSet ψ ν₁ ν₂ T ε) =
      ENNReal.ofReal ((1 + ε) ^ 2 * unitBallVolume ν₁ * unitBallVolume ν₂ *
          (∫ u in ((3 / 2 : ℝ) / (1 + ε))..T, ψ u) +
        2 * ψ 1 * unitBallVolume ν₁ * unitBallVolume ν₂) := by
  have hadd := measure_union_add_inter (μ := volume) (upperPerturbedMainSet ψ ν₁ ν₂ T ε)
    (measurableSet_coreAnnulusSet ψ ν₁ ν₂)
  rw [volume_upperPerturbedMainSet_inter_coreAnnulusSet hn ψ ν₁ ν₂ hν₂ T ε, add_zero] at hadd
  have ⟨h1_nn, h2_nn⟩ := upperPerturbed_terms_nonneg hψ_nonneg ν₁ hν₁ ν₂ hν₂ hε0 hε1 hT
  rw [upperPerturbedSet_def, hadd,
    volume_upperPerturbedMainSet_ennreal_eq hm hn hψ_cont hψ_nonneg ν₁ hν₁ ν₂ hν₂ hε0 hε1 hT,
    volume_coreAnnulusSet_eq hm hn (hψ_nonneg 1 (Set.mem_Ici.mpr le_rfl)) ν₁ hν₁ ν₂ hν₂,
    ← ENNReal.ofReal_add h1_nn h2_nn]

/-- `upperPerturbedSet` has finite Lebesgue measure. -/
theorem volume_upperPerturbedSet_ne_top {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    (hψ_nonneg : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    {T ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hT : 10 < T) :
    volume (upperPerturbedSet ψ ν₁ ν₂ T ε) ≠ ⊤ := by
  rw [volume_upperPerturbedSet_ennreal_eq hm hn hψ_cont hψ_nonneg ν₁ hν₁ ν₂ hν₂ hε0 hε1 hT]
  exact ENNReal.ofReal_ne_top

/-- Real-valued Lebesgue volume formula for `upperPerturbedSet`. -/
theorem volume_upperPerturbedSet_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    (hψ_nonneg : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    {T ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hT : 10 < T) :
    (volume (upperPerturbedSet ψ ν₁ ν₂ T ε)).toReal =
      (1 + ε) ^ 2 * unitBallVolume ν₁ * unitBallVolume ν₂ *
          (∫ u in ((3 / 2 : ℝ) / (1 + ε))..T, ψ u) +
        2 * ψ 1 * unitBallVolume ν₁ * unitBallVolume ν₂ := by
  have ⟨h1_nn, h2_nn⟩ := upperPerturbed_terms_nonneg hψ_nonneg ν₁ hν₁ ν₂ hν₂ hε0 hε1 hT
  rw [volume_upperPerturbedSet_ennreal_eq hm hn hψ_cont hψ_nonneg ν₁ hν₁ ν₂ hν₂ hε0 hε1 hT,
    ENNReal.toReal_ofReal (add_nonneg h1_nn h2_nn)]

private theorem tendsto_integral_psi_atTop {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Ici 1)) (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (hψ_nonneg : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r)
    (hψ_div : ¬ Summable (fun t : ℕ ↦ ψ ((t + 1 : ℕ) : ℝ))) :
    Tendsto (fun T : ℝ ↦ ∫ u in (1 : ℝ)..T, ψ u) atTop atTop := by
  refine Filter.tendsto_atTop_mono' atTop ?_
    ((tendsto_partialSumPsi_atTop hψ_nonneg hψ_div).atTop_add (tendsto_const_nhds (x := -ψ 1)))
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
  linarith [abs_le.mp (abs_integral_sub_partialSumPsi_le hψ_cont hψ_anti hψ_nonneg hT)]

private theorem integral_psi_split {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    {a T : ℝ} (ha : 1 ≤ a) (haT : a ≤ T) :
    ∫ u in a..T, ψ u = (∫ u in (1 : ℝ)..T, ψ u) - ∫ u in (1 : ℝ)..a, ψ u := by
  have h1 : IntervalIntegrable ψ volume 1 a :=
    ContinuousOn.intervalIntegrable_of_Icc ha (hψ_cont.mono fun _ hx ↦ hx.1)
  have h2 : IntervalIntegrable ψ volume a T :=
    ContinuousOn.intervalIntegrable_of_Icc haT (hψ_cont.mono fun _ hx ↦ ha.trans hx.1)
  linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]

/-- The asymptotic volume ratio `|E_{T, ε}^+| / |E_T|` converges to `(1 + ε) ^ 2` as `T → ∞`. -/
theorem tendsto_volume_upperPerturbedSet_div {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1)) (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (hψ_nonneg : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r)
    (hψ_div : ¬ Summable (fun t : ℕ ↦ ψ ((t + 1 : ℕ) : ℝ)))
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Tendsto (fun T ↦ (volume (upperPerturbedSet ψ ν₁ ν₂ T ε)).toReal /
        (volume (targetSetVec ψ ν₁ ν₂ T)).toReal)
      atTop (𝓝 ((1 + ε) ^ 2)) := by
  have hI := tendsto_integral_psi_atTop hψ_cont hψ_anti hψ_nonneg hψ_div
  let a : ℝ := (3 / 2 : ℝ) / (1 + ε)
  let K : ℝ := 2 * ψ 1 - (1 + ε) ^ 2 * ∫ u in (1 : ℝ)..a, ψ u
  have hlim : Tendsto (fun T : ℝ ↦ (1 + ε) ^ 2 + K / ∫ u in (1 : ℝ)..T, ψ u)
      atTop (𝓝 ((1 + ε) ^ 2)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hI)
  refine hlim.congr' ?_
  have hν₁_ne := (unitBallVolume_pos ν₁ hν₁).ne'
  have hν₂_ne := (unitBallVolume_pos ν₂ hν₂).ne'
  filter_upwards [Filter.eventually_gt_atTop (10 : ℝ),
    hI.eventually_gt_atTop (0 : ℝ)] with T hT hIpos
  have h1ε : 0 < 1 + ε := by linarith
  rw [volume_upperPerturbedSet_eq hm hn hψ_cont hψ_nonneg ν₁ hν₁ ν₂ hν₂ hε0 hε1 hT,
    volume_targetSetVec_eq hm hn hψ_cont hψ_nonneg ν₁ hν₁ ν₂ hν₂ (by linarith),
    integral_psi_split (a := a) hψ_cont (by dsimp [a]; rw [le_div_iff₀ h1ε]; linarith)
      (by dsimp [a]; rw [div_le_iff₀ h1ε]; nlinarith)]
  dsimp [K, a]; field_simp [hν₁_ne, hν₂_ne, hIpos.ne']; ring

/-- The asymptotic volume ratio `|E_{T, ε}^-| / |E_T|` converges to `(1 + ε)⁻¹ ^ 2` as `T → ∞`. -/
theorem tendsto_volume_lowerPerturbedSet_div {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1)) (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (hψ_nonneg : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r)
    (hψ_div : ¬ Summable (fun t : ℕ ↦ ψ ((t + 1 : ℕ) : ℝ)))
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Tendsto (fun T ↦ (volume (lowerPerturbedSet ψ ν₁ ν₂ T ε)).toReal /
        (volume (targetSetVec ψ ν₁ ν₂ T)).toReal)
      atTop (𝓝 ((1 + ε)⁻¹ ^ 2)) := by
  have hI := tendsto_integral_psi_atTop hψ_cont hψ_anti hψ_nonneg hψ_div
  let a : ℝ := (3 / 2 : ℝ) * (1 + ε)
  let K : ℝ := -((1 + ε)⁻¹ ^ 2 * ∫ u in (1 : ℝ)..a, ψ u)
  have hlim : Tendsto (fun T : ℝ ↦ (1 + ε)⁻¹ ^ 2 + K / ∫ u in (1 : ℝ)..T, ψ u)
      atTop (𝓝 ((1 + ε)⁻¹ ^ 2)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hI)
  refine hlim.congr' ?_
  have hν₁_ne := (unitBallVolume_pos ν₁ hν₁).ne'
  have hν₂_ne := (unitBallVolume_pos ν₂ hν₂).ne'
  filter_upwards [Filter.eventually_gt_atTop (10 : ℝ),
    hI.eventually_gt_atTop (0 : ℝ)] with T hT hIpos
  rw [volume_lowerPerturbedSet_eq hm hn hψ_cont hψ_nonneg ν₁ hν₁ ν₂ hν₂ hε0 hε1 hT,
    volume_targetSetVec_eq hm hn hψ_cont hψ_nonneg ν₁ hν₁ ν₂ hν₂ (by linarith),
    integral_psi_split (a := a) hψ_cont (by dsimp [a]; nlinarith) (by dsimp [a]; nlinarith),
    show (1 + ε) ^ (-2 : ℤ) = (1 + ε)⁻¹ ^ 2 by rw [zpow_neg, zpow_two, inv_pow, sq]]
  dsimp [K, a]; field_simp [hν₁_ne, hν₂_ne, hIpos.ne']; ring

/-- The Lebesgue volume of `lowerPerturbedSet` diverges to `∞` as `T → ∞` whenever
`∑_{t ≥ 1} ψ(t) = ∞`. -/
theorem tendsto_volume_lowerPerturbedSet_atTop {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1)) (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (hψ_nonneg : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r)
    (hψ_div : ¬ Summable (fun t : ℕ ↦ ψ ((t + 1 : ℕ) : ℝ)))
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Tendsto (fun T ↦ (volume (lowerPerturbedSet ψ ν₁ ν₂ T ε)).toReal) atTop atTop := by
  have hI := tendsto_integral_psi_atTop hψ_cont hψ_anti hψ_nonneg hψ_div
  have hc : 0 < (1 + ε) ^ (-2 : ℤ) * unitBallVolume ν₁ * unitBallVolume ν₂ :=
    mul_pos (mul_pos (zpow_pos (by linarith) (-2 : ℤ)) (unitBallVolume_pos ν₁ hν₁))
      (unitBallVolume_pos ν₂ hν₂)
  refine (Filter.Tendsto.const_mul_atTop hc (hI.atTop_add
    (tendsto_const_nhds (x := -(∫ u in (1 : ℝ)..((3 / 2 : ℝ) * (1 + ε)), ψ u))))).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (10 : ℝ)] with T hT
  rw [volume_lowerPerturbedSet_eq hm hn hψ_cont hψ_nonneg ν₁ hν₁ ν₂ hν₂ hε0 hε1 hT,
    integral_psi_split (a := (3 / 2 : ℝ) * (1 + ε)) hψ_cont (by nlinarith) (by nlinarith),
    sub_eq_add_neg]

/-- The Lebesgue volume of `upperPerturbedSet` diverges to `∞` as `T → ∞` whenever
`∑_{t ≥ 1} ψ(t) = ∞`. -/
theorem tendsto_volume_upperPerturbedSet_atTop {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1)) (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (hψ_nonneg : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r)
    (hψ_div : ¬ Summable (fun t : ℕ ↦ ψ ((t + 1 : ℕ) : ℝ)))
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Tendsto (fun T ↦ (volume (upperPerturbedSet ψ ν₁ ν₂ T ε)).toReal) atTop atTop := by
  have hI := tendsto_integral_psi_atTop hψ_cont hψ_anti hψ_nonneg hψ_div
  have hc : 0 < (1 + ε) ^ 2 * unitBallVolume ν₁ * unitBallVolume ν₂ :=
    mul_pos (mul_pos (sq_pos_of_pos (by linarith)) (unitBallVolume_pos ν₁ hν₁))
      (unitBallVolume_pos ν₂ hν₂)
  refine ((Filter.Tendsto.const_mul_atTop hc (hI.atTop_add
    (tendsto_const_nhds (x := -(∫ u in (1 : ℝ)..((3 / 2 : ℝ) / (1 + ε)), ψ u))))).atTop_add
    (tendsto_const_nhds (x := 2 * ψ 1 * unitBallVolume ν₁ * unitBallVolume ν₂))).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (10 : ℝ)] with T hT
  have h1ε : 0 < 1 + ε := by linarith
  rw [volume_upperPerturbedSet_eq hm hn hψ_cont hψ_nonneg ν₁ hν₁ ν₂ hν₂ hε0 hε1 hT,
    integral_psi_split (a := (3 / 2 : ℝ) / (1 + ε)) hψ_cont (by rw [le_div_iff₀ h1ε]; linarith)
      (by rw [div_le_iff₀ h1ε]; nlinarith), sub_eq_add_neg]

end Papers.arxiv_2011_06360
