module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097,
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_10097.Concentration
public import Papers.arxiv_2008_10097.EdgeOrbits

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Gaussian Conditioning Event, Hanson–Wright Bound, and Truncated Second Moment

This module formalizes the conditioning setup, high-probability bound, conditioned second-moment
reduction, and truncated bilinear MGF bound for the Gaussian Wigner model in Section 4.1 of
*Testing Correlation of Unlabeled Random Graphs*
(Wu, Xu, Yu, `arXiv:2008.10097`):

1. **Subgraph edge sums and conditioning event**: `subEdges`,
   `gaussianSqSum`, `gaussianCrossSum`, `gaussianGoodConst`, `gaussianGoodSubsetEvent`,
   `gaussianGoodEvent`, and `gaussianGoodSubsetEventId`.
2. **High-probability lemma**: non-asymptotic exponential
   concentration `gaussianPlantedJointMeasure_real_compl_gaussianGoodEvent_le` via
   `bilinearHansonWright_tail` and `2^n` union bound, plus the asymptotic limit
   `tendsto_gaussianPlantedJointMeasure_real_gaussianGoodEvent_one`.
3. **Conditioned second-moment reduction**:
   `gaussianCondSecondMoment_le`, splitting into `nodeOrbitCount σ 1 ≤ n / 2` (unconditional
   bound) and `n / 2 < nodeOrbitCount σ 1` (truncating `fixedPointFinset σ` edges while
   integrating out all orbits outside `fixedPointEdgeOrbits σ`).
4. **Truncated Gaussian bilinear MGF**:
   `gaussianNull_integral_exp_mul_sum`, `gaussian_truncated_fixedPoint_integral_le`, and
   `gaussian_truncated_fixedPoint_integral_le_exp_sq`.

## Main declarations

- `subEdges`, `gaussianSqSum`, `gaussianCrossSum`, `gaussianGoodConst`,
  `gaussianGoodSubsetEvent`, `gaussianGoodEvent`, `gaussianGoodSubsetEventId`.
- `gaussianPlantedCondMeasure_real_compl_gaussianGoodSubsetEvent_le`,
  `gaussianPlantedJointMeasure_real_compl_gaussianGoodEvent_le`,
  `tendsto_gaussianPlantedJointMeasure_real_gaussianGoodEvent_one`.
- `fixedPointFinset`, `fixedPointEdgeOrbits`,
  `prod_allEdgeOrbits_sdiff_fixedPointEdgeOrbits_eq`, `gaussianCondSecondMoment_le`.
- `gaussianNull_integral_exp_mul_sum`, `gaussian_truncated_fixedPoint_integral_le`,
  `gaussian_truncated_fixedPoint_integral_le_exp_sq`.

## Source correspondence

Source file: `main.tex`:
-  (lines 4059–4070): `gaussianGoodSubsetEvent`, `gaussianGoodEvent`.
-  (lines 4191–4238):
  `gaussianPlantedJointMeasure_real_compl_gaussianGoodEvent_le`,
  `tendsto_gaussianPlantedJointMeasure_real_gaussianGoodEvent_one`.
-  (lines 4243–4336): `gaussianCondSecondMoment_le`.
-  (lines 4349–4397): `gaussianNull_integral_exp_mul_sum`,
  `gaussian_truncated_fixedPoint_integral_le`, `gaussian_truncated_fixedPoint_integral_le_exp_sq`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Finset BigOperators Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2008_10097

/-! ### 1. Subgraph Edge Sums and Gaussian Conditioning Events (`eq:calE-gaussian`) -/

section Events

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Off-diagonal unordered pairs whose endpoints both lie in `S : Finset V`. -/
def subEdges (S : Finset V) : Finset (OffDiagSym2 V) :=
  Finset.univ.filter fun e ↦ ∀ v : V, v ∈ e.1 → v ∈ S

theorem subEdges_def (S : Finset V) :
    subEdges S = Finset.univ.filter fun e : OffDiagSym2 V ↦ ∀ v : V, v ∈ e.1 → v ∈ S := by
  unfold subEdges; rfl

@[simp, grind =]
theorem mem_subEdges_iff {S : Finset V} {e : OffDiagSym2 V} :
    e ∈ subEdges S ↔ ∀ v : V, v ∈ e.1 → v ∈ S := by simp [subEdges_def]

@[simp, grind =]
theorem card_subEdges (S : Finset V) : #(subEdges S) = (#S).choose 2 := by
  have hbij : Fintype.card (OffDiagSym2 S) = #(subEdges S) := by
    refine Finset.card_bij
      (fun e _ ↦ ⟨e.1.map Subtype.val, (Sym2.isDiag_map Subtype.val_injective).not.mpr e.2⟩)
      (fun e _ ↦ mem_subEdges_iff.mpr fun v hv ↦ by
        obtain ⟨w, -, rfl⟩ := Sym2.mem_map.mp hv; exact w.2)
      (fun ⟨e₁, h₁⟩ _ ⟨e₂, h₂⟩ _ h ↦ by
        induction e₁ using Sym2.ind with | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with | _ u₂ v₂ =>
        have h' : s(u₁.1, v₁.1) = s(u₂.1, v₂.1) := by simpa using congrArg Subtype.val h
        rcases Sym2.eq_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [Subtype.ext h1, Subtype.ext h2]
        · simp [Sym2.eq_swap, Subtype.ext h1, Subtype.ext h2])
      (fun ⟨e, he_nd⟩ he ↦ by
        induction e using Sym2.ind with | _ u v =>
        have hu : u ∈ S := (mem_subEdges_iff.mp he) u (by simp)
        have hv : v ∈ S := (mem_subEdges_iff.mp he) v (by simp)
        have huv_nd : ¬ s((⟨u, hu⟩ : S), (⟨v, hv⟩ : S)).IsDiag := by
          simpa [Sym2.mk_isDiag_iff, Subtype.ext_iff] using he_nd
        exact ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv_nd⟩, Finset.mem_univ _, Subtype.ext (by simp)⟩)
  rw [← hbij, Sym2.card_subtype_not_diag, Fintype.card_coe]

/-- Sum of squared Gaussian edge weights over pairs in `S`. -/
def gaussianSqSum (S : Finset V) (A : OffDiagSym2 V → ℝ) : ℝ :=
  ∑ e ∈ subEdges S, A e ^ 2

theorem gaussianSqSum_def (S : Finset V) (A : OffDiagSym2 V → ℝ) :
    gaussianSqSum S A = ∑ e ∈ subEdges S, A e ^ 2 := by unfold gaussianSqSum; rfl

/-- Cross-correlation sum `e_{A ∧ B^π}(S) = ∑_{e ∈ subEdges S} A_e B_{π(e)}`. -/
def gaussianCrossSum (S : Finset V) (π : Equiv.Perm V) (A B : OffDiagSym2 V → ℝ) : ℝ :=
  ∑ e ∈ subEdges S, A e * B (graphEdgePerm π e)

theorem gaussianCrossSum_def (S : Finset V) (π : Equiv.Perm V) (A B : OffDiagSym2 V → ℝ) :
    gaussianCrossSum S π A B = ∑ e ∈ subEdges S, A e * B (graphEdgePerm π e) := by
  unfold gaussianCrossSum; rfl

@[simp, grind =]
theorem gaussianCrossSum_one_relabelGraph (S : Finset V) (π : Equiv.Perm V)
    (A B : OffDiagSym2 V → ℝ) :
    gaussianCrossSum S 1 A (relabelGraph π B) = gaussianCrossSum S π A B := by
  simp [gaussianCrossSum_def, relabelGraph_apply]

/-- Universal deviation constant `C = 256` used in `gaussianGoodEvent`. -/
def gaussianGoodConst : ℝ := 256

theorem gaussianGoodConst_def : gaussianGoodConst = 256 := by unfold gaussianGoodConst; rfl

variable (V) in
/-- Per-subset Gaussian conditioning event `ℰ_S` (`main.tex:4060-4062`). -/
def gaussianGoodSubsetEvent (ρ C : ℝ) (S : Finset V) :
    Set (((OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) × Equiv.Perm V) :=
  {x | ((#S).choose 2 : ℝ) - C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) ≤
        gaussianSqSum S x.1.1 ∧
      ((#S).choose 2 : ℝ) - C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) ≤
        gaussianSqSum S (relabelGraph x.2 x.1.2) ∧
      gaussianCrossSum S x.2 x.1.1 x.1.2 ≤
        ρ * ((#S).choose 2 : ℝ) + C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ)}

theorem gaussianGoodSubsetEvent_def (ρ C : ℝ) (S : Finset V) :
    gaussianGoodSubsetEvent V ρ C S =
      {x | ((#S).choose 2 : ℝ) - C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) ≤
          gaussianSqSum S x.1.1 ∧
        ((#S).choose 2 : ℝ) - C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) ≤
          gaussianSqSum S (relabelGraph x.2 x.1.2) ∧
        gaussianCrossSum S x.2 x.1.1 x.1.2 ≤
          ρ * ((#S).choose 2 : ℝ) + C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ)} := by
  unfold gaussianGoodSubsetEvent; rfl

@[simp, grind =]
theorem mem_gaussianGoodSubsetEvent_iff (ρ C : ℝ) (S : Finset V)
    (x : ((OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) × Equiv.Perm V) :
    x ∈ gaussianGoodSubsetEvent V ρ C S ↔
      ((#S).choose 2 : ℝ) - C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) ≤
        gaussianSqSum S x.1.1 ∧
      ((#S).choose 2 : ℝ) - C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) ≤
        gaussianSqSum S (relabelGraph x.2 x.1.2) ∧
      gaussianCrossSum S x.2 x.1.1 x.1.2 ≤
        ρ * ((#S).choose 2 : ℝ) + C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) := by
  unfold gaussianGoodSubsetEvent; rfl

variable (V) in
/-- Full Gaussian conditioning event `ℰ = ⋂_{|S| ≥ n / 2} ℰ_S`. -/
def gaussianGoodEvent (ρ C : ℝ) :
    Set (((OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) × Equiv.Perm V) :=
  {x | ∀ S : Finset V, (Fintype.card V : ℝ) / 2 ≤ (#S : ℝ) →
    x ∈ gaussianGoodSubsetEvent V ρ C S}

theorem gaussianGoodEvent_def (ρ C : ℝ) :
    gaussianGoodEvent V ρ C =
      {x | ∀ S : Finset V, (Fintype.card V : ℝ) / 2 ≤ (#S : ℝ) →
        x ∈ gaussianGoodSubsetEvent V ρ C S} := by unfold gaussianGoodEvent; rfl

@[simp, grind =]
theorem mem_gaussianGoodEvent_iff (ρ C : ℝ)
    (x : ((OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) × Equiv.Perm V) :
    x ∈ gaussianGoodEvent V ρ C ↔
      ∀ S : Finset V, (Fintype.card V : ℝ) / 2 ≤ (#S : ℝ) →
        x ∈ gaussianGoodSubsetEvent V ρ C S := by unfold gaussianGoodEvent; rfl

variable (V) in
/-- Fixed-`π = 1` projection of `gaussianGoodSubsetEvent V ρ C S` onto graph pairs `(A, B)`. -/
def gaussianGoodSubsetEventId (ρ C : ℝ) (S : Finset V) :
    Set ((OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) :=
  {q | ((#S).choose 2 : ℝ) - C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) ≤
        gaussianSqSum S q.1 ∧
      ((#S).choose 2 : ℝ) - C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) ≤
        gaussianSqSum S q.2 ∧
      gaussianCrossSum S 1 q.1 q.2 ≤
        ρ * ((#S).choose 2 : ℝ) + C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ)}

theorem gaussianGoodSubsetEventId_def (ρ C : ℝ) (S : Finset V) :
    gaussianGoodSubsetEventId V ρ C S =
      {q | ((#S).choose 2 : ℝ) - C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) ≤
          gaussianSqSum S q.1 ∧
        ((#S).choose 2 : ℝ) - C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) ≤
          gaussianSqSum S q.2 ∧
        gaussianCrossSum S 1 q.1 q.2 ≤
          ρ * ((#S).choose 2 : ℝ) + C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ)} := by
  unfold gaussianGoodSubsetEventId; rfl

@[simp, grind =]
theorem mem_gaussianGoodSubsetEventId_iff (ρ C : ℝ) (S : Finset V)
    (q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) :
    q ∈ gaussianGoodSubsetEventId V ρ C S ↔
      ((#S).choose 2 : ℝ) - C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) ≤
        gaussianSqSum S q.1 ∧
      ((#S).choose 2 : ℝ) - C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) ≤
        gaussianSqSum S q.2 ∧
      gaussianCrossSum S 1 q.1 q.2 ≤
        ρ * ((#S).choose 2 : ℝ) + C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) := by
  unfold gaussianGoodSubsetEventId; rfl

theorem relabelGraph_mem_gaussianGoodSubsetEventId_iff (ρ C : ℝ) (S : Finset V)
    (π : Equiv.Perm V) (q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) :
    (q.1, relabelGraph π q.2) ∈ gaussianGoodSubsetEventId V ρ C S ↔
      (q, π) ∈ gaussianGoodSubsetEvent V ρ C S := by
  simp [mem_gaussianGoodSubsetEventId_iff, mem_gaussianGoodSubsetEvent_iff]

private lemma measurable_gaussianSqSum (S : Finset V) :
    Measurable (fun A : OffDiagSym2 V → ℝ ↦ gaussianSqSum S A) := by
  simp_rw [gaussianSqSum_def]
  exact Finset.measurable_sum _ fun e _ ↦ (measurable_pi_apply e).pow_const 2

private lemma measurable_gaussianCrossSum (S : Finset V) (π : Equiv.Perm V) :
    Measurable (fun q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦
      gaussianCrossSum S π q.1 q.2) := by
  simp_rw [gaussianCrossSum_def]
  exact Finset.measurable_sum _ fun e _ ↦ ((measurable_pi_apply e).comp measurable_fst).mul
    ((measurable_pi_apply (graphEdgePerm π e)).comp measurable_snd)

theorem measurableSet_gaussianGoodSubsetEventId (ρ C : ℝ) (S : Finset V) :
    MeasurableSet (gaussianGoodSubsetEventId V ρ C S) := by
  rw [gaussianGoodSubsetEventId_def]
  exact (measurableSet_le measurable_const ((measurable_gaussianSqSum S).comp measurable_fst)).inter
    ((measurableSet_le measurable_const ((measurable_gaussianSqSum S).comp measurable_snd)).inter
      (measurableSet_le (measurable_gaussianCrossSum S 1) measurable_const))

theorem measurableSet_gaussianGoodSubsetEvent_slice (ρ C : ℝ) (S : Finset V)
    (π : Equiv.Perm V) :
    MeasurableSet {q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) |
      (q, π) ∈ gaussianGoodSubsetEvent V ρ C S} := by
  rw [show {q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) |
      (q, π) ∈ gaussianGoodSubsetEvent V ρ C S} =
      (fun q ↦ (q.1, relabelGraph π q.2)) ⁻¹' (gaussianGoodSubsetEventId V ρ C S) from
    Set.ext fun q ↦ (relabelGraph_mem_gaussianGoodSubsetEventId_iff ρ C S π q).symm]
  exact (measurableSet_gaussianGoodSubsetEventId ρ C S).preimage
    (measurable_fst.prodMk ((measurable_relabelGraph π).comp measurable_snd))

end Events

section
variable (V : Type*) [Fintype V] [DecidableEq V]

theorem measurableSet_gaussianGoodSubsetEvent
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (ρ C : ℝ) (S : Finset V) :
    MeasurableSet (gaussianGoodSubsetEvent V ρ C S) := by
  rw [show gaussianGoodSubsetEvent V ρ C S = ⋃ π : Equiv.Perm V,
      {q | (q, π) ∈ gaussianGoodSubsetEvent V ρ C S} ×ˢ ({π} : Set (Equiv.Perm V)) from
    Set.ext fun ⟨q, π⟩ ↦ by simp]
  exact MeasurableSet.iUnion fun π ↦
    (measurableSet_gaussianGoodSubsetEvent_slice ρ C S π).prod (measurableSet_singleton π)

theorem measurableSet_gaussianGoodEvent
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (ρ C : ℝ) :
    MeasurableSet (gaussianGoodEvent V ρ C) := by
  rw [show gaussianGoodEvent V ρ C = ⋂ S ∈ Finset.univ.filter (fun S : Finset V ↦
      (Fintype.card V : ℝ) / 2 ≤ (#S : ℝ)), gaussianGoodSubsetEvent V ρ C S from
    Set.ext fun x ↦ by simp [gaussianGoodEvent_def]]
  exact Finset.measurableSet_biInter _ fun S _ ↦ measurableSet_gaussianGoodSubsetEvent V ρ C S

end

/-! ### 2. High-Probability Lemma (`lmm:condition_Gaussian`, `main.tex:4191-4238`) -/

section HighProb

private lemma bivariateGaussian_one_eq_map_diag :
    bivariateGaussian 1 = (gaussianReal 0 1).map (fun x : ℝ ↦ (x, x)) := by
  rw [bivariateGaussian_def]
  have hfn : (fun p : ℝ × ℝ ↦ (p.1, 1 * p.1 + √(1 - 1 ^ 2) * p.2)) =
      (fun x : ℝ ↦ (x, x)) ∘ Prod.fst := by ext p <;> simp
  rw [hfn, ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod]; simp

private lemma bilinearHansonWright_abs_sum_mul_le {ι Ω : Type*}
    [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ : ℝ} (hρ : |ρ| ≤ 1) {X Y : ι → Ω → ℝ}
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (bivariateGaussian ρ) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |(∑ i : ι, X i ω * Y i ω) - ρ * (Fintype.card ι : ℝ)|} ≤
      2 * Real.exp (-(1 / 128 : ℝ) * min (t ^ 2 / (Fintype.card ι : ℝ)) t) := by
  classical
  let M : Matrix ι ι ℝ := 1
  have hM_ne : M ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    intro h0; have := congr_fun (congr_fun h0 i₀) i₀; simp [M] at this
  have htr : M.trace = (Fintype.card ι : ℝ) := by simp [M, Matrix.trace, Matrix.diag]
  have hF : (∑ i : ι, ∑ j : ι, M i j ^ 2) = (Fintype.card ι : ℝ) := by simp [M, Matrix.one_apply]
  have hnorm_le : ‖M‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hnorm_pos : 0 < ‖M‖ := norm_pos_iff.mpr hM_ne
  have hbilin (ω : Ω) : (∑ i : ι, ∑ j : ι, X i ω * M i j * Y j ω) = ∑ i : ι, X i ω * Y i ω :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [M, hji.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [M]
  have hsub : {ω | t ≤ |(∑ i : ι, X i ω * Y i ω) - ρ * (Fintype.card ι : ℝ)|} ⊆
      {ω | t ≤ |(∑ i : ι, ∑ j : ι, X i ω * M i j * Y j ω) - ρ * M.trace|} := fun ω hω ↦ by
    change t ≤ |(∑ i : ι, ∑ j : ι, X i ω * M i j * Y j ω) - ρ * M.trace|; rwa [hbilin, htr]
  refine (measureReal_mono hsub).trans ((bilinearHansonWright_tail hρ hind hlaw hM_ne ht).trans ?_)
  rw [hF]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  have ht_div : t ≤ t / ‖M‖ := (le_div_iff₀ hnorm_pos).mpr (by nlinarith)
  linarith [min_le_min_left (t ^ 2 / (Fintype.card ι : ℝ)) ht_div]

/-- Per-subset failure probability bound for `gaussianGoodSubsetEvent V ρ 256 S` (`main.tex:4201`)
under `gaussianPlantedCondMeasure V ρ π`. -/
theorem gaussianPlantedCondMeasure_real_compl_gaussianGoodSubsetEvent_le
    {V : Type*} [Fintype V] [DecidableEq V] (hn : 4 ≤ Fintype.card V)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (π : Equiv.Perm V) {S : Finset V}
    (hS : (Fintype.card V : ℝ) / 2 ≤ (#S : ℝ)) :
    (gaussianPlantedCondMeasure V ρ π).real
        {q | (q, π) ∉ gaussianGoodSubsetEvent V ρ gaussianGoodConst S} ≤
      6 * Real.exp (-2 * (Fintype.card V : ℝ)) := by
  set n : ℕ := Fintype.card V
  set m : ℕ := (#S).choose 2
  set t : ℝ := gaussianGoodConst * (n : ℝ) ^ (3 / 2 : ℝ)
  have hS2 : 2 ≤ #S := by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (#S : ℝ))
  have hm1 : 1 ≤ m := Nat.choose_pos hS2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm_le : (m : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have h2m : 2 * m ≤ (#S) * (#S) := by
      simpa [m] using two_mul_choose_two (#S) ▸ Nat.mul_le_mul_left (#S) (Nat.sub_le (#S) 1)
    have hSn : (#S : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_univ S
    have h2mr : (2 : ℝ) * (m : ℝ) ≤ (#S : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h2m
    nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by dsimp [n]; exact_mod_cast (by omega : 0 < Fintype.card V)
  have ht_nn : 0 ≤ t := by dsimp [t]; rw [gaussianGoodConst_def]; positivity
  have hcard_sub : Fintype.card (subEdges S) = m := by rw [Fintype.card_coe, card_subEdges]
  have _ : Nonempty (subEdges S) := Fintype.card_pos_iff.mp (hcard_sub.symm ▸ hm1)
  have hexp_bound : 2 * Real.exp (-(1 / 128 : ℝ) * min (t ^ 2 / (m : ℝ)) t) ≤
      2 * Real.exp (-2 * (n : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    have ht_eq : t = 256 * (n : ℝ) ^ (3 / 2 : ℝ) := by dsimp [t]; rw [gaussianGoodConst_def]
    have ht_ge : 256 * (n : ℝ) ≤ t := by
      rw [ht_eq]
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by dsimp [n]; exact_mod_cast (by omega : 1 ≤ Fintype.card V)
      have hrp : (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
      linarith
    have htsq : t ^ 2 = 256 ^ 2 * (n : ℝ) ^ 3 := by
      rw [ht_eq, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 2 : ℝ)) 2,
        ← Real.rpow_mul hn_pos.le]; norm_num
    have hquad : 2 * (n : ℝ) ≤ (1 / 128 : ℝ) * (t ^ 2 / (m : ℝ)) := by
      have hdiv : 2 * 256 ^ 2 * (n : ℝ) ≤ t ^ 2 / (m : ℝ) := by
        rw [htsq, le_div_iff₀ hm_pos]
        exact le_trans (mul_le_mul_of_nonneg_left hm_le (by positivity)) (by linarith)
      linarith
    have hmin : 2 * (n : ℝ) ≤ (1 / 128 : ℝ) * min (t ^ 2 / (m : ℝ)) t := by
      rw [mul_min_of_nonneg _ _ (by norm_num)]; exact le_min hquad (by linarith)
    linarith
  let P_pair := Measure.pi fun _ : OffDiagSym2 V ↦ bivariateGaussian ρ
  let Φ_π : (OffDiagSym2 V → ℝ × ℝ) → (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) :=
    fun f ↦ (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2)
  have hΦ_meas : Measurable Φ_π :=
    (measurable_pi_iff.mpr fun e ↦ measurable_fst.comp (measurable_pi_apply e)).prodMk
      (measurable_pi_iff.mpr fun e ↦
        measurable_snd.comp (measurable_pi_apply ((graphEdgePerm π)⁻¹ e)))
  have hind_pair : iIndepFun (fun (e : subEdges S) (f : OffDiagSym2 V → ℝ × ℝ) ↦
      ((f e.1).1, (f e.1).2)) P_pair :=
    (iIndepFun_pi (μ := fun _ : OffDiagSym2 V ↦ bivariateGaussian ρ)
      fun _ ↦ measurable_id.aemeasurable).precomp Subtype.val_injective
  have hlaw_pair : ∀ e : subEdges S,
      HasLaw (fun f : OffDiagSym2 V → ℝ × ℝ ↦ ((f e.1).1, (f e.1).2))
        (bivariateGaussian ρ) P_pair := fun e ↦
    ⟨(measurable_pi_apply e.1).aemeasurable, (measurePreserving_eval _ e.1).map_eq⟩
  have hind_11 : iIndepFun (fun (e : subEdges S) (f : OffDiagSym2 V → ℝ × ℝ) ↦
      ((f e.1).1, (f e.1).1)) P_pair :=
    hind_pair.comp (fun _ p ↦ (p.1, p.1)) fun _ ↦ measurable_fst.prodMk measurable_fst
  have hlaw_11 : ∀ e : subEdges S,
      HasLaw (fun f : OffDiagSym2 V → ℝ × ℝ ↦ ((f e.1).1, (f e.1).1))
        (bivariateGaussian 1) P_pair := fun e ↦ by
    refine ⟨((measurable_fst.comp (measurable_pi_apply e.1)).prodMk
      (measurable_fst.comp (measurable_pi_apply e.1))).aemeasurable, ?_⟩
    rw [bivariateGaussian_one_eq_map_diag, ← bivariateGaussian_map_fst ρ]
    change P_pair.map
      ((fun x : ℝ ↦ (x, x)) ∘ Prod.fst ∘ (fun f : OffDiagSym2 V → ℝ × ℝ ↦ f e.1)) = _
    rw [← Measure.map_map (by fun_prop) (measurable_fst.comp (measurable_pi_apply e.1)),
      ← Measure.map_map measurable_fst (measurable_pi_apply e.1), (hlaw_pair e).map_eq]
  have hind_22 : iIndepFun (fun (e : subEdges S) (f : OffDiagSym2 V → ℝ × ℝ) ↦
      ((f e.1).2, (f e.1).2)) P_pair :=
    hind_pair.comp (fun _ p ↦ (p.2, p.2)) fun _ ↦ measurable_snd.prodMk measurable_snd
  have hlaw_22 : ∀ e : subEdges S,
      HasLaw (fun f : OffDiagSym2 V → ℝ × ℝ ↦ ((f e.1).2, (f e.1).2))
        (bivariateGaussian 1) P_pair := fun e ↦ by
    refine ⟨((measurable_snd.comp (measurable_pi_apply e.1)).prodMk
      (measurable_snd.comp (measurable_pi_apply e.1))).aemeasurable, ?_⟩
    rw [bivariateGaussian_one_eq_map_diag, ← bivariateGaussian_map_snd hρ]
    change P_pair.map
      ((fun x : ℝ ↦ (x, x)) ∘ Prod.snd ∘ (fun f : OffDiagSym2 V → ℝ × ℝ ↦ f e.1)) = _
    rw [← Measure.map_map (by fun_prop) (measurable_snd.comp (measurable_pi_apply e.1)),
      ← Measure.map_map measurable_snd (measurable_pi_apply e.1), (hlaw_pair e).map_eq]
  have hexp_bound' :
      2 * Real.exp (-(1 / 128 : ℝ) * min (t ^ 2 / (Fintype.card (subEdges S) : ℝ)) t) ≤
      2 * Real.exp (-2 * (n : ℝ)) := by rwa [hcard_sub]
  have hhw1 := (bilinearHansonWright_abs_sum_mul_le (by norm_num : |(1 : ℝ)| ≤ 1) hind_11 hlaw_11
    ht_nn).trans hexp_bound'
  have hhw2 := (bilinearHansonWright_abs_sum_mul_le (by norm_num : |(1 : ℝ)| ≤ 1) hind_22 hlaw_22
    ht_nn).trans hexp_bound'
  have hhw3 := (bilinearHansonWright_abs_sum_mul_le hρ hind_pair hlaw_pair ht_nn).trans hexp_bound'
  rw [hcard_sub] at hhw1 hhw2 hhw3
  have hm_slice : MeasurableSet {q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) |
      (q, π) ∉ gaussianGoodSubsetEvent V ρ gaussianGoodConst S} :=
    (measurableSet_gaussianGoodSubsetEvent_slice ρ gaussianGoodConst S π).compl
  rw [gaussianPlantedCondMeasure_def, map_measureReal_apply hΦ_meas hm_slice]
  let A₁ : Set (OffDiagSym2 V → ℝ × ℝ) :=
    {f | t ≤ |(∑ e : subEdges S, (f e.1).1 * (f e.1).1) - 1 * (m : ℝ)|}
  let A₂ : Set (OffDiagSym2 V → ℝ × ℝ) :=
    {f | t ≤ |(∑ e : subEdges S, (f e.1).2 * (f e.1).2) - 1 * (m : ℝ)|}
  let A₃ : Set (OffDiagSym2 V → ℝ × ℝ) :=
    {f | t ≤ |(∑ e : subEdges S, (f e.1).1 * (f e.1).2) - ρ * (m : ℝ)|}
  have hsub : Φ_π ⁻¹' {q | (q, π) ∉ gaussianGoodSubsetEvent V ρ gaussianGoodConst S} ⊆
      A₁ ∪ A₂ ∪ A₃ := by
    intro f hf
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_gaussianGoodSubsetEvent_iff, not_and,
      not_le] at hf
    have hsq1 : gaussianSqSum S (Φ_π f).1 = ∑ e : subEdges S, (f e.1).1 * (f e.1).1 := by
      rw [gaussianSqSum_def, ← Finset.sum_coe_sort (subEdges S)]
      exact Finset.sum_congr rfl fun e _ ↦ by dsimp [Φ_π]; ring
    have hsq2 : gaussianSqSum S (relabelGraph π (Φ_π f).2) =
        ∑ e : subEdges S, (f e.1).2 * (f e.1).2 := by
      rw [gaussianSqSum_def, ← Finset.sum_coe_sort (subEdges S)]
      exact Finset.sum_congr rfl fun e _ ↦ by dsimp [Φ_π]; simp; ring
    have hcross : gaussianCrossSum S π (Φ_π f).1 (Φ_π f).2 =
        ∑ e : subEdges S, (f e.1).1 * (f e.1).2 := by
      rw [gaussianCrossSum_def, ← Finset.sum_coe_sort (subEdges S)]
      exact Finset.sum_congr rfl fun e _ ↦ by dsimp [Φ_π]; simp
    by_cases h1 : (m : ℝ) - t ≤ ∑ e : subEdges S, (f e.1).1 * (f e.1).1
    · by_cases h2 : (m : ℝ) - t ≤ ∑ e : subEdges S, (f e.1).2 * (f e.1).2
      · have h3 := hf (by rwa [hsq1]) (by rwa [hsq2]); rw [hcross] at h3
        refine Or.inr (show t ≤ |(∑ e : subEdges S, (f e.1).1 * (f e.1).2) - ρ * (m : ℝ)|
          from le_trans ?_ (le_abs_self _))
        dsimp only [m, n, t] at *; linarith
      · refine Or.inl (Or.inr (show t ≤
            |(∑ e : subEdges S, (f e.1).2 * (f e.1).2) - 1 * (m : ℝ)| from
          le_trans ?_ (neg_le_abs _)))
        dsimp only [m, n, t] at *; linarith
    · refine Or.inl (Or.inl (show t ≤
          |(∑ e : subEdges S, (f e.1).1 * (f e.1).1) - 1 * (m : ℝ)| from
        le_trans ?_ (neg_le_abs _)))
      dsimp only [m, n, t] at *; linarith
  have hP := (measureReal_mono (μ := P_pair) hsub).trans
    ((measureReal_union_le (μ := P_pair) (A₁ ∪ A₂) A₃).trans
      (add_le_add (measureReal_union_le (μ := P_pair) A₁ A₂) le_rfl))
  linarith

/-- Non-asymptotic high-probability bound for `gaussianGoodEvent V ρ 256`
(, `main.tex:4191-4238`):
for `4 ≤ Fintype.card V` and `|ρ| ≤ 1`,
`(gaussianPlantedJointMeasure V ρ).real (gaussianGoodEvent V ρ 256)ᶜ ≤ 6 * exp (-card V)`. -/
theorem gaussianPlantedJointMeasure_real_compl_gaussianGoodEvent_le
    (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (hn : 4 ≤ Fintype.card V) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (gaussianPlantedJointMeasure V ρ).real (gaussianGoodEvent V ρ gaussianGoodConst)ᶜ ≤
      6 * Real.exp (-(Fintype.card V : ℝ)) := by
  set n : ℕ := Fintype.card V
  have hmE : MeasurableSet (gaussianGoodEvent V ρ gaussianGoodConst)ᶜ :=
    (measurableSet_gaussianGoodEvent V ρ gaussianGoodConst).compl
  have hcond : ∀ π : Equiv.Perm V,
      ((gaussianPlantedCondMeasure V ρ π).map (fun p ↦ (p, π))).real
        (gaussianGoodEvent V ρ gaussianGoodConst)ᶜ ≤ 6 * Real.exp (-(n : ℝ)) := fun π ↦ by
    rw [map_measureReal_apply (by fun_prop) hmE]
    let ℱ : Finset (Finset V) := Finset.univ.filter fun S : Finset V ↦ (n : ℝ) / 2 ≤ (#S : ℝ)
    have hpre : (fun p ↦ (p, π)) ⁻¹' (gaussianGoodEvent V ρ gaussianGoodConst)ᶜ =
        ⋃ S ∈ ℱ, {p | (p, π) ∉ gaussianGoodSubsetEvent V ρ gaussianGoodConst S} := by
      ext p; simp [ℱ, n]
    rw [hpre]
    have hsum : (gaussianPlantedCondMeasure V ρ π).real
        (⋃ S ∈ ℱ, {p | (p, π) ∉ gaussianGoodSubsetEvent V ρ gaussianGoodConst S}) ≤
        ∑ S ∈ ℱ, (gaussianPlantedCondMeasure V ρ π).real
          {p | (p, π) ∉ gaussianGoodSubsetEvent V ρ gaussianGoodConst S} :=
      measureReal_biUnion_finset_le _ _
    have hterm : ∑ S ∈ ℱ, (gaussianPlantedCondMeasure V ρ π).real
        {p | (p, π) ∉ gaussianGoodSubsetEvent V ρ gaussianGoodConst S} ≤
        (#ℱ : ℝ) * (6 * Real.exp (-2 * (n : ℝ))) :=
      (Finset.sum_le_sum fun S hS ↦ gaussianPlantedCondMeasure_real_compl_gaussianGoodSubsetEvent_le
        hn hρ π (Finset.mem_filter.mp hS).2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hcard_le : (#ℱ : ℝ) ≤ (2 : ℝ) ^ n := by
      have hsub : #ℱ ≤ #(Finset.univ : Finset (Finset V)) :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_univ, Fintype.card_finset] at hsub; exact_mod_cast hsub
    have hpow_le : (2 : ℝ) ^ n * (6 * Real.exp (-2 * (n : ℝ))) ≤ 6 * Real.exp (-(n : ℝ)) := by
      have hlog2 : Real.log 2 ≤ 1 := by
        simpa [Real.log_exp] using Real.log_le_log zero_lt_two
          (Real.exp_one_gt_d9.le.trans' (by norm_num))
      have h2exp : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, mul_comm]
      rw [h2exp, show Real.exp ((n : ℝ) * Real.log 2) * (6 * Real.exp (-2 * (n : ℝ))) =
          6 * Real.exp ((n : ℝ) * Real.log 2 + -2 * (n : ℝ)) by rw [Real.exp_add]; ring]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [Nat.cast_nonneg (α := ℝ) n])) (by norm_num)
    exact hsum.trans (hterm.trans ((mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans
      hpow_le))
  have hbind : (gaussianPlantedJointMeasure V ρ) (gaussianGoodEvent V ρ gaussianGoodConst)ᶜ ≤
      ENNReal.ofReal (6 * Real.exp (-(n : ℝ))) := by
    rw [gaussianPlantedJointMeasure_def,
      Measure.bind_apply hmE (measurable_of_finite _).aemeasurable]
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (6 * Real.exp (-(n : ℝ)))) fun π ↦ ?_).trans
      (by rw [lintegral_const, measure_univ, mul_one])
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal (hcond π)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbind).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Asymptotic `1 - o(1)` limit for `gaussianGoodEvent (Fin n) (ρ n) 256`. -/
theorem tendsto_gaussianPlantedJointMeasure_real_gaussianGoodEvent_one
    {ρ : ℕ → ℝ} (hρ : ∀ᶠ n in atTop, |ρ n| ≤ 1) :
    Tendsto (fun n ↦ (gaussianPlantedJointMeasure (Fin n) (ρ n)).real
      (gaussianGoodEvent (Fin n) (ρ n) gaussianGoodConst)) atTop (𝓝 1) := by
  have hexp_zero : Tendsto (fun n : ℕ ↦ 6 * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).const_mul (6 : ℝ)
  have hcompl_zero : Tendsto (fun n : ℕ ↦ (gaussianPlantedJointMeasure (Fin n) (ρ n)).real
      (gaussianGoodEvent (Fin n) (ρ n) gaussianGoodConst)ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hexp_zero
    filter_upwards [eventually_ge_atTop 4, hρ] with n hn hρn
    simpa using gaussianPlantedJointMeasure_real_compl_gaussianGoodEvent_le (Fin n)
      (by simpa using hn) hρn
  have heq : (fun n : ℕ ↦ (gaussianPlantedJointMeasure (Fin n) (ρ n)).real
      (gaussianGoodEvent (Fin n) (ρ n) gaussianGoodConst)) = fun n : ℕ ↦
      1 - (gaussianPlantedJointMeasure (Fin n) (ρ n)).real
        (gaussianGoodEvent (Fin n) (ρ n) gaussianGoodConst)ᶜ := funext fun n ↦ by
    rw [probReal_compl_eq_one_sub (measurableSet_gaussianGoodEvent (Fin n) _ _)]; ring
  rw [heq]; simpa using tendsto_const_nhds.sub hcompl_zero

end HighProb

/-! ### 3. Fixed-Point Orbit Split and Conditioned Second-Moment Reduction -/

section ConditionedSecondMoment

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Fixed points `F = {v : V | σ v = v}` of `σ : Equiv.Perm V`. -/
def fixedPointFinset (σ : Equiv.Perm V) : Finset V :=
  Finset.univ.filter fun v ↦ σ v = v

theorem fixedPointFinset_def (σ : Equiv.Perm V) :
    fixedPointFinset σ = Finset.univ.filter fun v ↦ σ v = v := by
  unfold fixedPointFinset; rfl

@[simp, grind =]
theorem mem_fixedPointFinset {σ : Equiv.Perm V} {v : V} :
    v ∈ fixedPointFinset σ ↔ σ v = v := by
  simp [fixedPointFinset_def]

@[simp, grind =]
theorem card_fixedPointFinset (σ : Equiv.Perm V) :
    #(fixedPointFinset σ) = nodeOrbitCount σ 1 := by
  have heq : fixedPointFinset σ = Finset.univ.filter fun v ↦ σ.cycleLength v = 1 := by
    ext v; simp [Equiv.Perm.cycleLength_eq_one_iff]
  rw [heq, nodeOrbitCount_def, card_filter_orbit_eq σ 1, one_mul]

/-- The set `𝒪_1 = {{e} | e ∈ subEdges (fixedPointFinset σ)}` of fixed-point edge orbits. -/
def fixedPointEdgeOrbits (σ : Equiv.Perm V) : Finset (Finset (OffDiagSym2 V)) :=
  (subEdges (fixedPointFinset σ)).image (edgeOrbit σ)

theorem fixedPointEdgeOrbits_def (σ : Equiv.Perm V) :
    fixedPointEdgeOrbits σ = (subEdges (fixedPointFinset σ)).image (edgeOrbit σ) := by
  unfold fixedPointEdgeOrbits; rfl

theorem graphEdgePerm_eq_self_of_mem_subEdges {σ : Equiv.Perm V} {e : OffDiagSym2 V}
    (he : e ∈ subEdges (fixedPointFinset σ)) : graphEdgePerm σ e = e := by
  apply Subtype.ext; rw [graphEdgePerm_apply_val]; rcases e with ⟨e', hnd⟩
  induction e' using Sym2.ind with | _ u v =>
  have hu : σ u = u := mem_fixedPointFinset.mp ((mem_subEdges_iff.mp he) u (by simp))
  have hv : σ v = v := mem_fixedPointFinset.mp ((mem_subEdges_iff.mp he) v (by simp))
  simp [hu, hv]

theorem edgeOrbit_eq_singleton_of_mem_subEdges {σ : Equiv.Perm V} {e : OffDiagSym2 V}
    (he : e ∈ subEdges (fixedPointFinset σ)) : edgeOrbit σ e = {e} := by
  ext e'; rw [mem_edgeOrbit_iff, Finset.mem_singleton]
  have hfix : graphEdgePerm σ e = e := graphEdgePerm_eq_self_of_mem_subEdges he
  have hpow : ∀ m : ℤ, ((graphEdgePerm σ) ^ m) e = e := fun m ↦ Function.IsFixedPt.perm_zpow hfix m
  exact ⟨fun ⟨m, hm⟩ ↦ by rw [← hm, hpow m], fun h ↦ h ▸ Equiv.Perm.SameCycle.rfl⟩

theorem fixedPointEdgeOrbits_subset_allEdgeOrbits (σ : Equiv.Perm V) :
    fixedPointEdgeOrbits σ ⊆ allEdgeOrbits σ := by
  intro O hO; rw [fixedPointEdgeOrbits_def] at hO
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hO
  rw [allEdgeOrbits_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ e)

theorem mem_subEdges_fixedPointFinset_of_mem_edgeOrbit {σ : Equiv.Perm V}
    {O : Finset (OffDiagSym2 V)} (hO : O ∈ fixedPointEdgeOrbits σ) {e : OffDiagSym2 V}
    (he : e ∈ O) : e ∈ subEdges (fixedPointFinset σ) := by
  rw [fixedPointEdgeOrbits_def] at hO; obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp hO
  rw [edgeOrbit_eq_singleton_of_mem_subEdges he₀, Finset.mem_singleton] at he; rwa [he]

theorem notMem_subEdges_fixedPointFinset_of_mem_sdiff {σ : Equiv.Perm V}
    {O : Finset (OffDiagSym2 V)} (hO : O ∈ allEdgeOrbits σ \ fixedPointEdgeOrbits σ)
    {e : OffDiagSym2 V} (he : e ∈ O) : e ∉ subEdges (fixedPointFinset σ) := by
  intro he_sub; obtain ⟨hO_all, hO_not⟩ := Finset.mem_sdiff.mp hO; apply hO_not
  rw [allEdgeOrbits_def] at hO_all; obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp hO_all
  rw [edgeOrbit_eq_iff_sameCycle.mpr (mem_edgeOrbit_iff.mp he), fixedPointEdgeOrbits_def]
  exact Finset.mem_image_of_mem _ he_sub

/-- Product over `allEdgeOrbits σ \ fixedPointEdgeOrbits σ` splits into `n_2` 1-orbits, `N_2`
2-orbits, and `k ≥ 3` orbits (`main.tex:4412-4413`). -/
theorem prod_allEdgeOrbits_sdiff_fixedPointEdgeOrbits_eq {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm V) :
    (∏ O ∈ allEdgeOrbits σ \ fixedPointEdgeOrbits σ, (1 - ρ ^ (2 * #O))⁻¹) =
      ((1 - ρ ^ 2)⁻¹) ^ (nodeOrbitCount σ 2) *
        ((1 - ρ ^ 4)⁻¹) ^ (edgeOrbitCount σ 2) *
        ∏ k ∈ Finset.Icc 3 ((Fintype.card V).choose 2),
          ((1 - ρ ^ (2 * k))⁻¹) ^ (edgeOrbitCount σ k) := by
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hsplit := Finset.prod_sdiff (fixedPointEdgeOrbits_subset_allEdgeOrbits σ)
    (f := fun O : Finset (OffDiagSym2 V) ↦ (1 - ρ ^ (2 * #O))⁻¹)
  have hfix : (∏ O ∈ fixedPointEdgeOrbits σ, (1 - ρ ^ (2 * #O))⁻¹) =
      ((1 - ρ ^ 2)⁻¹) ^ ((nodeOrbitCount σ 1).choose 2) := by
    rw [fixedPointEdgeOrbits_def,
      Finset.prod_image (f := fun O ↦ (1 - ρ ^ (2 * #O))⁻¹) (g := edgeOrbit σ) fun e₁ he₁ e₂ he₂
        h ↦ by
      simpa [edgeOrbit_eq_singleton_of_mem_subEdges he₁,
        edgeOrbit_eq_singleton_of_mem_subEdges he₂] using h]
    rw [Finset.prod_congr rfl (fun e he ↦ by
        rw [edgeOrbit_eq_singleton_of_mem_subEdges he, Finset.card_singleton, mul_one]),
      Finset.prod_const, card_subEdges, card_fixedPointFinset]
  have hcard_lt : ∀ {O}, O ∈ allEdgeOrbits σ →
      #O ∈ Finset.Icc 1 ((Fintype.card V).choose 2) := fun {O} hO ↦ by
    obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp (allEdgeOrbits_def σ ▸ hO)
    rw [Finset.mem_Icc, card_edgeOrbit]
    exact ⟨(graphEdgePerm σ).cycleLength_pos e₀,
      ((graphEdgePerm σ).cycleLength_le_card e₀).trans_eq Sym2.card_subtype_not_diag⟩
  have htot : (∏ O ∈ allEdgeOrbits σ, (1 - ρ ^ (2 * #O))⁻¹) =
      ((1 - ρ ^ 2)⁻¹) ^ ((nodeOrbitCount σ 1).choose 2) *
        (((1 - ρ ^ 2)⁻¹) ^ (nodeOrbitCount σ 2) * ((1 - ρ ^ 4)⁻¹) ^ (edgeOrbitCount σ 2) *
          ∏ k ∈ Finset.Icc 3 ((Fintype.card V).choose 2),
            ((1 - ρ ^ (2 * k))⁻¹) ^ (edgeOrbitCount σ k)) := by
    have hfib : (∏ O ∈ allEdgeOrbits σ, (1 - ρ ^ (2 * #O))⁻¹) =
        ∏ k ∈ Finset.Icc 1 ((Fintype.card V).choose 2),
          ((1 - ρ ^ (2 * k))⁻¹) ^ (edgeOrbitCount σ k) := by
      rw [← Finset.prod_fiberwise_of_maps_to (fun _ hO ↦ hcard_lt hO)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Finset.prod_congr rfl (fun _ hO ↦ by rw [(Finset.mem_filter.mp hO).2]),
        Finset.prod_const, ← edgeOrbitCount_def]
    set m := max 2 ((Fintype.card V).choose 2)
    have hzero : ∀ k, (Fintype.card V).choose 2 < k → edgeOrbitCount σ k = 0 := fun k hk ↦ by
      rw [edgeOrbitCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun O hO _ ↦ by have := (Finset.mem_Icc.mp (hcard_lt hO)).2; omega
    have hext (a : ℕ) :
        (∏ k ∈ Finset.Icc a ((Fintype.card V).choose 2),
          ((1 - ρ ^ (2 * k))⁻¹) ^ (edgeOrbitCount σ k)) =
        ∏ k ∈ Finset.Icc a m, ((1 - ρ ^ (2 * k))⁻¹) ^ (edgeOrbitCount σ k) :=
      Finset.prod_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun k hk hnot ↦ by
        simp only [Finset.mem_Icc] at hk hnot
        rw [hzero k (by omega), pow_zero]
    rw [hfib, hext 1, show Finset.Icc 1 m = insert 1 (insert 2 (Finset.Icc 3 m)) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp), Finset.prod_insert (by simp), ← hext 3,
      edgeOrbitCount_one, pow_add, mul_one, show 2 * 2 = 4 by norm_num]
    ring
  rw [hfix, htot] at hsplit
  have hne : ((1 - ρ ^ 2)⁻¹) ^ ((nodeOrbitCount σ 1).choose 2) ≠ 0 := by positivity
  exact (mul_left_cancel₀ hne (by linarith)).symm

private lemma prod_fixedPointEdgeOrbits_eq (ρ : ℝ) (σ : Equiv.Perm V)
    (q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) :
    (∏ O ∈ fixedPointEdgeOrbits σ, orbitFactor (gaussianEdgeLR ρ) σ O q) =
      ∏ e ∈ subEdges (fixedPointFinset σ), gaussianEdgeLR ρ (q.1 e) (q.2 e) ^ 2 := by
  rw [fixedPointEdgeOrbits_def,
    Finset.prod_image (f := fun O ↦ orbitFactor (gaussianEdgeLR ρ) σ O q)
      (g := edgeOrbit σ) fun e₁ he₁ e₂ he₂ h ↦ by
    simpa [edgeOrbit_eq_singleton_of_mem_subEdges he₁,
      edgeOrbit_eq_singleton_of_mem_subEdges he₂] using h]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  rw [edgeOrbit_eq_singleton_of_mem_subEdges he, orbitFactor_def, Finset.prod_singleton,
    edgePairFactor_def, graphEdgePerm_eq_self_of_mem_subEdges he, sq]

private lemma integrable_gaussian_prod_edgePairFactor {ρ : ℝ} (hρ : |ρ| < 1) (σ : Equiv.Perm V) :
    Integrable (fun q ↦ ∏ e : OffDiagSym2 V, edgePairFactor (gaussianEdgeLR ρ) σ q e)
      (gaussianNullMeasure V) := by
  by_contra hnot
  have h0 := integral_undef hnot
  rw [gaussianNullMeasure_def, integral_prod_orbitFactor_eq (gaussianReal 0 1)
    (measurable_gaussianEdgeLR ρ) σ, ← gaussianNullMeasure_def] at h0
  refine (Finset.prod_pos fun O hO ↦ ?_).ne' h0
  obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp (allEdgeOrbits_def σ ▸ hO)
  rw [gaussian_integral_orbitFactor hρ σ e₀]
  have h1 : |ρ ^ (2 * #(edgeOrbit σ e₀))| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg ρ) hρ (Nat.mul_pos (by decide)
      ((card_edgeOrbit σ e₀).symm ▸ (graphEdgePerm σ).cycleLength_pos e₀)).ne'
  exact inv_pos.mpr (by linarith [(abs_lt.mp h1).2])

private lemma measurable_finset_prod_real {X α : Type*} [MeasurableSpace X]
    (s : Finset α) {f : α → X → ℝ} (hf : ∀ a ∈ s, Measurable (f a)) :
    Measurable (fun x ↦ ∏ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using measurable_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma measurable_gaussianProdReal_cond (ρ : ℝ) (π : Equiv.Perm V) :
    Measurable (fun q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦
      ∏ e : OffDiagSym2 V, gaussianEdgeLR ρ (q.1 e) (q.2 (graphEdgePerm π e))) := by
  have hcont : Continuous (fun q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦
      ∏ e : OffDiagSym2 V, gaussianEdgeLR ρ (q.1 e) (q.2 (graphEdgePerm π e))) := by
    simp_rw [gaussianEdgeLR_def]; fun_prop
  exact hcont.measurable

omit [Fintype V] [DecidableEq V] in
private lemma measurable_orbitFactor_gaussian (ρ : ℝ) (σ : Equiv.Perm V)
    (O : Finset (OffDiagSym2 V)) :
    Measurable (orbitFactor (gaussianEdgeLR ρ) σ O) := by
  suffices h : ∀ L : ℝ → ℝ → ℝ, Measurable (fun p : ℝ × ℝ ↦ L p.1 p.2) →
      Measurable (orbitFactor L σ O) from h _ (measurable_gaussianEdgeLR ρ)
  intro L hL
  change Measurable (fun q ↦ ∏ e ∈ O, edgePairFactor L σ q e)
  refine measurable_finset_prod_real O fun e _ ↦ ?_
  have hp1 : Measurable (fun q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦
      (q.1 e, q.2 (graphEdgePerm σ e))) :=
    ((measurable_pi_apply e).comp measurable_fst).prodMk
      ((measurable_pi_apply (graphEdgePerm σ e)).comp measurable_snd)
  have hp2 : Measurable (fun q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦ (q.1 e, q.2 e)) :=
    ((measurable_pi_apply e).comp measurable_fst).prodMk
      ((measurable_pi_apply e).comp measurable_snd)
  simp_rw [edgePairFactor_def]; exact (hL.comp hp1).mul (hL.comp hp2)

private def gaussianProdRelabelEquiv (π : Equiv.Perm V) :
    ((OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) ≃ᵐ
      ((OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) :=
  (MeasurableEquiv.refl _).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ : OffDiagSym2 V ↦ ℝ) (graphEdgePerm π)⁻¹)

omit [Fintype V] [DecidableEq V] in
private lemma gaussianProdRelabelEquiv_apply (π : Equiv.Perm V)
    (q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) :
    gaussianProdRelabelEquiv π q = (q.1, relabelGraph π q.2) := by
  ext e <;> [rfl; (change (MeasurableEquiv.piCongrLeft (fun _ : OffDiagSym2 V ↦ ℝ)
    (graphEdgePerm π)⁻¹) q.2 e = _; rw [MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast]; rfl)]

private lemma measurePreserving_gaussianProdRelabelEquiv (π : Equiv.Perm V) :
    MeasurePreserving (gaussianProdRelabelEquiv π)
      (gaussianNullMeasure V) (gaussianNullMeasure V) := by
  rw [gaussianNullMeasure_def]
  exact (MeasurePreserving.id _).prod
    (measurePreserving_piCongrLeft (fun _ : OffDiagSym2 V ↦ gaussianReal 0 1)
      (graphEdgePerm π)⁻¹)

private lemma gaussianCondMeasure_cond_eq_withDensity
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {ρ : ℝ} (hρ : |ρ| < 1) (C : ℝ)
    (hE0 : gaussianPlantedJointMeasure V ρ (gaussianGoodEvent V ρ C) ≠ 0) :
    let P_joint := gaussianPlantedJointMeasure V ρ
    let E := gaussianGoodEvent V ρ C
    let P' := (P_joint[|E]).map Prod.fst
    let L : ((OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) → Equiv.Perm V → ℝ :=
      fun q π ↦ ∏ e : OffDiagSym2 V, gaussianEdgeLR ρ (q.1 e) (q.2 (graphEdgePerm π e))
    let dens : ((OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) → ℝ := fun q ↦
      (P_joint.real E)⁻¹ *
        ∫ π : Equiv.Perm V, E.indicator (fun x ↦ L x.1 x.2) (q, π) ∂Equiv.Perm.uniformMeasure V
    P' = (gaussianNullMeasure V).withDensity (fun q ↦ ENNReal.ofReal (dens q)) := by
  intro P_joint E P' L dens
  have hmE : MeasurableSet E := measurableSet_gaussianGoodEvent V ρ C
  have hPpos : 0 < P_joint.real E := ENNReal.toReal_pos hE0 (measure_ne_top P_joint _)
  have hpre_meas (π : Equiv.Perm V) : MeasurableSet {q | (q, π) ∈ E} :=
    hmE.preimage (measurable_id.prodMk measurable_const)
  have hQ_sfin (π : Equiv.Perm V) : Measurable (fun q ↦
      ENNReal.ofReal (E.indicator (fun x ↦ L x.1 x.2) (q, π))) := by
    change Measurable (fun q ↦ ENNReal.ofReal ({q | (q, π) ∈ E}.indicator (fun q ↦ L q π) q))
    exact ((measurable_gaussianProdReal_cond ρ π).indicator (hpre_meas π)).ennreal_ofReal
  have hL_nn : ∀ q π, 0 ≤ L q π := fun _ _ ↦
    Finset.prod_nonneg fun _ _ ↦ (gaussianEdgeLR_pos hρ _ _).le
  refine Measure.ext fun T hT ↦ ?_
  have hpreT : MeasurableSet (Prod.fst ⁻¹' T) :=
    measurable_fst (α := (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) (β := Equiv.Perm V) hT
  rw [Measure.map_apply measurable_fst hT, cond_apply hmE, withDensity_apply _ hT]
  have h_inter : P_joint (E ∩ Prod.fst ⁻¹' T) =
      ∫⁻ π : Equiv.Perm V,
        ∫⁻ q in T, ENNReal.ofReal (E.indicator (fun x ↦ L x.1 x.2) (q, π))
          ∂gaussianNullMeasure V ∂Equiv.Perm.uniformMeasure V := by
    dsimp only [P_joint]
    rw [gaussianPlantedJointMeasure_def,
      Measure.bind_apply (hmE.inter hpreT) (measurable_of_finite _).aemeasurable]
    refine lintegral_congr fun π ↦ ?_
    have hpre_q : (fun q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦ (q, π)) ⁻¹'
        (E ∩ Prod.fst ⁻¹' T) = T ∩ {q | (q, π) ∈ E} := by ext q; simp [and_comm]
    rw [Measure.map_apply (by fun_prop) (hmE.inter hpreT),
      gaussianPlantedCondMeasure_eq_withDensity V hρ π, hpre_q,
      withDensity_apply _ (hT.inter (hpre_meas π)),
      ← lintegral_indicator (hT.inter (hpre_meas π)), ← lintegral_indicator hT]
    refine lintegral_congr fun q ↦ ?_
    by_cases hqT : q ∈ T <;> by_cases hqE : (q, π) ∈ E <;>
      simp [Set.indicator, hqT, hqE, L]
  rw [h_inter]
  let c : ℝ≥0∞ := (P_joint E)⁻¹
  have hc_eq : c = ENNReal.ofReal ((P_joint.real E)⁻¹) := by
    dsimp [c]
    rw [ENNReal.ofReal_inv_of_pos hPpos, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top P_joint _)]
  rw [← lintegral_const_mul _ (measurable_of_finite _), lintegral_fintype]
  simp_rw [Equiv.Perm.uniformMeasure_singleton]
  have hsum_comm :
      (∑ π : Equiv.Perm V, (c * ∫⁻ q in T,
        ENNReal.ofReal (E.indicator (fun x ↦ L x.1 x.2) (q, π))
          ∂gaussianNullMeasure V) * (((Fintype.card V).factorial : ℝ≥0∞)⁻¹)) =
      ∫⁻ q in T, ∑ π : Equiv.Perm V,
        (((Fintype.card V).factorial : ℝ≥0∞)⁻¹ * c) *
          ENNReal.ofReal (E.indicator (fun x ↦ L x.1 x.2) (q, π))
        ∂gaussianNullMeasure V := by
    have hm_term : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm V)),
        Measurable (fun q ↦ (((Fintype.card V).factorial : ℝ≥0∞)⁻¹ * c) *
          ENNReal.ofReal (E.indicator (fun x ↦ L x.1 x.2) (q, π))) :=
      fun π _ ↦ (hQ_sfin π).const_mul _
    rw [lintegral_finsetSum Finset.univ hm_term]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [lintegral_const_mul _ (hQ_sfin π)]; ac_rfl
  rw [hsum_comm]
  refine setLIntegral_congr_fun hT fun q _ ↦ ?_
  dsimp only [dens]
  rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr hPpos.le),
    ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
    ENNReal.ofReal_natCast, ← hc_eq,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Set.indicator_nonneg (fun x _ ↦ hL_nn x.1 x.2) _),
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integral_case2_split {ρ : ℝ} (hρ : |ρ| < 1) (C : ℝ) (σ : Equiv.Perm V) :
    let Q := gaussianNullMeasure V
    let F := fixedPointFinset σ
    ∫ q, (∏ O ∈ allEdgeOrbits σ, orbitFactor (gaussianEdgeLR ρ) σ O q) *
        (gaussianGoodSubsetEventId V ρ C F).indicator (fun _ ↦ (1 : ℝ)) q ∂Q =
      (∏ O ∈ allEdgeOrbits σ \ fixedPointEdgeOrbits σ, (1 - ρ ^ (2 * #O))⁻¹) *
        ∫ q, (∏ e ∈ subEdges F, gaussianEdgeLR ρ (q.1 e) (q.2 e) ^ 2) *
          (gaussianGoodSubsetEventId V ρ C F).indicator (fun _ ↦ (1 : ℝ)) q ∂Q := by
  intro Q F
  let N := gaussianReal 0 1
  let N₂ := N.prod N
  let P_e := Measure.pi fun _ : OffDiagSym2 V ↦ N₂
  let p : OffDiagSym2 V → Prop := fun e ↦ e ∈ subEdges F
  let φ := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (OffDiagSym2 V)
  let e_sub := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : OffDiagSym2 V ↦ ℝ × ℝ) p
  let ψ : ((OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) ≃ᵐ
      ((Subtype p → ℝ × ℝ) × ({e : OffDiagSym2 V // ¬ p e} → ℝ × ℝ)) :=
    φ.symm.trans e_sub
  let P_in : Measure (Subtype p → ℝ × ℝ) := Measure.pi fun _ ↦ N₂
  let P_out : Measure ({e : OffDiagSym2 V // ¬ p e} → ℝ × ℝ) := Measure.pi fun _ ↦ N₂
  have hmp_φ : MeasurePreserving φ P_e Q := by
    rw [show Q = (Measure.pi fun _ : OffDiagSym2 V ↦ N).prod
      (Measure.pi fun _ : OffDiagSym2 V ↦ N) from gaussianNullMeasure_def V]
    exact measurePreserving_arrowProdEquivProdArrow ℝ ℝ (OffDiagSym2 V) (fun _ ↦ N) (fun _ ↦ N)
  have hmp_ψ : MeasurePreserving ψ Q (P_in.prod P_out) := by
    have hcomp := (measurePreserving_piEquivPiSubtypeProd (fun _ ↦ N₂) p).comp hmp_φ.symm
    refine ⟨ψ.measurable, ?_⟩
    convert hcomp.map_eq; dsimp only [ψ]; rfl
  let S_in : Set (Subtype p → ℝ × ℝ) := {z |
    ((#F).choose 2 : ℝ) - C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) ≤ ∑ e, (z e).1 ^ 2 ∧
    ((#F).choose 2 : ℝ) - C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) ≤ ∑ e, (z e).2 ^ 2 ∧
    ∑ e, (z e).1 * (z e).2 ≤ ρ * ((#F).choose 2 : ℝ) + C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ)}
  let g_in : (Subtype p → ℝ × ℝ) → ℝ := fun z ↦
    (∏ e : Subtype p, gaussianEdgeLR ρ (z e).1 (z e).2 ^ 2) * S_in.indicator (fun _ ↦ (1 : ℝ)) z
  let g_out : ({e : OffDiagSym2 V // ¬ p e} → ℝ × ℝ) → ℝ := fun z ↦
    ∏ O ∈ (allEdgeOrbits σ \ fixedPointEdgeOrbits σ).attach,
      ∏ e ∈ O.1.attach,
        let he : ¬ p e.1 := notMem_subEdges_fixedPointFinset_of_mem_sdiff O.2 e.2
        let hge : ¬ p (graphEdgePerm σ e.1) := notMem_subEdges_fixedPointFinset_of_mem_sdiff
          O.2 (graphEdgePerm_mem_of_mem_edgeOrbit (Finset.mem_sdiff.mp O.2).1 e.2)
        gaussianEdgeLR ρ (z ⟨e.1, he⟩).1 (z ⟨graphEdgePerm σ e.1, hge⟩).2 *
          gaussianEdgeLR ρ (z ⟨e.1, he⟩).1 (z ⟨e.1, he⟩).2
  have hg_in (q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) :
      g_in (ψ q).1 = (∏ e ∈ subEdges F, gaussianEdgeLR ρ (q.1 e) (q.2 e) ^ 2) *
        (gaussianGoodSubsetEventId V ρ C F).indicator (fun _ ↦ (1 : ℝ)) q := by
    have hψ1_fst : ∀ e : Subtype p, ((ψ q).1 e).1 = q.1 e.1 := fun _ ↦ rfl
    have hψ1_snd : ∀ e : Subtype p, ((ψ q).1 e).2 = q.2 e.1 := fun _ ↦ rfl
    have hp1 : (∏ e : Subtype p, gaussianEdgeLR ρ ((ψ q).1 e).1 ((ψ q).1 e).2 ^ 2) =
        ∏ e ∈ subEdges F, gaussianEdgeLR ρ (q.1 e) (q.2 e) ^ 2 := by
      simp_rw [hψ1_fst, hψ1_snd]
      exact (Fintype.prod_equiv (Equiv.refl _) _ _ fun _ ↦ rfl).trans
        (Finset.prod_coe_sort (subEdges F) (fun e ↦ gaussianEdgeLR ρ (q.1 e) (q.2 e) ^ 2))
    have hsq1 : ∑ e : Subtype p, ((ψ q).1 e).1 ^ 2 = gaussianSqSum F q.1 := by
      simp_rw [hψ1_fst]; rw [gaussianSqSum_def]
      exact (Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl).trans
        (Finset.sum_coe_sort (subEdges F) (fun e ↦ q.1 e ^ 2))
    have hsq2 : ∑ e : Subtype p, ((ψ q).1 e).2 ^ 2 = gaussianSqSum F q.2 := by
      simp_rw [hψ1_snd]; rw [gaussianSqSum_def]
      exact (Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl).trans
        (Finset.sum_coe_sort (subEdges F) (fun e ↦ q.2 e ^ 2))
    have hcr : ∑ e : Subtype p, ((ψ q).1 e).1 * ((ψ q).1 e).2 = gaussianCrossSum F 1 q.1 q.2 := by
      simp_rw [hψ1_fst, hψ1_snd]; rw [gaussianCrossSum_def]
      simp_rw [graphEdgePerm_one, Equiv.Perm.one_apply]
      exact (Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl).trans
        (Finset.sum_coe_sort (subEdges F) (fun e ↦ q.1 e * q.2 e))
    have hmem_iff : (ψ q).1 ∈ S_in ↔ q ∈ gaussianGoodSubsetEventId V ρ C F := by
      simp only [S_in, Set.mem_ofPred_eq, mem_gaussianGoodSubsetEventId_iff, hsq1, hsq2, hcr]
    dsimp only [g_in]; rw [hp1]
    by_cases hmem : q ∈ gaussianGoodSubsetEventId V ρ C F
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hmem_iff.mpr hmem)]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (hmem_iff.not.mpr hmem)]
  have hg_out (q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) :
      g_out (ψ q).2 =
        ∏ O ∈ allEdgeOrbits σ \ fixedPointEdgeOrbits σ,
          orbitFactor (gaussianEdgeLR ρ) σ O q := by
    dsimp only [g_out]
    rw [← Finset.prod_attach (allEdgeOrbits σ \ fixedPointEdgeOrbits σ)]
    exact Finset.prod_congr rfl fun O _ ↦ by rw [orbitFactor_def, ← Finset.prod_attach O.1]; rfl
  have hprod_split : ∀ q,
      (∏ O ∈ allEdgeOrbits σ, orbitFactor (gaussianEdgeLR ρ) σ O q) *
        (gaussianGoodSubsetEventId V ρ C F).indicator (fun _ ↦ (1 : ℝ)) q =
      g_in (ψ q).1 * g_out (ψ q).2 := fun q ↦ by
    rw [← Finset.prod_sdiff (fixedPointEdgeOrbits_subset_allEdgeOrbits σ),
      prod_fixedPointEdgeOrbits_eq ρ σ q, hg_in q, hg_out q]; ring
  simp_rw [hprod_split]
  have hfact : ∫ q, g_in (ψ q).1 * g_out (ψ q).2 ∂Q =
      (∫ z_in, g_in z_in ∂P_in) * ∫ z_out, g_out z_out ∂P_out := by
    rw [hmp_ψ.integral_comp' (fun z ↦ g_in z.1 * g_out z.2)]; exact integral_prod_mul g_in g_out
  have hin_eq : ∫ z_in, g_in z_in ∂P_in =
      ∫ q, (∏ e ∈ subEdges F, gaussianEdgeLR ρ (q.1 e) (q.2 e) ^ 2) *
        (gaussianGoodSubsetEventId V ρ C F).indicator (fun _ ↦ (1 : ℝ)) q ∂Q := by
    have h1 : (∫ z_in, g_in z_in ∂P_in) = ∫ z, g_in z.1 * (1 : ℝ) ∂(P_in.prod P_out) := by
      rw [integral_prod_mul g_in (fun _ ↦ (1 : ℝ)), integral_const, probReal_univ, one_smul,
        mul_one]
    rw [h1, ← hmp_ψ.integral_comp' (fun z ↦ g_in z.1 * (1 : ℝ))]; simp_rw [mul_one, hg_in]
  have hout_eq : ∫ z_out, g_out z_out ∂P_out =
      ∏ O ∈ allEdgeOrbits σ \ fixedPointEdgeOrbits σ, (1 - ρ ^ (2 * #O))⁻¹ := by
    have h1 : (∫ z_out, g_out z_out ∂P_out) = ∫ z, (1 : ℝ) * g_out z.2 ∂(P_in.prod P_out) := by
      rw [integral_prod_mul (fun _ ↦ (1 : ℝ)) g_out, integral_const, probReal_univ, one_smul,
        one_mul]
    rw [h1, ← hmp_ψ.integral_comp' (fun z ↦ (1 : ℝ) * g_out z.2)]
    simp_rw [one_mul, hg_out, ← Finset.prod_coe_sort (allEdgeOrbits σ \ fixedPointEdgeOrbits σ)]
    let s := allEdgeOrbits σ \ fixedPointEdgeOrbits σ
    have hind_all :
        iIndepFun (fun O : allEdgeOrbits σ ↦ orbitFactor (gaussianEdgeLR ρ) σ O.1) Q := by
      rw [show Q = (Measure.pi fun _ : OffDiagSym2 V ↦ N).prod
        (Measure.pi fun _ : OffDiagSym2 V ↦ N) from gaussianNullMeasure_def V]
      exact iIndepFun_orbitFactor N (measurable_gaussianEdgeLR ρ) σ
    have hind_out : iIndepFun (fun O : s ↦ orbitFactor (gaussianEdgeLR ρ) σ O.1) Q :=
      hind_all.precomp (g := fun O : s ↦ (⟨O.1, (Finset.mem_sdiff.mp O.2).1⟩ : allEdgeOrbits σ))
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    rw [hind_out.integral_fun_prod_eq_prod_integral fun O ↦
      (measurable_orbitFactor_gaussian ρ σ O.1).aestronglyMeasurable]
    refine Finset.prod_congr rfl fun O _ ↦ ?_
    obtain ⟨e₀, -, he₀⟩ := Finset.mem_image.mp
      (allEdgeOrbits_def σ ▸ (Finset.mem_sdiff.mp O.2).1)
    change ∫ q, orbitFactor (gaussianEdgeLR ρ) σ O.1 q ∂gaussianNullMeasure V = _
    rw [← he₀]; exact gaussian_integral_orbitFactor hρ σ e₀
  rw [hfact, hin_eq, hout_eq, mul_comm]

end ConditionedSecondMoment

/-- **Conditioned second-moment reduction for Gaussian Wigner (,
`main.tex:4243-4336`)**:
for `|ρ| < 1` and `P_joint (ℰ) ≠ 0`, `P' = (P_joint[|ℰ]).map Prod.fst` satisfies `P' ≪ Q`,
`Integrable (fun q ↦ (P'.rnDeriv Q q).toReal ^ 2) Q`, and the Case 1 / Case 2 split bound. -/
theorem gaussianCondSecondMoment_le (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {ρ : ℝ} (hρ : |ρ| < 1) (C : ℝ)
    (hE0 : gaussianPlantedJointMeasure V ρ (gaussianGoodEvent V ρ C) ≠ 0) :
    let P_joint := gaussianPlantedJointMeasure V ρ
    let E := gaussianGoodEvent V ρ C
    let P' := (P_joint[|E]).map Prod.fst
    let Q := gaussianNullMeasure V
    P' ≪ Q ∧
    Integrable (fun q ↦ (P'.rnDeriv Q q).toReal ^ 2) Q ∧
    ∫ q, (P'.rnDeriv Q q).toReal ^ 2 ∂Q ≤
      ((P_joint.real E)⁻¹) ^ 2 *
        ∫ σ : Equiv.Perm V,
          (if nodeOrbitCount σ 1 ≤ Fintype.card V / 2 then
            ∏ O ∈ allEdgeOrbits σ, (1 - ρ ^ (2 * #O))⁻¹
           else
            (∏ O ∈ allEdgeOrbits σ \ fixedPointEdgeOrbits σ, (1 - ρ ^ (2 * #O))⁻¹) *
              ∫ q, (∏ e ∈ subEdges (fixedPointFinset σ),
                  gaussianEdgeLR ρ (q.1 e) (q.2 e) ^ 2) *
                (gaussianGoodSubsetEventId V ρ C (fixedPointFinset σ)).indicator
                  (fun _ ↦ (1 : ℝ)) q ∂Q)
          ∂(Equiv.Perm.uniformMeasure V) := by
  intro P_joint E P' Q
  have hmE : MeasurableSet E := measurableSet_gaussianGoodEvent V ρ C
  have hpre_meas (π : Equiv.Perm V) : MeasurableSet {q | (q, π) ∈ E} :=
    hmE.preimage (measurable_id.prodMk measurable_const)
  let L : ((OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) → Equiv.Perm V → ℝ :=
    fun q π ↦ ∏ e : OffDiagSym2 V, gaussianEdgeLR ρ (q.1 e) (q.2 (graphEdgePerm π e))
  let c : ℝ := (P_joint.real E)⁻¹
  let dens : ((OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) → ℝ := fun q ↦
    c * ∫ π : Equiv.Perm V, E.indicator (fun x ↦ L x.1 x.2) (q, π) ∂Equiv.Perm.uniformMeasure V
  have hP'eq : P' = Q.withDensity (fun q ↦ ENNReal.ofReal (dens q)) :=
    gaussianCondMeasure_cond_eq_withDensity hρ C hE0
  have hac : P' ≪ Q := by rw [hP'eq]; exact withDensity_absolutelyContinuous Q _
  have hL_nn : ∀ q π, 0 ≤ L q π := fun _ _ ↦
    Finset.prod_nonneg fun _ _ ↦ (gaussianEdgeLR_pos hρ _ _).le
  have hdens_nn : ∀ q, 0 ≤ dens q := fun q ↦
    mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (integral_nonneg fun π ↦ Set.indicator_nonneg (fun _ _ ↦ hL_nn q π) _)
  let g : Equiv.Perm V → ((OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) → ℝ := fun π q ↦
    E.indicator (fun x ↦ L x.1 x.2) (q, π)
  have hg_meas (π : Equiv.Perm V) : Measurable (g π) := by
    change Measurable ({q | (q, π) ∈ E}.indicator (fun q ↦ L q π))
    exact (measurable_gaussianProdReal_cond ρ π).indicator (hpre_meas π)
  have hg_nn : ∀ π q, 0 ≤ g π q := fun π q ↦ Set.indicator_nonneg (fun _ _ ↦ hL_nn q π) _
  have hdens_meas : Measurable dens := by
    rw [show dens = fun q ↦ c * (((Fintype.card V).factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm V, g π q)
      from funext fun q ↦ by dsimp [dens]; rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul]]
    exact (measurable_const.mul (Finset.measurable_sum Finset.univ fun π _ ↦ hg_meas π)).const_mul c
  have hrn_real : (fun q ↦ (P'.rnDeriv Q q).toReal ^ 2) =ᵐ[Q] fun q ↦ dens q ^ 2 := by
    have hrn : P'.rnDeriv Q =ᵐ[Q] fun q ↦ ENNReal.ofReal (dens q) := by
      rw [hP'eq]; exact Measure.rnDeriv_withDensity Q hdens_meas.ennreal_ofReal
    filter_upwards [hrn] with q hq; rw [hq, ENNReal.toReal_ofReal (hdens_nn q)]
  have hL_prod_eq (π₁ π₂ : Equiv.Perm V) (q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) :
      L q π₁ * L q π₂ = ∏ e : OffDiagSym2 V,
        edgePairFactor (gaussianEdgeLR ρ) (π₁⁻¹ * π₂) (gaussianProdRelabelEquiv π₁ q) e := by
    dsimp only [L]; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    have hcomp : graphEdgePerm π₁ (graphEdgePerm (π₁⁻¹ * π₂) e) = graphEdgePerm π₂ e := by
      change (graphEdgePerm π₁ * graphEdgePerm (π₁⁻¹ * π₂)) e = _
      rw [← graphEdgePerm_mul, mul_inv_cancel_left]
    simp only [edgePairFactor_def, gaussianProdRelabelEquiv_apply, relabelGraph_apply, hcomp,
      mul_comm]
  have hint_L_pair (π₁ π₂ : Equiv.Perm V) : Integrable (fun q ↦ L q π₁ * L q π₂) Q := by
    have hmp := measurePreserving_gaussianProdRelabelEquiv (V := V) π₁
    rw [show (fun q ↦ L q π₁ * L q π₂) = (fun r ↦ ∏ e : OffDiagSym2 V,
        edgePairFactor (gaussianEdgeLR ρ) (π₁⁻¹ * π₂) r e) ∘ gaussianProdRelabelEquiv π₁ from
      funext (hL_prod_eq π₁ π₂)]
    exact (hmp.integrable_comp_emb (gaussianProdRelabelEquiv π₁).measurableEmbedding).mpr
      (integrable_gaussian_prod_edgePairFactor hρ (π₁⁻¹ * π₂))
  have hint_g_pair (π₁ π₂ : Equiv.Perm V) : Integrable (fun q ↦ g π₁ q * g π₂ q) Q := by
    refine (hint_L_pair π₁ π₂).mono' ((hg_meas π₁).mul (hg_meas π₂)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_nn π₁ q) (hg_nn π₂ q))]
    have hg_le (π : Equiv.Perm V) : g π q ≤ L q π := by
      dsimp only [g]; by_cases h : (q, π) ∈ E <;> simp [h, hL_nn q π]
    exact mul_le_mul (hg_le π₁) (hg_le π₂) (hg_nn π₂ q) (hL_nn q π₁)
  have hsq_eq : ∀ q, dens q ^ 2 =
      c ^ 2 * ∫ π : Equiv.Perm V, ∫ π' : Equiv.Perm V, g π q * g π' q
        ∂Equiv.Perm.uniformMeasure V ∂Equiv.Perm.uniformMeasure V := fun q ↦ by
    dsimp only [dens]; rw [mul_pow]; congr 1
    rw [Equiv.Perm.integral_uniformMeasure, sq, Equiv.Perm.integral_uniformMeasure,
      smul_eq_mul, smul_eq_mul]
    simp_rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun π' _ ↦ by dsimp only [g]; ring
  have hint_dens_sq : Integrable (fun q ↦ dens q ^ 2) Q := by
    have hsum_int : Integrable (fun q ↦ c ^ 2 * ((((Fintype.card V).factorial : ℝ)⁻¹) ^ 2 *
        ∑ π : Equiv.Perm V, ∑ π' : Equiv.Perm V, g π q * g π' q)) Q :=
      ((integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
        hint_g_pair _ _).const_mul _).const_mul _
    refine hsum_int.congr (ae_of_all _ fun q ↦ ?_)
    dsimp only; rw [hsq_eq q]
    simp_rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, ← Finset.mul_sum]; ring
  refine ⟨hac, hint_dens_sq.congr hrn_real.symm, ?_⟩
  rw [integral_congr_ae hrn_real]
  simp_rw [hsq_eq]; rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
  have hQ_fubini :
      (∫ q, ∫ π : Equiv.Perm V, ∫ π' : Equiv.Perm V, g π q * g π' q
          ∂Equiv.Perm.uniformMeasure V ∂Equiv.Perm.uniformMeasure V ∂Q) =
      ∫ π : Equiv.Perm V, ∫ π' : Equiv.Perm V, ∫ q, g π q * g π' q ∂Q
        ∂Equiv.Perm.uniformMeasure V ∂Equiv.Perm.uniformMeasure V := by
    simp_rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun π _ ↦
      (integrable_finsetSum Finset.univ fun π' _ ↦ hint_g_pair π π').const_mul _]
    exact congrArg _ (Finset.sum_congr rfl fun π _ ↦ by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun π' _ ↦ hint_g_pair π π'])
  have hshift_π : ∀ π : Equiv.Perm V,
      (∫ π' : Equiv.Perm V, ∫ q, g π q * g π' q ∂Q ∂Equiv.Perm.uniformMeasure V) =
      ∫ σ : Equiv.Perm V, ∫ q, g π q * g (π * σ) q ∂Q ∂Equiv.Perm.uniformMeasure V := fun π ↦ by
    have hmp : MeasurePreserving (fun σ : Equiv.Perm V ↦ π * σ)
        (Equiv.Perm.uniformMeasure V) (Equiv.Perm.uniformMeasure V) :=
      ⟨measurable_of_finite _, Equiv.Perm.map_mulLeft_uniformMeasure π⟩
    conv_lhs => rw [← hmp.map_eq, integral_map (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
  have hswap :
      (∫ π : Equiv.Perm V, ∫ σ : Equiv.Perm V, ∫ q, g π q * g (π * σ) q ∂Q
          ∂Equiv.Perm.uniformMeasure V ∂Equiv.Perm.uniformMeasure V) =
      ∫ σ : Equiv.Perm V, ∫ π : Equiv.Perm V, ∫ q, g π q * g (π * σ) q ∂Q
        ∂Equiv.Perm.uniformMeasure V ∂Equiv.Perm.uniformMeasure V := by
    simp_rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hQ_fubini]; simp_rw [hshift_π]; rw [hswap]
  refine integral_mono (Equiv.Perm.integrable_uniformMeasure _)
    (Equiv.Perm.integrable_uniformMeasure _) fun σ ↦ ?_
  have hinner_le : ∀ π : Equiv.Perm V, (∫ q, g π q * g (π * σ) q ∂Q) ≤
      if nodeOrbitCount σ 1 ≤ Fintype.card V / 2 then
        ∏ O ∈ allEdgeOrbits σ, (1 - ρ ^ (2 * #O))⁻¹
      else
        (∏ O ∈ allEdgeOrbits σ \ fixedPointEdgeOrbits σ, (1 - ρ ^ (2 * #O))⁻¹) *
          ∫ q, (∏ e ∈ subEdges (fixedPointFinset σ), gaussianEdgeLR ρ (q.1 e) (q.2 e) ^ 2) *
            (gaussianGoodSubsetEventId V ρ C (fixedPointFinset σ)).indicator
              (fun _ ↦ (1 : ℝ)) q ∂Q := fun π ↦ by
    have hmp_B := measurePreserving_gaussianProdRelabelEquiv (V := V) π
    let T := gaussianProdRelabelEquiv π
    have hprod_eq : ∀ q, L q π * L q (π * σ) =
        ∏ O ∈ allEdgeOrbits σ, orbitFactor (gaussianEdgeLR ρ) σ O (T q) := fun q ↦ by
      rw [← prod_orbitFactor_eq (gaussianEdgeLR ρ) σ (T q), hL_prod_eq π (π * σ) q,
        inv_mul_cancel_left]
    have hint_orb : Integrable (fun q ↦ ∏ O ∈ allEdgeOrbits σ,
        orbitFactor (gaussianEdgeLR ρ) σ O q) Q := by
      simp_rw [← prod_orbitFactor_eq (gaussianEdgeLR ρ) σ]
      exact integrable_gaussian_prod_edgePairFactor hρ σ
    have hint_orb_T : Integrable (fun q ↦ ∏ O ∈ allEdgeOrbits σ,
        orbitFactor (gaussianEdgeLR ρ) σ O (T q)) Q :=
      (hmp_B.integrable_comp_emb T.measurableEmbedding).mpr hint_orb
    split_ifs with hcase
    · have hpt : ∀ q, g π q * g (π * σ) q ≤
          ∏ O ∈ allEdgeOrbits σ, orbitFactor (gaussianEdgeLR ρ) σ O (T q) := fun q ↦ by
        rw [← hprod_eq q]
        have hg_le (π' : Equiv.Perm V) : g π' q ≤ L q π' := by
          dsimp only [g]; by_cases h : (q, π') ∈ E <;> simp [h, hL_nn q π']
        exact mul_le_mul (hg_le π) (hg_le (π * σ)) (hg_nn (π * σ) q) (hL_nn q π)
      calc ∫ q, g π q * g (π * σ) q ∂Q
          ≤ ∫ q, ∏ O ∈ allEdgeOrbits σ, orbitFactor (gaussianEdgeLR ρ) σ O (T q) ∂Q :=
            integral_mono (hint_g_pair π (π * σ)) hint_orb_T hpt
        _ = ∫ q, ∏ O ∈ allEdgeOrbits σ, orbitFactor (gaussianEdgeLR ρ) σ O q ∂Q :=
            hmp_B.integral_comp'
              (fun r ↦ ∏ O ∈ allEdgeOrbits σ, orbitFactor (gaussianEdgeLR ρ) σ O r)
        _ = ∏ O ∈ allEdgeOrbits σ, (1 - ρ ^ (2 * #O))⁻¹ := by
            simp_rw [← prod_orbitFactor_eq (gaussianEdgeLR ρ) σ]
            rw [show Q = (Measure.pi fun _ : OffDiagSym2 V ↦ gaussianReal 0 1).prod
              (Measure.pi fun _ : OffDiagSym2 V ↦ gaussianReal 0 1) from gaussianNullMeasure_def V,
              integral_prod_orbitFactor_eq (gaussianReal 0 1) (measurable_gaussianEdgeLR ρ) σ]
            refine Finset.prod_congr rfl fun O hO ↦ ?_
            obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp (allEdgeOrbits_def σ ▸ hO)
            simpa [gaussianNullMeasure_def V] using gaussian_integral_orbitFactor hρ σ e₀
    · let F := fixedPointFinset σ
      have hF_card : (Fintype.card V : ℝ) / 2 ≤ (#F : ℝ) := by
        have hlt : Fintype.card V / 2 < #F := by
          rw [card_fixedPointFinset]; exact Nat.lt_of_not_le hcase
        have h2r : (Fintype.card V : ℝ) < 2 * (#F : ℝ) := by
          exact_mod_cast (by omega : Fintype.card V < 2 * #F)
        linarith
      have hpt : ∀ q, g π q * g (π * σ) q ≤
          (∏ O ∈ allEdgeOrbits σ, orbitFactor (gaussianEdgeLR ρ) σ O (T q)) *
            (gaussianGoodSubsetEventId V ρ C F).indicator (fun _ ↦ (1 : ℝ)) (T q) := fun q ↦ by
        have hT_eq : T q = (q.1, relabelGraph π q.2) := gaussianProdRelabelEquiv_apply π q
        dsimp only [g]
        by_cases hE1 : (q, π) ∈ E
        · rw [Set.indicator_of_mem hE1]
          have hmem_id : T q ∈ gaussianGoodSubsetEventId V ρ C F := by
            rw [hT_eq]
            exact (relabelGraph_mem_gaussianGoodSubsetEventId_iff ρ C F π q).mpr (hE1 F hF_card)
          rw [Set.indicator_of_mem hmem_id, mul_one, ← hprod_eq q]
          by_cases hE2 : (q, π * σ) ∈ E
          · rw [Set.indicator_of_mem hE2]
          · rw [Set.indicator_of_notMem hE2, mul_zero]
            exact mul_nonneg (hL_nn q π) (hL_nn q (π * σ))
        · rw [Set.indicator_of_notMem hE1, zero_mul]
          refine mul_nonneg ?_ (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          rw [← hprod_eq q]; exact mul_nonneg (hL_nn q π) (hL_nn q (π * σ))
      have hint_rhs : Integrable (fun r ↦
          (∏ O ∈ allEdgeOrbits σ, orbitFactor (gaussianEdgeLR ρ) σ O r) *
            (gaussianGoodSubsetEventId V ρ C F).indicator (fun _ ↦ (1 : ℝ)) r) Q := by
        refine hint_orb.mono' ((measurable_finset_prod_real _ fun O _ ↦
          measurable_orbitFactor_gaussian ρ σ O).mul (measurable_const.indicator
            (measurableSet_gaussianGoodSubsetEventId ρ C F))).aestronglyMeasurable
          (ae_of_all _ fun r ↦ ?_)
        have horb_nn : 0 ≤ ∏ O ∈ allEdgeOrbits σ, orbitFactor (gaussianEdgeLR ρ) σ O r :=
          Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
            mul_nonneg (gaussianEdgeLR_pos hρ _ _).le (gaussianEdgeLR_pos hρ _ _).le
        have hind_nn : 0 ≤ (gaussianGoodSubsetEventId V ρ C F).indicator (fun _ ↦ (1 : ℝ)) r :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have hind_le : (gaussianGoodSubsetEventId V ρ C F).indicator (fun _ ↦ (1 : ℝ)) r ≤ 1 := by
          by_cases hr : r ∈ gaussianGoodSubsetEventId V ρ C F <;> simp [hr]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg horb_nn hind_nn)]
        exact mul_le_of_le_one_right horb_nn hind_le
      calc ∫ q, g π q * g (π * σ) q ∂Q
          ≤ ∫ q, (∏ O ∈ allEdgeOrbits σ, orbitFactor (gaussianEdgeLR ρ) σ O (T q)) *
              (gaussianGoodSubsetEventId V ρ C F).indicator (fun _ ↦ (1 : ℝ)) (T q) ∂Q :=
            integral_mono (hint_g_pair π (π * σ))
              ((hmp_B.integrable_comp_emb T.measurableEmbedding).mpr hint_rhs) hpt
        _ = ∫ r, (∏ O ∈ allEdgeOrbits σ, orbitFactor (gaussianEdgeLR ρ) σ O r) *
              (gaussianGoodSubsetEventId V ρ C F).indicator (fun _ ↦ (1 : ℝ)) r ∂Q :=
            hmp_B.integral_comp' (fun r ↦
              (∏ O ∈ allEdgeOrbits σ, orbitFactor (gaussianEdgeLR ρ) σ O r) *
                (gaussianGoodSubsetEventId V ρ C F).indicator (fun _ ↦ (1 : ℝ)) r)
        _ = (∏ O ∈ allEdgeOrbits σ \ fixedPointEdgeOrbits σ, (1 - ρ ^ (2 * #O))⁻¹) *
              ∫ q, (∏ e ∈ subEdges F, gaussianEdgeLR ρ (q.1 e) (q.2 e) ^ 2) *
                (gaussianGoodSubsetEventId V ρ C F).indicator (fun _ ↦ (1 : ℝ)) q ∂Q :=
            integral_case2_split hρ C σ
  calc ∫ π : Equiv.Perm V, ∫ q, g π q * g (π * σ) q ∂Q ∂Equiv.Perm.uniformMeasure V
      ≤ ∫ _π : Equiv.Perm V,
          (if nodeOrbitCount σ 1 ≤ Fintype.card V / 2 then
            ∏ O ∈ allEdgeOrbits σ, (1 - ρ ^ (2 * #O))⁻¹
           else
            (∏ O ∈ allEdgeOrbits σ \ fixedPointEdgeOrbits σ, (1 - ρ ^ (2 * #O))⁻¹) *
              ∫ q, (∏ e ∈ subEdges (fixedPointFinset σ),
                  gaussianEdgeLR ρ (q.1 e) (q.2 e) ^ 2) *
                (gaussianGoodSubsetEventId V ρ C (fixedPointFinset σ)).indicator
                  (fun _ ↦ (1 : ℝ)) q ∂Q)
          ∂Equiv.Perm.uniformMeasure V :=
        integral_mono (Equiv.Perm.integrable_uniformMeasure _)
          (Equiv.Perm.integrable_uniformMeasure _) hinner_le
    _ = _ := by simp [integral_const]

/-! ### 4. Truncated Gaussian Bilinear MGF (`eq:truncated-MGF`, `main.tex:4349-4397`) -/

section TruncatedMGF

private lemma integrable_exp_mul_sq_gaussianReal_cond {a : ℝ} (ha : a < 1 / 2) :
    Integrable (fun y : ℝ ↦ Real.exp (a * y ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ by simp [gaussianPDF])]
  have hfn : (fun y : ℝ ↦ Real.exp (a * y ^ 2) * (gaussianPDF 0 1 y).toReal) =
      fun y ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - a) * y ^ 2) := funext fun y ↦ by
    rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hfn]; exact (integrable_exp_neg_mul_sq (sub_pos.mpr ha)).const_mul _

private lemma integral_exp_mul_sq_gaussianReal_cond {a : ℝ} (ha : a < 1 / 2) :
    ∫ y : ℝ, Real.exp (a * y ^ 2) ∂gaussianReal 0 1 = (√(1 - 2 * a))⁻¹ := by
  have hb : 0 < 1 / 2 - a := sub_pos.mpr ha
  have h12a : 0 < 1 - 2 * a := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [show (fun y : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * Real.exp (a * y ^ 2)) =
      fun y ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - a) * y ^ 2) from funext fun y ↦ by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring,
    integral_const_mul, integral_gaussian (1 / 2 - a),
    show Real.pi / (1 / 2 - a) = (2 * Real.pi) / (1 - 2 * a) by field_simp [hb.ne', h12a.ne'],
    Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hs0 : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs1 : √(1 - 2 * a) ≠ 0 := (Real.sqrt_pos.mpr h12a).ne'
  field_simp [hs0, hs1]

private lemma integrable_exp_mul_prod_gaussianReal_cond {t : ℝ} (ht : |t| < 1) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (t * (p.1 * p.2)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hint_half := integrable_exp_mul_sq_gaussianReal_cond (by linarith : |t| / 2 < 1 / 2)
  refine (hint_half.mul_prod hint_half).mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hle : t * (p.1 * p.2) ≤ |t| * (|p.1| * |p.2|) := by
    simpa only [abs_mul] using le_abs_self (t * (p.1 * p.2))
  nlinarith [abs_nonneg t, sq_nonneg (|p.1| - |p.2|), sq_abs p.1, sq_abs p.2]

private lemma mgf_mul_gaussianReal_cond {t : ℝ} (ht : |t| < 1) :
    ∫ p : ℝ × ℝ, Real.exp (t * (p.1 * p.2))
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = (√(1 - t ^ 2))⁻¹ := by
  rw [integral_prod _ (integrable_exp_mul_prod_gaussianReal_cond ht)]
  have hinner (x : ℝ) : ∫ y : ℝ, Real.exp (t * (x * y)) ∂gaussianReal 0 1 =
      Real.exp ((t ^ 2 / 2) * x ^ 2) := by
    have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (t * x)
    simp only [mgf, id_eq, NNReal.coe_one, zero_mul, zero_add, one_mul, mul_assoc] at hmgf
    rw [hmgf]; congr 1; ring
  simp_rw [hinner]
  rw [integral_exp_mul_sq_gaussianReal_cond (by nlinarith [sq_abs t, abs_nonneg t])]
  congr 2; ring

/-- Integrability of `exp (t * ∑ e ∈ E, q.1 e * q.2 e)` under `gaussianNullMeasure V`
when `|t| < 1`. -/
theorem integrable_exp_mul_sum_gaussianNull {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (OffDiagSym2 V)) {t : ℝ} (ht : |t| < 1) :
    Integrable (fun q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦
      Real.exp (t * ∑ e ∈ E, q.1 e * q.2 e)) (gaussianNullMeasure V) := by
  let N := gaussianReal 0 1
  let φ := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (OffDiagSym2 V)
  have hmp_φ : MeasurePreserving φ (Measure.pi fun _ : OffDiagSym2 V ↦ N.prod N)
      (gaussianNullMeasure V) := by
    rw [gaussianNullMeasure_def]
    exact measurePreserving_arrowProdEquivProdArrow ℝ ℝ (OffDiagSym2 V) (fun _ ↦ N) (fun _ ↦ N)
  let g_e : OffDiagSym2 V → (ℝ × ℝ) → ℝ := fun e p ↦
    if e ∈ E then Real.exp (t * (p.1 * p.2)) else 1
  have hcomp : (fun q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦
        Real.exp (t * ∑ e ∈ E, q.1 e * q.2 e)) ∘ φ =
      fun f : OffDiagSym2 V → ℝ × ℝ ↦ ∏ e : OffDiagSym2 V, g_e e (f e) := by
    ext f; simp only [Function.comp_apply, g_e, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.mul_sum, Real.exp_sum]; rfl
  have hpi : Integrable ((fun q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦
        Real.exp (t * ∑ e ∈ E, q.1 e * q.2 e)) ∘ φ)
      (Measure.pi fun _ : OffDiagSym2 V ↦ N.prod N) := by
    rw [hcomp]
    exact Integrable.fintype_prod (μ := fun _ : OffDiagSym2 V ↦ N.prod N) fun e ↦ by
      dsimp only [g_e]; split_ifs
      · exact integrable_exp_mul_prod_gaussianReal_cond ht
      · exact integrable_const (1 : ℝ)
  exact (hmp_φ.integrable_comp_emb φ.measurableEmbedding).mp hpi

/-- **Null bilinear Gaussian MGF**:
for any `E : Finset (OffDiagSym2 V)` and `|t| < 1`,
`∫ q, exp (t * ∑ e ∈ E, q.1 e * q.2 e) ∂(gaussianNullMeasure V) = (1 - t ^ 2) ^ (-(#E : ℝ) / 2)`.
-/
theorem gaussianNull_integral_exp_mul_sum {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (OffDiagSym2 V)) {t : ℝ} (ht : |t| < 1) :
    ∫ q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ),
        Real.exp (t * ∑ e ∈ E, q.1 e * q.2 e) ∂(gaussianNullMeasure V) =
      (1 - t ^ 2) ^ (-(#E : ℝ) / 2) := by
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  let N := gaussianReal 0 1
  let φ := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (OffDiagSym2 V)
  have hmp_φ := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (OffDiagSym2 V)
    (fun _ ↦ N) (fun _ ↦ N)
  rw [gaussianNullMeasure_def, ← hmp_φ.map_eq,
    integral_map φ.measurable.aemeasurable (by fun_prop)]
  let g_e : OffDiagSym2 V → (ℝ × ℝ) → ℝ := fun e p ↦
    if e ∈ E then Real.exp (t * (p.1 * p.2)) else 1
  have hcomp : (fun f : OffDiagSym2 V → ℝ × ℝ ↦ Real.exp (t * ∑ e ∈ E, (φ f).1 e * (φ f).2 e)) =
      fun f : OffDiagSym2 V → ℝ × ℝ ↦ ∏ e : OffDiagSym2 V, g_e e (f e) := by
    ext f; simp only [g_e, Finset.prod_ite_mem, Finset.univ_inter, Finset.mul_sum,
      Real.exp_sum]; rfl
  rw [hcomp, MeasureTheory.integral_fintype_prod_eq_prod g_e]
  have hfactor : ∀ e : OffDiagSym2 V,
      (∫ p : ℝ × ℝ, g_e e p ∂(N.prod N)) = if e ∈ E then (√(1 - t ^ 2))⁻¹ else 1 := fun e ↦ by
    dsimp only [g_e]; split_ifs
    · exact mgf_mul_gaussianReal_cond ht
    · simp
  simp_rw [hfactor, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1t2.le, ← Real.rpow_natCast, ← Real.rpow_mul h1t2.le]
  congr 1; ring

/-- **Truncated Gaussian fixed-point integral bound** (,
`main.tex:4350-4394`): for `0 ≤ ρ` and `|ρ| < 1`,
`∫ q, (∏ e ∈ subEdges F, gaussianEdgeLR ρ (q.1 e) (q.2 e) ^ 2) * 1_{ℰ_F}(q) ∂Q`
is bounded by the explicit truncated-MGF exponential. -/
theorem gaussian_truncated_fixedPoint_integral_le {V : Type*} [Fintype V] [DecidableEq V]
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : |ρ| < 1) (C : ℝ) (F : Finset V) :
    let m : ℝ := ((#F).choose 2 : ℝ)
    let n : ℝ := (Fintype.card V : ℝ)
    ∫ q, (∏ e ∈ subEdges F, gaussianEdgeLR ρ (q.1 e) (q.2 e) ^ 2) *
        (gaussianGoodSubsetEventId V ρ C F).indicator (fun _ ↦ (1 : ℝ)) q
        ∂(gaussianNullMeasure V) ≤
      Real.exp (-(2 * ρ ^ 2 / (1 - ρ ^ 2)) * (m - C * n ^ (3 / 2 : ℝ)) +
        (ρ * (1 + ρ ^ 2) / (1 - ρ ^ 2)) * (ρ * m + C * n ^ (3 / 2 : ℝ)) -
        (3 / 2 : ℝ) * m * Real.log (1 - ρ ^ 2)) := by
  intro m n
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  let A_const : ℝ := -(2 * ρ ^ 2 / (1 - ρ ^ 2)) * (m - C * n ^ (3 / 2 : ℝ)) +
    (ρ * (1 + ρ ^ 2) / (1 - ρ ^ 2)) * (ρ * m + C * n ^ (3 / 2 : ℝ)) - m * Real.log (1 - ρ ^ 2)
  have hpt : ∀ q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ),
      (∏ e ∈ subEdges F, gaussianEdgeLR ρ (q.1 e) (q.2 e) ^ 2) *
          (gaussianGoodSubsetEventId V ρ C F).indicator (fun _ ↦ (1 : ℝ)) q ≤
        Real.exp A_const * Real.exp (ρ * ∑ e ∈ subEdges F, q.1 e * q.2 e) := fun q ↦ by
    by_cases hmem : q ∈ gaussianGoodSubsetEventId V ρ C F
    · rw [Set.indicator_of_mem hmem, mul_one]
      have hcr_eq : ∑ e ∈ subEdges F, q.1 e * q.2 e = gaussianCrossSum F 1 q.1 q.2 := by
        simp [gaussianCrossSum_def]
      have hprod : (∏ e ∈ subEdges F, gaussianEdgeLR ρ (q.1 e) (q.2 e) ^ 2) =
          Real.exp (-m * Real.log (1 - ρ ^ 2)) *
            Real.exp ((-ρ ^ 2 * (gaussianSqSum F q.1 + gaussianSqSum F q.2) +
              2 * ρ * gaussianCrossSum F 1 q.1 q.2) / (1 - ρ ^ 2)) := by
        have hsq : ∀ e ∈ subEdges F, gaussianEdgeLR ρ (q.1 e) (q.2 e) ^ 2 =
            (1 - ρ ^ 2)⁻¹ * Real.exp ((-ρ ^ 2 * (q.1 e ^ 2 + q.2 e ^ 2) +
              2 * ρ * (q.1 e * q.2 e)) / (1 - ρ ^ 2)) := fun e _ ↦ by
          rw [gaussianEdgeLR_def, mul_pow, inv_pow, Real.sq_sqrt h1ρ2.le, ← Real.exp_nat_mul]
          congr 2; field_simp [h1ρ2.ne']; ring
        rw [Finset.prod_congr rfl hsq, Finset.prod_mul_distrib, Finset.prod_const, card_subEdges,
          ← Real.exp_sum]
        congr 1
        · rw [← Real.exp_log h1ρ2, ← Real.exp_neg, ← Real.exp_nat_mul]
          congr 1; simp [m, neg_mul]
        · rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
            ← gaussianSqSum_def, ← gaussianSqSum_def, ← Finset.mul_sum, hcr_eq]
      rw [hprod, ← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      obtain ⟨hsq1, hsq2, hcr⟩ := (mem_gaussianGoodSubsetEventId_iff ρ C F q).mp hmem
      have hsq_bound : -ρ ^ 2 * (gaussianSqSum F q.1 + gaussianSqSum F q.2) ≤
          -2 * ρ ^ 2 * (m - C * n ^ (3 / 2 : ℝ)) := by nlinarith [sq_nonneg ρ]
      have hdiv_sq : (-ρ ^ 2 * (gaussianSqSum F q.1 + gaussianSqSum F q.2)) / (1 - ρ ^ 2) ≤
          -(2 * ρ ^ 2 / (1 - ρ ^ 2)) * (m - C * n ^ (3 / 2 : ℝ)) := by
        rw [div_le_iff₀ h1ρ2]
        exact hsq_bound.trans_eq (by field_simp [h1ρ2.ne'])
      have hcr_le : 2 * ρ / (1 - ρ ^ 2) * gaussianCrossSum F 1 q.1 q.2 ≤
          ρ * (1 + ρ ^ 2) / (1 - ρ ^ 2) * (ρ * m + C * n ^ (3 / 2 : ℝ)) +
            ρ * ∑ e ∈ subEdges F, q.1 e * q.2 e := by
        rw [hcr_eq]
        have hdiff : 2 * ρ / (1 - ρ ^ 2) * gaussianCrossSum F 1 q.1 q.2 -
            ρ * gaussianCrossSum F 1 q.1 q.2 =
            ρ * (1 + ρ ^ 2) / (1 - ρ ^ 2) * gaussianCrossSum F 1 q.1 q.2 := by
          field_simp [h1ρ2.ne']; ring
        have hmul := mul_le_mul_of_nonneg_left hcr
          (by positivity : 0 ≤ ρ * (1 + ρ ^ 2) / (1 - ρ ^ 2))
        linarith
      have hsplit : (-ρ ^ 2 * (gaussianSqSum F q.1 + gaussianSqSum F q.2) +
            2 * ρ * gaussianCrossSum F 1 q.1 q.2) / (1 - ρ ^ 2) =
          (-ρ ^ 2 * (gaussianSqSum F q.1 + gaussianSqSum F q.2)) / (1 - ρ ^ 2) +
            2 * ρ / (1 - ρ ^ 2) * gaussianCrossSum F 1 q.1 q.2 := by field_simp [h1ρ2.ne']
      dsimp only [A_const]; linarith
    · rw [Set.indicator_of_notMem hmem, mul_zero]; positivity
  have hint_rhs : Integrable (fun q : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦
      Real.exp A_const * Real.exp (ρ * ∑ e ∈ subEdges F, q.1 e * q.2 e))
      (gaussianNullMeasure V) := (integrable_exp_mul_sum_gaussianNull (subEdges F) hρ1).const_mul _
  have hnonneg : ∀ᵐ q ∂gaussianNullMeasure V, 0 ≤
      (∏ e ∈ subEdges F, gaussianEdgeLR ρ (q.1 e) (q.2 e) ^ 2) *
        (gaussianGoodSubsetEventId V ρ C F).indicator (fun _ ↦ (1 : ℝ)) q :=
    ae_of_all _ fun q ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  refine (integral_mono_of_nonneg hnonneg hint_rhs (ae_of_all _ hpt)).trans_eq ?_
  rw [integral_const_mul, gaussianNull_integral_exp_mul_sum (subEdges F) hρ1, card_subEdges]
  have hrpow_eq : (1 - ρ ^ 2) ^ (-(m : ℝ) / 2) =
      Real.exp (-(1 / 2 : ℝ) * m * Real.log (1 - ρ ^ 2)) := by
    rw [Real.rpow_def_of_pos h1ρ2]; congr 1; ring
  change Real.exp A_const * (1 - ρ ^ 2) ^ (-(m : ℝ) / 2) = _
  rw [hrpow_eq, ← Real.exp_add]; congr 1; dsimp only [A_const]; ring

/-- Simplified quadratic-in-`#F` upper bound on the truncated fixed-point integral when `ρ^2 ≤ 1/2`,
`1 ≤ card V`, and `card V / 2 < #F` (`main.tex:4393`). -/
theorem gaussian_truncated_fixedPoint_integral_le_exp_sq {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 1 ≤ Fintype.card V) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ^ 2 ≤ 1 / 2)
    {C : ℝ} (hC : 0 ≤ C) {F : Finset V} (hF : Fintype.card V / 2 < #F) :
    ∫ q, (∏ e ∈ subEdges F, gaussianEdgeLR ρ (q.1 e) (q.2 e) ^ 2) *
        (gaussianGoodSubsetEventId V ρ C F).indicator (fun _ ↦ (1 : ℝ)) q
        ∂(gaussianNullMeasure V) ≤
      Real.exp ((ρ ^ 2 / 4 + (3 / 2 : ℝ) * ρ ^ 4 + 28 * C * ρ / √(Fintype.card V : ℝ)) *
        (#F : ℝ) ^ 2) := by
  have hρ1 : |ρ| < 1 := by rw [abs_of_nonneg hρ0]; nlinarith
  refine (gaussian_truncated_fixedPoint_integral_le hρ0 hρ1 C F).trans (Real.exp_le_exp.mpr ?_)
  set m : ℝ := ((#F).choose 2 : ℝ)
  set n : ℝ := (Fintype.card V : ℝ)
  set k : ℝ := (#F : ℝ)
  have h1ρ2_pos : 0 < 1 - ρ ^ 2 := by linarith
  have h1ρ2 : 1 / 2 ≤ 1 - ρ ^ 2 := by linarith
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast (by omega : 0 < Fintype.card V)
  have hm_nonneg : 0 ≤ m := Nat.cast_nonneg _
  have hm_le : m ≤ k ^ 2 / 2 := by
    have h2m : 2 * (#F).choose 2 ≤ (#F) * (#F) :=
      two_mul_choose_two (#F) ▸ Nat.mul_le_mul_left (#F) (Nat.sub_le (#F) 1)
    have h2mr : (2 : ℝ) * m ≤ k ^ 2 := by dsimp [m, k]; rw [sq]; exact_mod_cast h2m
    linarith
  have hn_le_2k : n ≤ 2 * k := by dsimp [n, k]; exact_mod_cast (by omega : Fintype.card V ≤ 2 * #F)
  have hlog_bd : -Real.log (1 - ρ ^ 2) ≤ ρ ^ 2 + 2 * ρ ^ 4 := by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1ρ2_pos)
    rw [Real.log_inv] at hlog
    have h1 : (1 - ρ ^ 2)⁻¹ - 1 = ρ ^ 2 / (1 - ρ ^ 2) := by field_simp [h1ρ2_pos.ne']; ring
    have h2 : ρ ^ 2 / (1 - ρ ^ 2) ≤ ρ ^ 2 + 2 * ρ ^ 4 := by
      rw [div_le_iff₀ h1ρ2_pos]; nlinarith [sq_nonneg (ρ ^ 2)]
    exact hlog.trans (by linarith)
  have halg_m : -(2 * ρ ^ 2 / (1 - ρ ^ 2)) * m + (ρ * (1 + ρ ^ 2) / (1 - ρ ^ 2)) * (ρ * m) =
      -(ρ ^ 2) * m := by field_simp [h1ρ2_pos.ne']; ring
  have hm_term : -(ρ ^ 2) * m - (3 / 2 : ℝ) * m * Real.log (1 - ρ ^ 2) ≤
      (ρ ^ 2 / 4 + (3 / 2 : ℝ) * ρ ^ 4) * k ^ 2 := by
    have h1 : -(ρ ^ 2) * m - (3 / 2 : ℝ) * m * Real.log (1 - ρ ^ 2) ≤
        ((1 / 2 : ℝ) * ρ ^ 2 + 3 * ρ ^ 4) * m := by
      have := mul_le_mul_of_nonneg_left hlog_bd (by positivity : 0 ≤ (3 / 2 : ℝ) * m); linarith
    have h2 : ((1 / 2 : ℝ) * ρ ^ 2 + 3 * ρ ^ 4) * m ≤
        ((1 / 2 : ℝ) * ρ ^ 2 + 3 * ρ ^ 4) * (k ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hm_le (by positivity)
    linarith
  have hρ_le1 : ρ ≤ 1 := by nlinarith
  have hcoef_err : 2 * ρ ^ 2 / (1 - ρ ^ 2) + ρ * (1 + ρ ^ 2) / (1 - ρ ^ 2) ≤ 7 * ρ := by
    rw [← add_div, div_le_iff₀ h1ρ2_pos]; nlinarith [sq_nonneg ρ]
  have hnrpow : n ^ (3 / 2 : ℝ) ≤ 4 * k ^ 2 / √n := by
    have hnsq : n ^ (3 / 2 : ℝ) = n ^ 2 / √n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast n 2, ← Real.rpow_sub hn_pos]; norm_num
    rw [hnsq]; exact div_le_div_of_nonneg_right (by nlinarith [hn_pos]) (Real.sqrt_nonneg _)
  have herr_term : (2 * ρ ^ 2 / (1 - ρ ^ 2) + ρ * (1 + ρ ^ 2) / (1 - ρ ^ 2)) *
      (C * n ^ (3 / 2 : ℝ)) ≤ (28 * C * ρ / √n) * k ^ 2 :=
    (mul_le_mul hcoef_err (mul_le_mul_of_nonneg_left hnrpow hC) (by positivity)
      (by positivity)).trans_eq (by ring)
  have hrearr : -(2 * ρ ^ 2 / (1 - ρ ^ 2)) * (m - C * n ^ (3 / 2 : ℝ)) +
      (ρ * (1 + ρ ^ 2) / (1 - ρ ^ 2)) * (ρ * m + C * n ^ (3 / 2 : ℝ)) -
      (3 / 2 : ℝ) * m * Real.log (1 - ρ ^ 2) =
      (-(ρ ^ 2) * m - (3 / 2 : ℝ) * m * Real.log (1 - ρ ^ 2)) +
        (2 * ρ ^ 2 / (1 - ρ ^ 2) + ρ * (1 + ρ ^ 2) / (1 - ρ ^ 2)) * (C * n ^ (3 / 2 : ℝ)) := by
    linarith [halg_m]
  rw [hrearr]; linarith

end TruncatedMGF

end Papers.arxiv_2008_10097
