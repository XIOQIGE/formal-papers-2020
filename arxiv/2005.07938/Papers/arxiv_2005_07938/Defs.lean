module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky,
   "Efficient quantization and weak covering of high dimensional cubes", arXiv:2005.07938,
   https://arxiv.org/abs/2005.07938. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.CDF

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Cubes, Designs, Quantization Error, Weak Coverage, and CDF Moment Relations

Core definitions and foundational identities for quantization and weak covering of
$[-1, 1]^d \subseteq \mathbb{R}^d$ by finite $n$-point designs, formalizing Sections 1.1--1.3 and
continuity properties from Section 1.4 of Jack Noonan and Anatoly Zhigljavsky, *Efficient
quantization and weak covering of high dimensional cubes*, `arXiv:2005.07938`
(`Quant-and-weak-covering-Revision-3.tex`).

## Main declarations

- `Papers.arxiv_2005_07938.symmCube`, `Papers.arxiv_2005_07938.nonnegCube`,
  `Papers.arxiv_2005_07938.constVec`, `Papers.arxiv_2005_07938.uniformCubeMeasure`:
  $[-1, 1]^d$, $C_0 = [0, 1]^d$, $\boldsymbol{a}$, and normalized uniform measure on $[-1, 1]^d$.
- `Papers.arxiv_2005_07938.designBallUnion`, `Papers.arxiv_2005_07938.cubeCoverage`,
  `Papers.arxiv_2005_07938.ballCubeFraction`, `Papers.arxiv_2005_07938.designDist`,
  `Papers.arxiv_2005_07938.designSqDist`, `Papers.arxiv_2005_07938.quantError`:
  $\mathcal{B}_d(\mathbb{Z}_n, r)$, $C_d(\mathbb{Z}_n, r)$, $C_{d, Z, r}$,
  $\varrho(X, \mathbb{Z}_n)$, $\varrho^2(X, \mathbb{Z}_n)$, and $\theta(\mathbb{Z}_n)$.
- `Papers.arxiv_2005_07938.IsWeakCoverage`, `Papers.arxiv_2005_07938.DominatesQuantization`,
  `Papers.arxiv_2005_07938.PrefersWeakCoverage`, plus CDF and layer-cake moment relations
  (`Papers.arxiv_2005_07938.cdf_map_designDist_eq_cubeCoverage`,
  `Papers.arxiv_2005_07938.cdf_map_designSqDist_eq_cubeCoverage_sqrt`,
  `Papers.arxiv_2005_07938.quantError_eq_integral_sq_map_designDist`,
  `Papers.arxiv_2005_07938.quantError_eq_integral_id_map_designSqDist`,
  `Papers.arxiv_2005_07938.quantError_eq_integral_Ioi_two_mul_sub_cubeCoverage`,
  `Papers.arxiv_2005_07938.quantError_le_of_cubeCoverage_ge`,
  `Papers.arxiv_2005_07938.quantError_lt_of_stochastic_dominance`).
- `Papers.arxiv_2005_07938.continuous_cubeCoverage`,
  `Papers.arxiv_2005_07938.continuous_ballCubeFraction`.

## Source correspondence

- Section 1.1--1.3: `symmCube`, `constVec`, `uniformCubeMeasure`,
  `designBallUnion`, `cubeCoverage`, `designDist`, `designSqDist`, `quantError`, `IsWeakCoverage`,
  `DominatesQuantization`, `PrefersWeakCoverage`, `cdf_map_designDist_eq_cubeCoverage`,
  `cdf_map_designSqDist_eq_cubeCoverage_sqrt`, `quantError_eq_integral_sq_map_designDist`,
  `quantError_eq_integral_id_map_designSqDist`,
  `quantError_eq_integral_Ioi_two_mul_sub_cubeCoverage`, `quantError_le_of_cubeCoverage_ge`,
  `quantError_lt_of_stochastic_dominance`.
- Section 1.4 & Section 2.3: `nonnegCube`, `continuous_cubeCoverage`,
  `continuous_ballCubeFraction`.

## Formalization Notes

None.
-/

public section

open Function MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2005_07938

/-! ### 1. Ambient Cube, Positive Orthant Cube, Constant Vector, and Uniform Cube Law -/

/-- The symmetric $d$-dimensional cube $[-1, 1]^d \subseteq \mathbb{R}^d$. -/
def symmCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (-1 : ℝ) 1}
lemma symmCube_def (d : ℕ) : symmCube d = {x | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (-1 : ℝ) 1} := by
  rfl
@[simp, grind =] lemma mem_symmCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ symmCube d ↔ ∀ i : Fin d, x.ofLp i ∈ Set.Icc (-1 : ℝ) 1 := by rfl
private lemma symmCube_eq_preimage (d : ℕ) : symmCube d = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
    Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) := by
  ext x; simp only [mem_symmCube_iff, Set.mem_preimage, Set.mem_univ_pi]

/-- The symmetric cube $[-1, 1]^d$ is topologically closed. -/
theorem isClosed_symmCube (d : ℕ) : IsClosed (symmCube d) := by
  have heq : symmCube d =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
    ext x; simp
  exact heq ▸ isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- Every point of $[-1, 1]^d$ has Euclidean norm at most $\sqrt{d}$. -/
theorem norm_le_sqrt_of_mem_symmCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ symmCube d) : ‖x‖ ≤ √(d : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg x)]; refine Real.sqrt_le_sqrt ?_; rw [EuclideanSpace.norm_sq_eq]
  calc
    ∑ i : Fin d, ‖x.ofLp i‖ ^ 2 ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
      rw [Real.norm_eq_abs, sq_abs, sq_le_one_iff_abs_le_one]
      exact abs_le.mpr (Set.mem_Icc.mp (mem_symmCube_iff.mp hx i))
    _ = (d : ℝ) := by simp

/-- The symmetric cube $[-1, 1]^d$ is compact. -/
theorem isCompact_symmCube (d : ℕ) : IsCompact (symmCube d) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (√(d : ℝ))).of_isClosed_subset
    (isClosed_symmCube d) fun _ hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_le_sqrt_of_mem_symmCube hx
/-- The symmetric cube $[-1, 1]^d$ is convex. -/
theorem convex_symmCube (d : ℕ) : Convex ℝ (symmCube d) := fun _ hx _ hy _ _ ha hb hab i ↦
  convex_Icc (-1 : ℝ) 1 (mem_symmCube_iff.mp hx i) (mem_symmCube_iff.mp hy i) ha hb hab
/-- The symmetric cube $[-1, 1]^d$ is Borel measurable. -/
theorem measurableSet_symmCube (d : ℕ) : MeasurableSet (symmCube d) :=
  (isClosed_symmCube d).measurableSet
/-- The origin belongs to the symmetric cube $[-1, 1]^d$. -/
lemma zero_mem_symmCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ symmCube d := by
  rw [mem_symmCube_iff]; exact fun _ ↦ ⟨by norm_num, by norm_num⟩
/-- The symmetric cube $[-1, 1]^d$ is nonempty. -/
theorem nonempty_symmCube (d : ℕ) : (symmCube d).Nonempty := ⟨0, zero_mem_symmCube d⟩

/-- The Lebesgue volume of $[-1, 1]^d$ equals $2^d$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem volume_symmCube (d : ℕ) :
    MeasureTheory.volume (symmCube d) = ENNReal.ofReal ((2 : ℝ) ^ d) := by
  rw [symmCube_eq_preimage, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num [ENNReal.ofReal_pow]
@[simp, grind =] theorem volume_real_symmCube (d : ℕ) :
    MeasureTheory.volume.real (symmCube d) = (2 : ℝ) ^ d := by
  rw [Measure.real, volume_symmCube, ENNReal.toReal_ofReal (by positivity)]

/-- The non-negative unit cube $C_0 = [0, 1]^d \subseteq \mathbb{R}^d$. -/
def nonnegCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (0 : ℝ) 1}
lemma nonnegCube_def (d : ℕ) : nonnegCube d = {x | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (0 : ℝ) 1} := by
  rfl
@[simp, grind =] lemma mem_nonnegCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ nonnegCube d ↔ ∀ i : Fin d, x.ofLp i ∈ Set.Icc (0 : ℝ) 1 := by rfl
/-- The non-negative cube $[0, 1]^d$ is contained in $[-1, 1]^d$. -/
theorem nonnegCube_subset_symmCube (d : ℕ) : nonnegCube d ⊆ symmCube d := fun _ hx ↦ by
  rw [mem_symmCube_iff]; intro i
  have hi := Set.mem_Icc.mp (mem_nonnegCube_iff.mp hx i)
  exact Set.mem_Icc.mpr ⟨by linarith [hi.1], hi.2⟩
/-- The non-negative cube $[0, 1]^d$ is Borel measurable. -/
theorem measurableSet_nonnegCube (d : ℕ) : MeasurableSet (nonnegCube d) := by
  have heq : nonnegCube d =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x; simp
  exact heq ▸ (isClosed_iInter fun i ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)).measurableSet
/-- The Lebesgue volume of $[0, 1]^d$ equals $1$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem volume_nonnegCube (d : ℕ) : MeasureTheory.volume (nonnegCube d) = 1 := by
  have heq : nonnegCube d = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp only [mem_nonnegCube_iff, Set.mem_preimage, Set.mem_univ_pi]
  rw [heq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Icc]
@[simp, grind =] theorem volume_real_nonnegCube (d : ℕ) :
    MeasureTheory.volume.real (nonnegCube d) = 1 := by
  rw [Measure.real, volume_nonnegCube, ENNReal.toReal_one]

/-- The constant vector $\boldsymbol{a} = (a, \dots, a) \in \mathbb{R}^d$. -/
def constVec (d : ℕ) (a : ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ a)
lemma constVec_def (d : ℕ) (a : ℝ) : constVec d a = WithLp.toLp 2 (fun _ : Fin d ↦ a) := by rfl
@[simp, grind =] lemma constVec_ofLp (d : ℕ) (a : ℝ) (i : Fin d) : (constVec d a).ofLp i = a := by
  rfl
@[simp, grind =] lemma constVec_zero (d : ℕ) : constVec d 0 = 0 := by rfl
/-- Squared Euclidean norm of the constant vector: $\lVert \boldsymbol{a} \rVert^2 = d a^2$. -/
theorem norm_constVec_sq (d : ℕ) (a : ℝ) : ‖constVec d a‖ ^ 2 = (d : ℝ) * a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
/-- In positive dimension $d \ge 1$, $\boldsymbol{a} \in [-1, 1]^d \iff a \in [-1, 1]$. -/
theorem constVec_mem_symmCube_iff {d : ℕ} (hd : 1 ≤ d) {a : ℝ} :
    constVec d a ∈ symmCube d ↔ a ∈ Set.Icc (-1 : ℝ) 1 := by
  simp only [mem_symmCube_iff, constVec_ofLp]; exact ⟨fun h ↦ h ⟨0, hd⟩, fun ha _ ↦ ha⟩

/-- Normalized uniform probability measure $(2^d)^{-1} \, \mathrm{vol}|_{[-1, 1]^d}$. -/
noncomputable def uniformCubeMeasure (d : ℕ) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
  (ENNReal.ofReal ((2 : ℝ) ^ d))⁻¹ • MeasureTheory.volume.restrict (symmCube d)
lemma uniformCubeMeasure_def (d : ℕ) : uniformCubeMeasure d =
    (ENNReal.ofReal ((2 : ℝ) ^ d))⁻¹ • MeasureTheory.volume.restrict (symmCube d) := by rfl
/-- The normalized uniform measure on $[-1, 1]^d$ is a probability measure. -/
instance instIsProbabilityMeasureUniformCubeMeasure (d : ℕ) :
    MeasureTheory.IsProbabilityMeasure (uniformCubeMeasure d) where
  measure_univ := by
    rw [uniformCubeMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, volume_symmCube]
    exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top
@[simp, grind =] theorem uniformCubeMeasure_real_apply (d : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    (uniformCubeMeasure d).real S = MeasureTheory.volume.real (symmCube d ∩ S) / (2 : ℝ) ^ d := by
  rw [uniformCubeMeasure_def, Measure.real, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_symmCube d), Set.inter_comm, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), inv_mul_eq_div]; rfl
/-- Expectation under `uniformCubeMeasure d` equals $(2^d)^{-1}$ times the set integral over
$[-1, 1]^d$. -/
theorem integral_uniformCubeMeasure {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, f x ∂(uniformCubeMeasure d) = ((2 : ℝ) ^ d)⁻¹ * ∫ x in symmCube d, f x := by
  rw [uniformCubeMeasure_def, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity)]

/-! ### 2. Designs, Coverage, Minimum Distance, Quantization Error, and CDF Relations -/

section CoverageAndDist

variable {d n : ℕ}

/-- Closed ball union $\mathcal{B}_d(\mathbb{Z}_n, r) = \bigcup_{j=1}^n \overline{B}(Z_j, r)$. -/
noncomputable def designBallUnion (Z : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := ⋃ j : Fin n, Metric.closedBall (Z j) r
lemma designBallUnion_def (Z : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    designBallUnion Z r = ⋃ j : Fin n, Metric.closedBall (Z j) r := by rfl
@[simp, grind =] lemma mem_designBallUnion_iff {Z : Fin n → EuclideanSpace ℝ (Fin d)} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ designBallUnion Z r ↔ ∃ j : Fin n, ‖x - Z j‖ ≤ r := by
  simp [designBallUnion_def, Metric.mem_closedBall, dist_eq_norm]
/-- Every finite design ball union $\mathcal{B}_d(\mathbb{Z}_n, r)$ is closed. -/
theorem isClosed_designBallUnion (Z : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsClosed (designBallUnion Z r) := by
  rw [designBallUnion_def]; exact isClosed_iUnion_of_finite fun _ ↦ Metric.isClosed_closedBall
/-- Every finite design ball union $\mathcal{B}_d(\mathbb{Z}_n, r)$ is Borel measurable. -/
theorem measurableSet_designBallUnion (Z : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    MeasurableSet (designBallUnion Z r) := (isClosed_designBallUnion Z r).measurableSet
private lemma monotone_designBallUnion (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    Monotone (designBallUnion Z) := fun _ _ hr ↦ by
  simp only [designBallUnion_def]
  exact Set.iUnion_mono fun _ ↦ Metric.closedBall_subset_closedBall hr

/-- Covered cube proportion
$C_d(\mathbb{Z}_n, r) = \mathrm{vol}([-1, 1]^d \cap \mathcal{B}_d(\mathbb{Z}_n, r)) / 2^d$. -/
noncomputable def cubeCoverage (Z : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  MeasureTheory.volume.real (symmCube d ∩ designBallUnion Z r) / (2 : ℝ) ^ d
lemma cubeCoverage_def (Z : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) : cubeCoverage Z r =
    MeasureTheory.volume.real (symmCube d ∩ designBallUnion Z r) / (2 : ℝ) ^ d := by rfl
private lemma cubeCoverage_eq_uniformCubeMeasure_real
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    cubeCoverage Z r = (uniformCubeMeasure d).real (designBallUnion Z r) := by
  rw [cubeCoverage_def, uniformCubeMeasure_real_apply]
/-- Non-negativity $C_d(\mathbb{Z}_n, r) \ge 0$. -/
theorem cubeCoverage_nonneg (Z : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    0 ≤ cubeCoverage Z r := by
  rw [cubeCoverage_eq_uniformCubeMeasure_real]; exact measureReal_nonneg
/-- Upper bound $C_d(\mathbb{Z}_n, r) \le 1$. -/
theorem cubeCoverage_le_one (Z : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    cubeCoverage Z r ≤ 1 := by
  rw [cubeCoverage_eq_uniformCubeMeasure_real]
  exact (measureReal_mono (Set.subset_univ _) (measure_ne_top (uniformCubeMeasure d) _)).trans_eq
    probReal_univ
/-- Monotonicity of $r \mapsto C_d(\mathbb{Z}_n, r)$. -/
theorem monotone_cubeCoverage (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    Monotone (cubeCoverage Z) := fun _ _ hr ↦ by
  simp only [cubeCoverage_eq_uniformCubeMeasure_real]
  exact measureReal_mono (monotone_designBallUnion Z hr) (measure_ne_top (uniformCubeMeasure d) _)
/-- For $r < 0$, $C_d(\mathbb{Z}_n, r) = 0$. -/
theorem cubeCoverage_of_neg (Z : Fin n → EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : r < 0) :
    cubeCoverage Z r = 0 := by
  have hemp : designBallUnion Z r = ∅ := by
    ext x; simp only [designBallUnion_def, Set.mem_iUnion, Metric.closedBall_eq_empty.mpr hr,
      Set.mem_empty_iff_false, exists_false]
  simp [cubeCoverage_def, hemp]
/-- In positive dimension $d \ge 1$, $C_d(\mathbb{Z}_n, r) = 0$ for all $r \le 0$. -/
theorem cubeCoverage_nonpos_of_pos_dim (hd : 1 ≤ d) (Z : Fin n → EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : r ≤ 0) : cubeCoverage Z r = 0 := by
  rcases lt_or_eq_of_le hr with hlt | rfl
  · exact cubeCoverage_of_neg Z hlt
  · have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hzero : volume (designBallUnion Z 0) = 0 := by
      rw [designBallUnion_def]; refine measure_iUnion_null fun j ↦ ?_
      rw [EuclideanSpace.volume_closedBall]; simp [Nat.ne_of_gt hd]
    simp [cubeCoverage_def, Measure.real, measure_mono_null Set.inter_subset_right hzero]
/-- Any nonempty design achieves full coverage $C_d(\mathbb{Z}_n, r) = 1$ for large $r$. -/
theorem cubeCoverage_eq_one_of_large [NeZero n] (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ R ≥ 0, ∀ r ≥ R, cubeCoverage Z r = 1 := by
  let j₀ : Fin n := ⟨0, NeZero.pos n⟩
  refine ⟨√(d : ℝ) + ‖Z j₀‖, by positivity, fun r hr ↦ ?_⟩
  have hsub : symmCube d ⊆ designBallUnion Z r := fun x hx ↦ by
    have h1 := norm_sub_le x (Z j₀); have h2 := norm_le_sqrt_of_mem_symmCube hx
    exact mem_designBallUnion_iff.mpr ⟨j₀, by linarith⟩
  rw [cubeCoverage_def, Set.inter_eq_self_of_subset_left hsub, volume_real_symmCube,
    div_self (by positivity)]

/-- Fraction $C_{d, z, r} = \mathrm{vol}([-1, 1]^d \cap \overline{B}(z, r)) / 2^d$. -/
noncomputable def ballCubeFraction (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  MeasureTheory.volume.real (symmCube d ∩ Metric.closedBall z r) / (2 : ℝ) ^ d
lemma ballCubeFraction_def (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ballCubeFraction z r =
    MeasureTheory.volume.real (symmCube d ∩ Metric.closedBall z r) / (2 : ℝ) ^ d := by rfl
private lemma ballCubeFraction_eq_cubeCoverage (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ballCubeFraction z r = cubeCoverage (fun _ : Fin 1 ↦ z) r := by
  simp [ballCubeFraction_def, cubeCoverage_def, designBallUnion_def, Set.iUnion_const]
/-- Non-negativity $C_{d, z, r} \ge 0$. -/
theorem ballCubeFraction_nonneg (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    0 ≤ ballCubeFraction z r := ballCubeFraction_eq_cubeCoverage z r ▸ cubeCoverage_nonneg _ r
/-- Upper bound $C_{d, z, r} \le 1$. -/
theorem ballCubeFraction_le_one (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ballCubeFraction z r ≤ 1 := ballCubeFraction_eq_cubeCoverage z r ▸ cubeCoverage_le_one _ r
/-- Monotonicity of $r \mapsto C_{d, z, r}$. -/
theorem monotone_ballCubeFraction (z : EuclideanSpace ℝ (Fin d)) :
    Monotone (ballCubeFraction z) := fun _ _ hr ↦ by
  simpa only [ballCubeFraction_eq_cubeCoverage] using monotone_cubeCoverage (fun _ : Fin 1 ↦ z) hr
/-- For $r < 0$, $C_{d, z, r} = 0$. -/
theorem ballCubeFraction_of_neg (z : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : r < 0) :
    ballCubeFraction z r = 0 := ballCubeFraction_eq_cubeCoverage z r ▸ cubeCoverage_of_neg _ hr
/-- In positive dimension $d \ge 1$, $C_{d, z, r} = 0$ for all $r \le 0$. -/
theorem ballCubeFraction_nonpos_of_pos_dim (hd : 1 ≤ d) (z : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : r ≤ 0) : ballCubeFraction z r = 0 :=
  ballCubeFraction_eq_cubeCoverage z r ▸ cubeCoverage_nonpos_of_pos_dim hd _ hr

/-- Minimum distance $\varrho(x, \mathbb{Z}_n) = \min_{j} \lVert x - Z_j \rVert$. -/
noncomputable def designDist [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ‖x - Z j‖)
lemma designDist_def [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    designDist Z x = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ‖x - Z j‖) := by rfl
/-- Minimum squared distance $\varrho^2(x, \mathbb{Z}_n) = \min_{j} \lVert x - Z_j \rVert^2$. -/
noncomputable def designSqDist [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ‖x - Z j‖ ^ 2)
lemma designSqDist_def [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    designSqDist Z x = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ‖x - Z j‖ ^ 2) := by rfl
/-- Non-negativity $\varrho(x, \mathbb{Z}_n) \ge 0$. -/
theorem designDist_nonneg [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ designDist Z x := by
  rw [designDist_def]
  exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦ norm_nonneg (x - Z j)
/-- Non-negativity $\varrho^2(x, \mathbb{Z}_n) \ge 0$. -/
theorem designSqDist_nonneg [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ designSqDist Z x := by
  rw [designSqDist_def]
  exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦ sq_nonneg ‖x - Z j‖
@[simp, grind =] theorem designSqDist_eq_sq [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    designSqDist Z x = designDist Z x ^ 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ ‖x - Z j‖)
    rw [designSqDist_def, designDist_def, hj]
    exact Finset.inf'_le (fun k ↦ ‖x - Z k‖ ^ 2) (Finset.mem_univ j)
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ ‖x - Z j‖ ^ 2)
    rw [designSqDist_def, hj]; refine pow_le_pow_left₀ (designDist_nonneg Z x) ?_ 2
    rw [designDist_def]; exact Finset.inf'_le (fun k ↦ ‖x - Z k‖) (Finset.mem_univ j)
/-- Continuity of $x \mapsto \varrho(x, \mathbb{Z}_n)$. -/
theorem continuous_designDist [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) : Continuous (designDist Z) := by
  have heq : designDist Z = Finset.univ.inf' Finset.univ_nonempty (fun j x ↦ ‖x - Z j‖) := by
    ext x; simp [designDist_def, Finset.inf'_apply]
  exact heq ▸ Finset.inf'_induction Finset.univ_nonempty (fun j x ↦ ‖x - Z j‖)
    (fun _ h₁ _ h₂ ↦ h₁.min h₂) fun _ _ ↦ (continuous_id.sub continuous_const).norm
/-- Continuity of $x \mapsto \varrho^2(x, \mathbb{Z}_n)$. -/
theorem continuous_designSqDist [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) : Continuous (designSqDist Z) :=
  (funext (designSqDist_eq_sq Z)) ▸ (continuous_designDist Z).pow 2
@[simp, grind =] theorem designDist_le_iff [NeZero n] {Z : Fin n → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    designDist Z x ≤ r ↔ x ∈ designBallUnion Z r := by
  rw [designDist_def, Finset.inf'_le_iff, mem_designBallUnion_iff]; simp

/-- Mean squared quantization error $\theta(\mathbb{Z}_n) = \mathbb{E}_X \varrho^2(X, \mathbb{Z}_n)$
for $X$ uniform on $[-1, 1]^d$. -/
noncomputable def quantError [NeZero n] (Z : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, designSqDist Z x ∂(uniformCubeMeasure d)
lemma quantError_def [NeZero n] (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    quantError Z = ∫ x, designSqDist Z x ∂(uniformCubeMeasure d) := by rfl
/-- Set-integral formula $\theta(\mathbb{Z}_n) = 2^{-d} \int_{[-1, 1]^d} \varrho^2(x, \mathbb{Z}_n)
\, dx$. -/
theorem quantError_eq_setIntegral [NeZero n] (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    quantError Z = ((2 : ℝ) ^ d)⁻¹ * ∫ x in symmCube d, designSqDist Z x := by
  rw [quantError_def, integral_uniformCubeMeasure]
/-- Non-negativity $\theta(\mathbb{Z}_n) \ge 0$. -/
theorem quantError_nonneg [NeZero n] (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ quantError Z := by
  rw [quantError_def]; exact integral_nonneg fun x ↦ designSqDist_nonneg Z x
/-- Integrability of `designSqDist Z` on $[-1, 1]^d$ under Lebesgue measure. -/
theorem integrableOn_designSqDist [NeZero n] (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (designSqDist Z) (symmCube d) volume :=
  (continuous_designSqDist Z).continuousOn.integrableOn_compact (isCompact_symmCube d)
/-- Integrability of `designSqDist Z` under `uniformCubeMeasure d`. -/
theorem integrable_designSqDist [NeZero n] (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    Integrable (designSqDist Z) (uniformCubeMeasure d) := by
  rw [uniformCubeMeasure_def]
  exact (integrableOn_designSqDist Z).integrable.smul_measure
    (ENNReal.inv_ne_top.mpr (by positivity))

/-- Predicate asserting $(1 - \gamma)$-coverage $C_d(\mathbb{Z}_n, r) = 1 - \gamma$. -/
def IsWeakCoverage (Z : Fin n → EuclideanSpace ℝ (Fin d)) (r γ : ℝ) : Prop :=
  cubeCoverage Z r = 1 - γ
lemma isWeakCoverage_def (Z : Fin n → EuclideanSpace ℝ (Fin d)) (r γ : ℝ) :
    IsWeakCoverage Z r γ = (cubeCoverage Z r = 1 - γ) := by rfl
@[simp, grind =] lemma isWeakCoverage_iff {Z : Fin n → EuclideanSpace ℝ (Fin d)} {r γ : ℝ} :
    IsWeakCoverage Z r γ ↔ cubeCoverage Z r = 1 - γ := by rfl
/-- Quantization dominance $\theta(\mathbb{Z}_n) < \theta(\mathbb{Z}_n')$. -/
def DominatesQuantization [NeZero n] (Z Z' : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  quantError Z < quantError Z'
lemma dominatesQuantization_def [NeZero n] (Z Z' : Fin n → EuclideanSpace ℝ (Fin d)) :
    DominatesQuantization Z Z' = (quantError Z < quantError Z') := by rfl
@[simp, grind =] lemma dominatesQuantization_iff [NeZero n]
    {Z Z' : Fin n → EuclideanSpace ℝ (Fin d)} :
    DominatesQuantization Z Z' ↔ quantError Z < quantError Z' := by rfl
/-- Weak-coverage preference at level $1 - \gamma$: $C_d(\mathbb{Z}_n, r_1) = 1 - \gamma$,
$C_d(\mathbb{Z}_n', r_2) = 1 - \gamma$, and $r_1 < r_2$. -/
def PrefersWeakCoverage (Z Z' : Fin n → EuclideanSpace ℝ (Fin d)) (γ r₁ r₂ : ℝ) : Prop :=
  IsWeakCoverage Z r₁ γ ∧ IsWeakCoverage Z' r₂ γ ∧ r₁ < r₂
lemma prefersWeakCoverage_def (Z Z' : Fin n → EuclideanSpace ℝ (Fin d)) (γ r₁ r₂ : ℝ) :
    PrefersWeakCoverage Z Z' γ r₁ r₂ =
      (IsWeakCoverage Z r₁ γ ∧ IsWeakCoverage Z' r₂ γ ∧ r₁ < r₂) := by rfl
@[simp, grind =] lemma prefersWeakCoverage_iff {Z Z' : Fin n → EuclideanSpace ℝ (Fin d)}
    {γ r₁ r₂ : ℝ} : PrefersWeakCoverage Z Z' γ r₁ r₂ ↔
      IsWeakCoverage Z r₁ γ ∧ IsWeakCoverage Z' r₂ γ ∧ r₁ < r₂ := by rfl

@[simp, grind =]
theorem cdf_map_designDist_apply [NeZero n] (Z : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ProbabilityTheory.cdf ((uniformCubeMeasure d).map (designDist Z)) r = cubeCoverage Z r := by
  rw [ProbabilityTheory.cdf_eq_real,
    map_measureReal_apply (continuous_designDist Z).measurable measurableSet_Iic]
  have hpre : designDist Z ⁻¹' Set.Iic r = designBallUnion Z r := by ext x; simp
  rw [hpre, cubeCoverage_eq_uniformCubeMeasure_real]

/-- The CDF of $\varrho(X, \mathbb{Z}_n)$ under `uniformCubeMeasure d` equals `cubeCoverage Z`. -/
theorem cdf_map_designDist_eq_cubeCoverage [NeZero n] (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    ⇑(ProbabilityTheory.cdf ((uniformCubeMeasure d).map (designDist Z))) = cubeCoverage Z :=
  funext (cdf_map_designDist_apply Z)

/-- For $r \ge 0$, the CDF of $\varrho^2(X, \mathbb{Z}_n)$ at $r$ equals
$C_d(\mathbb{Z}_n, \sqrt{r})$. -/
theorem cdf_map_designSqDist_eq_cubeCoverage_sqrt [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    ProbabilityTheory.cdf ((uniformCubeMeasure d).map (designSqDist Z)) r =
      cubeCoverage Z (√r) := by
  rw [ProbabilityTheory.cdf_eq_real,
    map_measureReal_apply (continuous_designSqDist Z).measurable measurableSet_Iic]
  have hpre : designSqDist Z ⁻¹' Set.Iic r = designBallUnion Z (√r) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, designSqDist_eq_sq, ← designDist_le_iff]
    conv_lhs => rw [← Real.sq_sqrt hr]
    exact sq_le_sq₀ (designDist_nonneg Z x) (Real.sqrt_nonneg r)
  rw [hpre, cubeCoverage_eq_uniformCubeMeasure_real]

/-- Second-moment identity $\theta(\mathbb{Z}_n) = \int r^2 \, dC_d(\mathbb{Z}_n, r)$. -/
theorem quantError_eq_integral_sq_map_designDist [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    quantError Z = ∫ r : ℝ, r ^ 2 ∂((uniformCubeMeasure d).map (designDist Z)) := by
  rw [integral_map (continuous_designDist Z).aemeasurable (continuous_pow 2).aestronglyMeasurable,
    quantError_def]
  congr with x; exact designSqDist_eq_sq Z x

/-- First-moment identity $\theta(\mathbb{Z}_n) = \int r \, dC_d(\mathbb{Z}_n, \sqrt{r})$. -/
theorem quantError_eq_integral_id_map_designSqDist [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    quantError Z = ∫ r : ℝ, r ∂((uniformCubeMeasure d).map (designSqDist Z)) := by
  rw [integral_map (f := fun r : ℝ ↦ r) (continuous_designSqDist Z).aemeasurable
    continuous_id.aestronglyMeasurable, quantError_def]

private lemma integrableOn_Ioi_two_mul_sub_cubeCoverage [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - cubeCoverage Z r)) (Set.Ioi 0) volume := by
  obtain ⟨R, hR0, hR⟩ := cubeCoverage_eq_one_of_large Z
  have hsupp : IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - cubeCoverage Z r)) (Set.Ioc 0 R) volume := by
    have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ 2 * r * (1 - cubeCoverage Z r))
        (volume.restrict (Set.Ioc 0 R)) :=
      ((continuous_const.mul continuous_id).measurable.mul
        (measurable_const.sub (monotone_cubeCoverage Z).measurable)).aestronglyMeasurable
    refine Integrable.mono' (g := fun _ : ℝ ↦ 2 * R)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hri := Set.mem_Ioc.mp hr
    have h1 : 0 ≤ 1 - cubeCoverage Z r := sub_nonneg.mpr (cubeCoverage_le_one Z r)
    have h2 : 1 - cubeCoverage Z r ≤ 1 := sub_le_self 1 (cubeCoverage_nonneg Z r)
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hri.1]) h1)]
    nlinarith [hri.1, hri.2]
  have htail : IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - cubeCoverage Z r)) (Set.Ioi R) volume :=
    (integrableOn_zero (s := Set.Ioi R) (μ := volume)).congr_fun
      (fun r hr ↦ by simp [hR r (Set.mem_Ioi.mp hr).le]) measurableSet_Ioi
  exact (Set.Ioc_union_Ioi_eq_Ioi hR0) ▸ hsupp.union htail

/-- Layer-cake tail-integral formula
$\theta(\mathbb{Z}_n) = \int_0^\infty 2 r (1 - C_d(\mathbb{Z}_n, r)) \, dr$. -/
theorem quantError_eq_integral_Ioi_two_mul_sub_cubeCoverage [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    quantError Z = ∫ r in Set.Ioi (0 : ℝ), 2 * r * (1 - cubeCoverage Z r) := by
  let μ := uniformCubeMeasure d
  have hg_cont : Continuous (fun r : ℝ ↦ 2 * r) := continuous_const.mul continuous_id
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul (g := fun r : ℝ ↦ 2 * r) μ
    (Eventually.of_forall (designDist_nonneg Z)) (continuous_designDist Z).measurable.aemeasurable
    (fun t _ ↦ hg_cont.intervalIntegrable 0 t)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using
      by linarith [Set.mem_Ioi.mp hr])
  have hlhs_int : ∀ x, ∫ t in (0 : ℝ)..designDist Z x, 2 * t = designSqDist Z x := fun x ↦ by
    have hfn : (fun t : ℝ ↦ 2 * t) = fun t ↦ 2 * t ^ 1 := by ext t; ring
    rw [hfn, intervalIntegral.integral_const_mul, integral_pow, designSqDist_eq_sq]; ring
  simp_rw [hlhs_int] at hlayer
  have hrhs_eq : (∫⁻ t in Set.Ioi (0 : ℝ),
      μ {a | t < designDist Z a} * ENNReal.ofReal (2 * t)) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * t * (1 - cubeCoverage Z t)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hset : {a | t < designDist Z a} = (designBallUnion Z t)ᶜ := by
      ext a; simp only [Set.mem_compl_iff, ← designDist_le_iff, not_le]; rfl
    have hmeas : μ (designBallUnion Z t) = ENNReal.ofReal (cubeCoverage Z t) := by
      rw [cubeCoverage_eq_uniformCubeMeasure_real, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top μ _)]
    have hcompl : μ {a | t < designDist Z a} = ENNReal.ofReal (1 - cubeCoverage Z t) := by
      rw [hset, prob_compl_eq_one_sub (measurableSet_designBallUnion Z t), hmeas,
        ENNReal.ofReal_sub 1 (cubeCoverage_nonneg Z t), ENNReal.ofReal_one]
    rw [hcompl, ← ENNReal.ofReal_mul (sub_nonneg.mpr (cubeCoverage_le_one Z t)), mul_comm]
  rw [hrhs_eq] at hlayer
  have hlhs_ofReal : ENNReal.ofReal (quantError Z) =
      ∫⁻ x, ENNReal.ofReal (designSqDist Z x) ∂μ := by
    rw [quantError_def]
    exact ofReal_integral_eq_lintegral_ofReal (integrable_designSqDist Z)
      (Eventually.of_forall (designSqDist_nonneg Z))
  have hrhs_ofReal :
      ENNReal.ofReal (∫ r in Set.Ioi (0 : ℝ), 2 * r * (1 - cubeCoverage Z r)) =
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * r * (1 - cubeCoverage Z r)) := by
    refine ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_two_mul_sub_cubeCoverage Z) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (by linarith [Set.mem_Ioi.mp hr]) (sub_nonneg.mpr (cubeCoverage_le_one Z r))
  have hofReal_eq := hlhs_ofReal.trans (hlayer.trans hrhs_ofReal.symm)
  have hrhs_nn : 0 ≤ ∫ r in Set.Ioi (0 : ℝ), 2 * r * (1 - cubeCoverage Z r) :=
    setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (by linarith [Set.mem_Ioi.mp hr]) (sub_nonneg.mpr (cubeCoverage_le_one Z r))
  simpa only [ENNReal.toReal_ofReal (quantError_nonneg Z), ENNReal.toReal_ofReal hrhs_nn] using
    congrArg ENNReal.toReal hofReal_eq

/-- Pointwise dominance $C_d(\mathbb{Z}_n', r) \le C_d(\mathbb{Z}_n, r)$ for all $r > 0$ implies
$\theta(\mathbb{Z}_n) \le \theta(\mathbb{Z}_n')$. -/
theorem quantError_le_of_cubeCoverage_ge [NeZero n] {Z Z' : Fin n → EuclideanSpace ℝ (Fin d)}
    (h : ∀ r > 0, cubeCoverage Z' r ≤ cubeCoverage Z r) : quantError Z ≤ quantError Z' := by
  rw [quantError_eq_integral_Ioi_two_mul_sub_cubeCoverage Z,
    quantError_eq_integral_Ioi_two_mul_sub_cubeCoverage Z']
  refine setIntegral_mono_on (integrableOn_Ioi_two_mul_sub_cubeCoverage Z)
    (integrableOn_Ioi_two_mul_sub_cubeCoverage Z') measurableSet_Ioi fun r hr ↦ ?_
  have hr_pos := Set.mem_Ioi.mp hr; have hle := h r hr_pos; nlinarith

/-- Strict stochastic dominance ($C_d(\mathbb{Z}_n', r) \le C_d(\mathbb{Z}_n, r)$ for all $r \ge 0$,
strict at some $r \ge 0$) implies $\theta(\mathbb{Z}_n) < \theta(\mathbb{Z}_n')$. -/
theorem quantError_lt_of_stochastic_dominance [NeZero n] {Z Z' : Fin n → EuclideanSpace ℝ (Fin d)}
    (hle : ∀ r ≥ 0, cubeCoverage Z' r ≤ cubeCoverage Z r)
    (hlt : ∃ r ≥ 0, cubeCoverage Z' r < cubeCoverage Z r) : quantError Z < quantError Z' := by
  obtain ⟨r₀, hr₀, hstrict⟩ := hlt
  let ε : ℝ := (cubeCoverage Z r₀ - cubeCoverage Z' r₀) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hrc : ContinuousWithinAt (cubeCoverage Z') (Set.Ici r₀) r₀ := by
    rw [← cdf_map_designDist_eq_cubeCoverage Z']
    exact (ProbabilityTheory.cdf ((uniformCubeMeasure d).map (designDist Z'))).right_continuous r₀
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp hrc ε hε
  let a := r₀ + δ / 4
  let b := r₀ + δ / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hsub : Set.Ioc a b ⊆ Set.Ioi (0 : ℝ) := fun r hr ↦
    Set.mem_Ioi.mpr (ha_pos.trans (Set.mem_Ioc.mp hr).1)
  let g : ℝ → ℝ := fun r ↦ 2 * r * (1 - cubeCoverage Z' r) - 2 * r * (1 - cubeCoverage Z r)
  have hg_int : IntegrableOn g (Set.Ioi 0) volume :=
    (integrableOn_Ioi_two_mul_sub_cubeCoverage Z').sub
      (integrableOn_Ioi_two_mul_sub_cubeCoverage Z)
  have hg_nn : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ g r := fun r hr ↦ by
    have hr_pos := Set.mem_Ioi.mp hr; have hcov := hle r hr_pos.le; dsimp [g]; nlinarith
  have hlow : ∀ r ∈ Set.Ioc a b, 2 * a * ε ≤ g r := fun r hr ↦ by
    obtain ⟨hra, hrb⟩ := Set.mem_Ioc.mp hr
    have hr_ge : r₀ ≤ r := by dsimp [a] at hra; linarith
    have hr_lt : r - r₀ < δ := by dsimp [b] at hrb; linarith
    have hdist : dist r r₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr_ge)]; exact hr_lt
    have hZ' : cubeCoverage Z' r < cubeCoverage Z' r₀ + ε := by
      have hc := hclose (Set.mem_Ici.mpr hr_ge) hdist
      rw [Real.dist_eq] at hc; linarith [(abs_lt.mp hc).2]
    have hZ : cubeCoverage Z r₀ ≤ cubeCoverage Z r := monotone_cubeCoverage Z hr_ge
    have hdiff : ε ≤ cubeCoverage Z r - cubeCoverage Z' r := by dsimp [ε] at hZ' ⊢; linarith
    dsimp [g]; nlinarith [hra, ha_pos, hε]
  have hint_pos : 0 < ∫ r in Set.Ioi (0 : ℝ), g r := by
    have hab : a < b := by dsimp [a, b]; linarith
    calc
      0 < (b - a) * (2 * a * ε) := by positivity
      _ = ∫ _ in Set.Ioc a b, (2 * a * ε) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith)]
      _ ≤ ∫ r in Set.Ioc a b, g r :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (hg_int.mono_set hsub) measurableSet_Ioc hlow
      _ ≤ ∫ r in Set.Ioi (0 : ℝ), g r :=
        setIntegral_mono_set hg_int
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using hg_nn r hr)
          (Eventually.of_forall hsub)
  rw [quantError_eq_integral_Ioi_two_mul_sub_cubeCoverage Z,
    quantError_eq_integral_Ioi_two_mul_sub_cubeCoverage Z']
  rw [integral_sub (integrableOn_Ioi_two_mul_sub_cubeCoverage Z')
    (integrableOn_Ioi_two_mul_sub_cubeCoverage Z)] at hint_pos
  linarith

end CoverageAndDist

/-! ### 3. Continuity of Coverage Functions -/

/-- In positive dimension $d \ge 1$, $r \mapsto C_d(\mathbb{Z}_n, r)$ is continuous on
$\mathbb{R}$. -/
theorem continuous_cubeCoverage {d n : ℕ} (hd : 1 ≤ d)
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) : Continuous (cubeCoverage Z) := by
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let c₀ : ℝ := (ENNReal.ofReal (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))).toReal
  let K : ℝ := (n : ℝ) * c₀ / (2 : ℝ) ^ d
  have hball_vol : ∀ (z : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 ≤ r →
      volume.real (Metric.closedBall z r) = r ^ d * c₀ := fun z {r} hr ↦ by
    rw [Measure.real, EuclideanSpace.volume_closedBall, Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
  have hlip : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ →
      cubeCoverage Z r₂ - cubeCoverage Z r₁ ≤ K * r₂ ^ d - K * r₁ ^ d := by
    intro r₁ r₂ hr₁ hr₁₂
    have hr₂ : 0 ≤ r₂ := hr₁.trans hr₁₂
    let A₁ := symmCube d ∩ designBallUnion Z r₁
    let A₂ := symmCube d ∩ designBallUnion Z r₂
    have hsubA : A₁ ⊆ A₂ := Set.inter_subset_inter_right _ (monotone_designBallUnion Z hr₁₂)
    have hmeasA₁ : MeasurableSet A₁ :=
      (measurableSet_symmCube d).inter (measurableSet_designBallUnion Z r₁)
    have hfin_cube : volume (symmCube d) ≠ ⊤ := by rw [volume_symmCube]; exact ENNReal.ofReal_ne_top
    have hfinA₂ : volume A₂ ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_cube (measure_mono Set.inter_subset_left)
    have hdiff_eq : volume.real A₂ - volume.real A₁ = volume.real (A₂ \ A₁) :=
      (measureReal_sdiff hsubA hmeasA₁ hfinA₂).symm
    have hdiff_sub : A₂ \ A₁ ⊆
        ⋃ j : Fin n, (Metric.closedBall (Z j) r₂ \ Metric.closedBall (Z j) r₁) := by
      rintro x ⟨⟨hxc, hx₂⟩, hx₁⟩
      simp only [designBallUnion_def, Set.mem_iUnion] at hx₂
      obtain ⟨j, hj₂⟩ := hx₂
      exact Set.mem_iUnion.mpr ⟨j, hj₂, fun hj₁ ↦ hx₁ ⟨hxc, Set.mem_iUnion.mpr ⟨j, hj₁⟩⟩⟩
    have hfin_u : volume
        (⋃ j : Fin n, (Metric.closedBall (Z j) r₂ \ Metric.closedBall (Z j) r₁)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.sum_lt_top.mpr fun _ _ ↦
        (measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top).ne
        (measure_iUnion_fintype_le volume _)
    have hvol_le : volume.real (A₂ \ A₁) ≤ (n : ℝ) * c₀ * (r₂ ^ d - r₁ ^ d) := by
      calc
        volume.real (A₂ \ A₁) ≤ ∑ j : Fin n,
            volume.real (Metric.closedBall (Z j) r₂ \ Metric.closedBall (Z j) r₁) :=
          (measureReal_mono hdiff_sub hfin_u).trans (measureReal_iUnion_fintype_le _)
        _ = ∑ _ : Fin n, (r₂ ^ d * c₀ - r₁ ^ d * c₀) := Finset.sum_congr rfl fun j _ ↦ by
          rw [measureReal_sdiff (Metric.closedBall_subset_closedBall hr₁₂) measurableSet_closedBall
            measure_closedBall_lt_top.ne, hball_vol (Z j) hr₂, hball_vol (Z j) hr₁]
        _ = (n : ℝ) * c₀ * (r₂ ^ d - r₁ ^ d) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [cubeCoverage_def, cubeCoverage_def, ← sub_div, hdiff_eq]
    calc
      volume.real (A₂ \ A₁) / (2 : ℝ) ^ d
        ≤ ((n : ℝ) * c₀ * (r₂ ^ d - r₁ ^ d)) / (2 : ℝ) ^ d := by gcongr
      _ = K * r₂ ^ d - K * r₁ ^ d := by dsimp [K]; ring
  have hcont_Ici : ContinuousOn (cubeCoverage Z) (Set.Ici 0) := by
    have hg : Continuous (fun r : ℝ ↦ K * r ^ d) := continuous_const.mul (continuous_pow d)
    rw [Metric.continuousOn_iff]
    intro r₀ hr₀ ε hε
    obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := r₀)) ε hε
    refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
    have hg_dist := hδg hdist
    rw [Real.dist_eq] at hg_dist ⊢
    rcases le_total r₀ r with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr (monotone_cubeCoverage Z hle))]
      exact (hlip (Set.mem_Ici.mp hr₀) hle).trans_lt ((le_abs_self _).trans_lt hg_dist)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (monotone_cubeCoverage Z hle))]
      rw [abs_sub_comm] at hg_dist
      exact (hlip (Set.mem_Ici.mp hr) hle).trans_lt ((le_abs_self _).trans_lt hg_dist)
  have hmax : cubeCoverage Z = (cubeCoverage Z) ∘ (fun r : ℝ ↦ max r 0) := by
    ext r; rcases le_or_gt r 0 with hr | hr
    · simp [max_eq_right hr, cubeCoverage_nonpos_of_pos_dim hd Z hr,
        cubeCoverage_nonpos_of_pos_dim hd Z le_rfl]
    · simp [max_eq_left hr.le]
  exact hmax ▸ hcont_Ici.comp_continuous (continuous_id.max continuous_const)
    fun r ↦ Set.mem_Ici.mpr (le_max_right r 0)

/-- In positive dimension $d \ge 1$, $r \mapsto C_{d, z, r}$ is continuous on $\mathbb{R}$. -/
theorem continuous_ballCubeFraction {d : ℕ} (hd : 1 ≤ d)
    (z : EuclideanSpace ℝ (Fin d)) : Continuous (ballCubeFraction z) :=
  (funext (ballCubeFraction_eq_cubeCoverage z)) ▸ continuous_cubeCoverage hd _

end Papers.arxiv_2005_07938
end
