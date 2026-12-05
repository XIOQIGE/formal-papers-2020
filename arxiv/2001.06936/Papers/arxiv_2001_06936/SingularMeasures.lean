module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Rocha, "Lp-improving properties of
   certain singular measures on the Heisenberg group", arXiv:2001.06936v2,
   https://arxiv.org/abs/2001.06936v2. Original paper copyright (c) 2020 Pablo Rocha, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2001_06936.HeisenbergGroup

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Quadratic Forms, Smooth Cut-Offs, and Singular Graph Measures on $\mathbb{H}^n$

This module formalizes quadratic forms $\varphi_A(y) = y^T A y$, smooth radial cut-offs $\eta$,
dyadic annuli $A_k$, and the singular Borel graph measures $\mu_A$ and $\nu_\gamma$ from Section 1
and Section 3 of Pablo Rocha, *"$L^p$-improving properties of certain singular measures on the
Heisenberg group"* (`arXiv:2001.06936v2`).

## Main declarations

- `Papers.arxiv_2001_06936.quadForm`, `Papers.arxiv_2001_06936.exists_symm_quadForm_eq`,
  `Papers.arxiv_2001_06936.graphMap`.
- `Papers.arxiv_2001_06936.IsCutoff`, `Papers.arxiv_2001_06936.exists_isCutoff`,
  `Papers.arxiv_2001_06936.dyadicAnnulus`.
- `Papers.arxiv_2001_06936.muA`, `Papers.arxiv_2001_06936.nuGamma`,
  `Papers.arxiv_2001_06936.isFiniteMeasure_nuZero`,
  `Papers.arxiv_2001_06936.isFiniteMeasure_nuGamma`,
  `Papers.arxiv_2001_06936.nuZero_le_muA`.

## Source correspondence

- `main.tex` (`arXiv:2001.06936v2`):
  - Section 1 (`\label{nu}`, `L111–L122`, `L152`): `quadForm`, `exists_symm_quadForm_eq`,
    `IsCutoff`, `muA`, `nuGamma`, `isFiniteMeasure_nuGamma`.
  - Section 3 (`L304`, `L338–L345`): `nuZero_le_muA`, `dyadicAnnulus`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2001_06936

section SingularMeasures

variable {n : ℕ}

/-- Quadratic form $\varphi_A(y) = y^T A y$ associated to a $2n \times 2n$ real matrix $A$. -/
def quadForm (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * n))) : ℝ :=
  y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)

/-- Definitional unfolding of `quadForm`. -/
theorem quadForm_def (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * n))) :
    quadForm A y = y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by rfl

@[simp]
theorem quadForm_zero (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) : quadForm A 0 = 0 := by
  simp [quadForm]

@[simp]
theorem quadForm_neg (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * n))) : quadForm A (-y) = quadForm A y := by
  simp [quadForm, Matrix.mulVec_neg]

/-- Scaling homogeneity $\varphi_A(c y) = c^2 \varphi_A(y)$. -/
theorem quadForm_smul (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * n))) :
    quadForm A (c • y) = c ^ 2 * quadForm A y := by
  simp only [quadForm, WithLp.ofLp_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
    smul_eq_mul]
  ring

/-- Every matrix $A$ induces the same quadratic form as its symmetric part
$\widetilde{A} = \frac{1}{2}(A + A^T)$. -/
theorem exists_symm_quadForm_eq (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    ∃ B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
      B.IsSymm ∧ ∀ y : EuclideanSpace ℝ (Fin (2 * n)), quadForm B y = quadForm A y := by
  refine ⟨(1 / 2 : ℝ) • (A + Aᵀ), ?_, fun y ↦ ?_⟩
  · ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, one_div]
    ring
  · have htr : y.ofLp ⬝ᵥ (Aᵀ *ᵥ y.ofLp) = y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
      rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
    simp only [quadForm, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
      htr, smul_eq_mul]
    ring

/-- Expansion $\varphi_A(x + y) = \varphi_A(x) + \varphi_A(y) + 2 x^T A y$ for symmetric $A$. -/
theorem quadForm_add {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    quadForm A (x + y) = quadForm A x + quadForm A y + 2 * (x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) := by
  have hsym : y.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
    rw [dotProduct_comm]
    conv_lhs => rw [← hA.eq]
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  simp only [quadForm, WithLp.ofLp_add, add_dotProduct, Matrix.mulVec_add, dotProduct_add, hsym]
  ring

/-- Expansion $\varphi_A(x - y) = \varphi_A(x) + \varphi_A(y) - 2 x^T A y$ for symmetric $A$. -/
theorem quadForm_sub {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    quadForm A (x - y) = quadForm A x + quadForm A y - 2 * (x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) := by
  simpa [sub_eq_add_neg, quadForm_neg, Matrix.mulVec_neg, dotProduct_neg] using
    quadForm_add hA x (-y)

@[fun_prop]
theorem contDiff_quadForm {m : WithTop ℕ∞} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    ContDiff ℝ m (quadForm A) := by
  unfold quadForm
  have hof : ContDiff ℝ m (fun y : EuclideanSpace ℝ (Fin (2 * n)) ↦ y.ofLp) :=
    (WithLp.linearEquiv 2 ℝ (Fin (2 * n) → ℝ)).toLinearMap.toContinuousLinearMap.contDiff
  simp only [dotProduct, Matrix.mulVec]
  exact ContDiff.sum fun i _ ↦
    ((contDiff_apply ℝ (fun _ ↦ ℝ) i).comp hof).mul
      (ContDiff.sum fun j _ ↦ contDiff_const.mul ((contDiff_apply ℝ (fun _ ↦ ℝ) j).comp hof))

/-- Graph embedding $y \mapsto (y, y^T A y) \in \mathbb{H}^n$. -/
def graphMap (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * n))) : HeisenbergGroup n :=
  ⟨y, quadForm A y⟩

/-- Definitional unfolding of `graphMap`. -/
theorem graphMap_def (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * n))) :
    graphMap A y = ⟨y, quadForm A y⟩ := by rfl

@[simp] theorem graphMap_x (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * n))) : (graphMap A y).x = y := by rfl

@[simp] theorem graphMap_t (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * n))) : (graphMap A y).t = quadForm A y := by rfl

@[fun_prop]
theorem continuous_graphMap (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    Continuous (graphMap A) := by
  have heq : graphMap A = fun y ↦ (⟨y, quadForm A y⟩ : HeisenbergGroup n) :=
    funext (graphMap_def A)
  rw [heq]
  exact HeisenbergGroup.continuous_mk.comp
    (continuous_id.prodMk (contDiff_quadForm (m := 0) A).continuous)

/-- Smooth compactly supported radial cut-off $\eta : \mathbb{R}^{2n} \to [0, 1]$ with $\eta(y) = 1$
for $|y| \le 1$ and $\eta(y) = 0$ for $|y| \ge 2$. -/
def IsCutoff (n : ℕ) (η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) η ∧
    (∀ y, η y ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ y, ‖y‖ ≤ 1 → η y = 1) ∧
    (∀ y, 2 ≤ ‖y‖ → η y = 0)

/-- Characterization of `IsCutoff`. -/
theorem isCutoff_iff {n : ℕ} {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} :
    IsCutoff n η ↔
      ContDiff ℝ (⊤ : ℕ∞) η ∧
        (∀ y, η y ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ y, ‖y‖ ≤ 1 → η y = 1) ∧
        (∀ y, 2 ≤ ‖y‖ → η y = 0) := by rfl

namespace IsCutoff

theorem contDiff {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η) :
    ContDiff ℝ (⊤ : ℕ∞) η := hη.1

theorem continuous {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η) :
    Continuous η := hη.1.continuous

theorem measurable {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η) :
    Measurable η := hη.continuous.measurable

theorem nonneg {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    (y : EuclideanSpace ℝ (Fin (2 * n))) : 0 ≤ η y := (hη.2.1 y).1

theorem le_one {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    (y : EuclideanSpace ℝ (Fin (2 * n))) : η y ≤ 1 := (hη.2.1 y).2

theorem eq_one_of_norm_le_one {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    {y : EuclideanSpace ℝ (Fin (2 * n))} (hy : ‖y‖ ≤ 1) : η y = 1 := hη.2.2.1 y hy

theorem eq_zero_of_two_le_norm {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    {y : EuclideanSpace ℝ (Fin (2 * n))} (hy : 2 ≤ ‖y‖) : η y = 0 := hη.2.2.2 y hy

/-- Reflected cut-off $y \mapsto \eta(-y)$ preserves `IsCutoff`. -/
theorem comp_neg {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η) :
    IsCutoff n (fun y ↦ η (-y)) :=
  ⟨hη.contDiff.comp contDiff_neg, fun y ↦ hη.2.1 (-y),
    fun y hy ↦ hη.eq_one_of_norm_le_one (by simpa using hy),
    fun y hy ↦ hη.eq_zero_of_two_le_norm (by simpa using hy)⟩

end IsCutoff

/-- Existence of a smooth compactly supported cut-off function satisfying `IsCutoff n`. -/
theorem exists_isCutoff (n : ℕ) : ∃ η, IsCutoff n η := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin (2 * n))) :=
    { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := one_lt_two }
  refine ⟨b, b.contDiff, fun y ↦ ⟨b.nonneg' y, b.le_one⟩,
    fun y hy ↦ b.one_of_mem_closedBall (by simpa using hy),
    fun y hy ↦ b.zero_of_le_dist (by simpa using hy)⟩

/-- Dyadic annulus $A_k = \{y \in \mathbb{R}^{2n} : 2^{-k} < |y| \le 2^{-k+1}\}$. -/
def dyadicAnnulus (n k : ℕ) : Set (EuclideanSpace ℝ (Fin (2 * n))) :=
  {y | (2⁻¹ : ℝ) ^ k < ‖y‖ ∧ ‖y‖ ≤ 2 * (2⁻¹ : ℝ) ^ k}

@[simp]
theorem mem_dyadicAnnulus_iff {k : ℕ} {y : EuclideanSpace ℝ (Fin (2 * n))} :
    y ∈ dyadicAnnulus n k ↔ (2⁻¹ : ℝ) ^ k < ‖y‖ ∧ ‖y‖ ≤ 2 * (2⁻¹ : ℝ) ^ k := by rfl

theorem measurableSet_dyadicAnnulus (n k : ℕ) : MeasurableSet (dyadicAnnulus n k) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

theorem dyadicAnnulus_pairwise_disjoint (n : ℕ) :
    Pairwise (fun j k ↦ Disjoint (dyadicAnnulus n j) (dyadicAnnulus n k)) := by
  intro j k hne
  wlog hjk : j < k
  · exact (this n hne.symm (lt_of_le_of_ne (not_lt.mp hjk) hne.symm)).symm
  rw [Set.disjoint_left]
  intro y hyj hyk
  have hle : 2 * (2⁻¹ : ℝ) ^ k ≤ (2⁻¹ : ℝ) ^ j := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hjk
    have hpow : 2 * (2⁻¹ : ℝ) ^ (j + m + 1) = (2⁻¹ : ℝ) ^ j * (2⁻¹ : ℝ) ^ m := by
      rw [pow_succ', pow_add]; ring
    rw [hpow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
  linarith [hyj.1, hyk.2]

theorem iUnion_dyadicAnnulus (n : ℕ) :
    ⋃ k : ℕ, dyadicAnnulus n k = {y : EuclideanSpace ℝ (Fin (2 * n)) | y ≠ 0 ∧ ‖y‖ ≤ 2} := by
  ext y
  simp only [Set.mem_iUnion, mem_dyadicAnnulus_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk1, hk2⟩
    refine ⟨norm_pos_iff.mp ((pow_pos (by positivity) k).trans hk1), hk2.trans ?_⟩
    simpa using mul_le_mul_of_nonneg_left
      (pow_le_one₀ (by positivity) (by norm_num : (2⁻¹ : ℝ) ≤ 1)) zero_le_two
  · rintro ⟨hy0, hy2⟩
    have hex : ∃ m : ℕ, (2⁻¹ : ℝ) ^ m < ‖y‖ :=
      exists_pow_lt_of_lt_one (norm_pos_iff.mpr hy0) (by norm_num)
    classical
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with hm0 | hmpos
    · simp only [hm0, pow_zero, mul_one]; exact hy2
    · have hnot := not_lt.mp (Nat.find_min hex (Nat.sub_lt hmpos zero_lt_one))
      have hpow : (2⁻¹ : ℝ) ^ (Nat.find hex - 1) = 2 * (2⁻¹ : ℝ) ^ Nat.find hex := by
        conv_rhs => rw [← Nat.sub_add_cancel hmpos, pow_succ']
        ring
      linarith

/-- The singular Borel measure $\mu_A$ on $\mathbb{H}^n$ supported on the graph of $\varphi_A$:
$\mu_A(E) = \int_{\mathbb{R}^{2n}} \chi_E(y, \varphi_A(y)) \, dy$. -/
noncomputable def muA (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    Measure (HeisenbergGroup n) :=
  Measure.map (graphMap A) volume

theorem muA_def (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    muA A = Measure.map (graphMap A) volume := by rfl

instance instIsFiniteMeasureOnCompactsMuA (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    IsFiniteMeasureOnCompacts (muA A) where
  lt_top_of_isCompact K hK := by
    rw [muA, Measure.map_apply (continuous_graphMap A).measurable hK.measurableSet]
    obtain ⟨R, hR⟩ := (hK.image HeisenbergGroup.continuous_x).isBounded.subset_closedBall 0
    refine (measure_mono fun y hy ↦ ?_).trans_lt
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) R).measure_lt_top
    exact hR ⟨graphMap A y, hy, rfl⟩

instance instSigmaFiniteMuA (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    SigmaFinite (muA A) := by
  refine ⟨⟨⟨fun k ↦ {p | ‖p.x‖ ≤ (k : ℝ)}, fun _ ↦ trivial, fun k ↦ ?_, ?_⟩⟩⟩
  · have hm : MeasurableSet {p : HeisenbergGroup n | ‖p.x‖ ≤ (k : ℝ)} :=
      measurableSet_le HeisenbergGroup.measurable_x.norm measurable_const
    rw [muA, Measure.map_apply (continuous_graphMap A).measurable hm]
    have hpre : graphMap A ⁻¹' {p : HeisenbergGroup n | ‖p.x‖ ≤ (k : ℝ)} =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (k : ℝ) := by
      ext y; simp [Metric.mem_closedBall, dist_zero_right]
    rw [hpre]
    exact (isCompact_closedBall _ _).measure_lt_top
  · ext p
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact exists_nat_ge ‖p.x‖

/-- The singular fractional Borel measure $\nu_\gamma$ on $\mathbb{H}^n$ for $0 \le \gamma < 2n$:
$\nu_\gamma(E) = \int_{\mathbb{R}^{2n}} \chi_E(y, \varphi_A(y)) \, \eta(y) \, |y|^{-\gamma} \, dy$.
-/
noncomputable def nuGamma (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ) (γ : ℝ) : Measure (HeisenbergGroup n) :=
  Measure.map (graphMap A)
    (volume.withDensity fun y ↦ ENNReal.ofReal (η y * ‖y‖ ^ (-γ)))

theorem nuGamma_def (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ) (γ : ℝ) :
    nuGamma A η γ = Measure.map (graphMap A)
      (volume.withDensity fun y ↦ ENNReal.ofReal (η y * ‖y‖ ^ (-γ))) := by rfl

theorem lintegral_muA (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {f : HeisenbergGroup n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(muA A) = ∫⁻ y, f (graphMap A y) :=
  lintegral_map hf (continuous_graphMap A).measurable

theorem muA_apply (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {E : Set (HeisenbergGroup n)} (hE : MeasurableSet E) :
    muA A E = volume (graphMap A ⁻¹' E) :=
  Measure.map_apply (continuous_graphMap A).measurable hE

theorem lintegral_nuGamma (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : Measurable η) (γ : ℝ)
    {f : HeisenbergGroup n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(nuGamma A η γ) =
      ∫⁻ y, f (graphMap A y) * ENNReal.ofReal (η y * ‖y‖ ^ (-γ)) := by
  rw [nuGamma, lintegral_map hf (continuous_graphMap A).measurable]
  change ∫⁻ y, (f ∘ graphMap A) y
    ∂(volume.withDensity fun y ↦ ENNReal.ofReal (η y * ‖y‖ ^ (-γ))) = _
  rw [lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop)
    (hf.comp (continuous_graphMap A).measurable).aemeasurable]
  simp [mul_comm]

theorem nuGamma_apply (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : Measurable η) (γ : ℝ)
    {E : Set (HeisenbergGroup n)} (hE : MeasurableSet E) :
    nuGamma A η γ E =
      ∫⁻ y, E.indicator 1 (graphMap A y) * ENNReal.ofReal (η y * ‖y‖ ^ (-γ)) := by
  rw [← lintegral_indicator_one hE, lintegral_nuGamma A hη γ (measurable_one.indicator hE)]

/-- Total-mass finiteness of $\nu_0 = \eta \mu_A$ for all $n \in \mathbb{N}$. -/
theorem isFiniteMeasure_nuZero (n : ℕ) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η) :
    IsFiniteMeasure (nuGamma A η 0) := by
  constructor
  rw [← lintegral_one, lintegral_nuGamma A hη.measurable 0 measurable_const]
  simp only [one_mul, neg_zero, Real.rpow_zero, mul_one]
  have hle : ∀ y : EuclideanSpace ℝ (Fin (2 * n)),
      ENNReal.ofReal (η y) ≤
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 2).indicator 1 y := by
    intro y
    by_cases hy : ‖y‖ ≤ 2
    · rw [Set.indicator_of_mem (by rwa [Metric.mem_closedBall, dist_zero_right])]
      exact ENNReal.ofReal_le_one.mpr (hη.le_one y)
    · rw [hη.eq_zero_of_two_le_norm (not_le.mp hy).le, ENNReal.ofReal_zero]
      exact zero_le
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_indicator_one measurableSet_closedBall]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 2).measure_lt_top

/-- Total-mass finiteness of $\nu_\gamma$ for $1 \le n$ and $0 \le \gamma < 2n$. -/
theorem isFiniteMeasure_nuGamma (hn : 1 ≤ n) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 2 * n) :
    IsFiniteMeasure (nuGamma A η γ) := by
  constructor
  rw [← lintegral_one, lintegral_nuGamma A hη.measurable γ measurable_const]
  simp only [one_mul]
  have hnull0 : (volume : Measure (EuclideanSpace ℝ (Fin (2 * n)))) {0} = 0 := by
    have : Nontrivial (EuclideanSpace ℝ (Fin (2 * n))) := by
      rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
      exact Nat.mul_pos zero_lt_two hn
    exact measure_singleton 0
  have hae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin (2 * n)))),
      ENNReal.ofReal (η y * ‖y‖ ^ (-γ)) ≤ ∑' k : ℕ, (dyadicAnnulus n k).indicator
        (fun _ ↦ ENNReal.ofReal (((2⁻¹ : ℝ) ^ k) ^ (-γ))) y := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) hnull0
    simp only [Set.mem_ofPred_eq, not_le] at hy
    by_contra hy0
    by_cases hy2 : ‖y‖ ≤ 2
    · have hyU : y ∈ ⋃ k : ℕ, dyadicAnnulus n k := (iUnion_dyadicAnnulus n).symm ▸ ⟨hy0, hy2⟩
      obtain ⟨k, hky⟩ := Set.mem_iUnion.mp hyU
      have hterm : ENNReal.ofReal (η y * ‖y‖ ^ (-γ)) ≤ (dyadicAnnulus n k).indicator
          (fun _ ↦ ENNReal.ofReal (((2⁻¹ : ℝ) ^ k) ^ (-γ))) y := by
        rw [Set.indicator_of_mem hky]
        refine ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left
          (Real.rpow_nonneg (norm_nonneg _) _) (hη.le_one y)).trans
          (Real.rpow_le_rpow_of_nonpos (by positivity) hky.1.le (neg_nonpos.mpr hγ₀)))
      exact (hterm.trans (le_tsum (fun j ↦ (dyadicAnnulus n j).indicator
        (fun _ ↦ ENNReal.ofReal (((2⁻¹ : ℝ) ^ j) ^ (-γ))) y) k)).not_gt hy
    · simp [hη.eq_zero_of_two_le_norm (not_le.mp hy2).le] at hy
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) = 2 * n := by
    simp [finrank_euclideanSpace]
  have hvol_ball : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1) < ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1).measure_lt_top
  let C₀ : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1)).toReal *
    2 ^ (2 * n)
  let r : ℝ := (2⁻¹ : ℝ) ^ (2 * n - γ)
  have hC₀ : 0 ≤ C₀ := by positivity
  have hr₀ : 0 ≤ r := by positivity
  have hr₁ : r < 1 := Real.rpow_lt_one (by positivity) (by norm_num) (by linarith)
  calc ∫⁻ y, ENNReal.ofReal (η y * ‖y‖ ^ (-γ))
      ≤ ∫⁻ y, ∑' k : ℕ, (dyadicAnnulus n k).indicator
          (fun _ ↦ ENNReal.ofReal (((2⁻¹ : ℝ) ^ k) ^ (-γ))) y := lintegral_mono_ae hae
    _ = ∑' k : ℕ, ∫⁻ y, (dyadicAnnulus n k).indicator
          (fun _ ↦ ENNReal.ofReal (((2⁻¹ : ℝ) ^ k) ^ (-γ))) y :=
        lintegral_tsum fun k ↦
          (measurable_const.indicator (measurableSet_dyadicAnnulus n k)).aemeasurable
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C₀ * r ^ k) := by
        refine tsum_le_tsum fun k ↦ ?_
        rw [lintegral_indicator_const (measurableSet_dyadicAnnulus n k)]
        have hvol_k : volume (dyadicAnnulus n k) ≤
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1) *
              ENNReal.ofReal ((2 * (2⁻¹ : ℝ) ^ k) ^ (2 * n)) := by
          refine (measure_mono fun y hy ↦ by
            rw [Metric.mem_closedBall, dist_zero_right]; exact hy.2).trans ?_
          rw [Measure.addHaar_closedBall volume 0 (by positivity), hfin, mul_comm]
          exact mul_le_mul_of_nonneg_right (measure_mono Metric.ball_subset_closedBall) zero_le
        refine (mul_le_mul_of_nonneg_left hvol_k zero_le).trans ?_
        rw [← ENNReal.ofReal_toReal hvol_ball.ne, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        dsimp [C₀, r]
        rw [mul_pow, ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ k) (2 * n),
          ← Real.rpow_natCast (2⁻¹ : ℝ) k, ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ (2 * n - γ)) k, ← Real.rpow_mul (by positivity)]
        have hexp : (2⁻¹ : ℝ) ^ ((k : ℝ) * -γ) * (2⁻¹ : ℝ) ^ ((k : ℝ) * ↑(2 * n)) =
            (2⁻¹ : ℝ) ^ ((2 * n - γ) * (k : ℝ)) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; push_cast; ring
        calc (2⁻¹ : ℝ) ^ ((k : ℝ) * -γ) *
              ((volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1)).toReal *
                (2 ^ (2 * n) * (2⁻¹ : ℝ) ^ ((k : ℝ) * ↑(2 * n))))
            = (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1)).toReal *
                2 ^ (2 * n) *
                ((2⁻¹ : ℝ) ^ ((k : ℝ) * -γ) * (2⁻¹ : ℝ) ^ ((k : ℝ) * ↑(2 * n))) := by ring
          _ = (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1)).toReal *
                2 ^ (2 * n) * (2⁻¹ : ℝ) ^ ((2 * n - γ) * (k : ℝ)) := by rw [hexp]
    _ = ENNReal.ofReal (∑' k : ℕ, C₀ * r ^ k) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hC₀ (pow_nonneg hr₀ k))
          ((summable_geometric_of_lt_one hr₀ hr₁).mul_left C₀)]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Dominance $\nu_0 = \eta \mu_A \le \mu_A$ for any cut-off $\eta$. -/
theorem nuZero_le_muA (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η) :
    nuGamma A η 0 ≤ muA A := by
  refine Measure.le_iff.2 fun E hE ↦ ?_
  rw [nuGamma_apply A hη.measurable 0 hE, muA_apply A hE,
    ← lintegral_indicator_one ((continuous_graphMap A).measurable hE)]
  refine lintegral_mono fun y ↦ ?_
  simp only [neg_zero, Real.rpow_zero, mul_one]
  exact mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr (hη.le_one y))

end SingularMeasures

end Papers.arxiv_2001_06936
