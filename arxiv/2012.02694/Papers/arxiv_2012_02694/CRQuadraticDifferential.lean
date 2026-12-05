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

public import PaperLib.Geometry.Complex.CRManifold.Spherical
public import Papers.arxiv_2012_02694.CRHalfTranslation
public import Papers.arxiv_2012_02694.HeisenbergB2Uniqueness
public import TauCeti.Geometry.Manifold.DifferentialForm.Complexification
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Assoc
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# CR Quadratic Differentials, Intrinsic Volume, and Spherical Cocycles

Intrinsic Section 1.1 CR quadratic differentials from Robin Timsit,
*Moduli of Legendrian foliations and quadratic differentials in the Heisenberg group*
(`arXiv:2012.02694`, `main.tex` lines 105, 146–181): rank-1 automatic involutivity
( item 1), `Λ^{1,0} ⊗ Λ^{1,0}` quadratic differentials
(`CRQuadraticDifferential`), intrinsic trajectories, `q`-length, and `q`-volume
with exact Heisenberg equivalences, and spherical CR cocycle bijection (`SphericalQDCocycle`).
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2012_02694

open Bundle Complex CRManifold Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ComplexConjugate ContDiff ENNReal Manifold NNReal Real TensorProduct

local notation:max "Euclid3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Rank-One Automatic Involutivity in Dimension 3 ( item 1) -/

section RankOneInvolutivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- **Rank-one automatic involutivity**: on any `C^2` real manifold, a
transverse complex subbundle `dist` locally spanned by a single `C^k` (`1 ≤ k`) complex vector
field is automatically involutive (`[dist, dist] ⊆ dist`). -/
theorem isInvolutiveComplexDistribution_of_rankOne {k : ℕ∞ω} (hk : 1 ≤ k)
    (dist : Π x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x))
    (hframe : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y,
        CMDiff[U] k (T% fun y ↦ realPart (TangentSpace I y) (Z y)) ∧
        CMDiff[U] k (T% fun y ↦ imaginaryPart (TangentSpace I y) (Z y)) ∧
        ∀ y ∈ U, Submodule.span ℂ {Z y} = dist y) : IsInvolutiveComplexDistribution I dist :=
  let hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  isInvolutiveComplexDistribution_of_locally_spanned_single (I := I) fun x ↦
    let ⟨U, hU, hx, Z, hre, him, hsp⟩ := hframe x
    ⟨U, hU, hx, Z, hre.mdifferentiableOn hk0, him.mdifferentiableOn hk0, hsp⟩

/-- **Rank-one CR structure constructor** from a local single `C^k` (`1 ≤ k`) complex generator
on any `C^2` real manifold modeled on a complete space. -/
def crStructureOfRankOne {k : ℕ∞ω} (hk : 1 ≤ k)
    (dist : Π x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x))
    (hfin : ∀ x : M, Module.finrank ℂ (dist x) = 1)
    (hdisj : ∀ x : M, Disjoint (dist x) (conjSubmodule (dist x)))
    (hframe : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y,
        CMDiff[U] k (T% fun y ↦ realPart (TangentSpace I y) (Z y)) ∧
        CMDiff[U] k (T% fun y ↦ imaginaryPart (TangentSpace I y) (Z y)) ∧
        (∀ y ∈ U, Z y ≠ 0) ∧ ∀ y ∈ U, Submodule.span ℂ {Z y} = dist y) : CRStructure I M k 1 :=
  CRStructure.mkOfRankOne hk dist hfin hdisj fun x ↦
    let ⟨U, hU, hx, Z, hre, him, hne, hsp⟩ := hframe x
    ⟨U, hU, hx, fun _ ↦ Z, fun _ ↦ hre, fun _ ↦ him,
      fun y hy ↦ linearIndependent_unique_iff.mpr (hne y hy),
      fun y hy ↦ by simpa [Set.range_const] using hsp y hy⟩

@[simp] theorem crStructureOfRankOne_dist {k : ℕ∞ω} (hk : 1 ≤ k)
    (dist : Π x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x))
    (hfin : ∀ x : M, Module.finrank ℂ (dist x) = 1)
    (hdisj : ∀ x : M, Disjoint (dist x) (conjSubmodule (dist x)))
    (hframe : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y,
        CMDiff[U] k (T% fun y ↦ realPart (TangentSpace I y) (Z y)) ∧
        CMDiff[U] k (T% fun y ↦ imaginaryPart (TangentSpace I y) (Z y)) ∧
        (∀ y ∈ U, Z y ≠ 0) ∧ ∀ y ∈ U, Submodule.span ℂ {Z y} = dist y) :
    (crStructureOfRankOne I hk dist hfin hdisj hframe).dist = dist :=
  CRStructure.mkOfRankOne_dist _ _ _ _ _

omit [CompleteSpace E] in
/-- On a 3-dimensional real manifold, a rank-1 CR structure has a codimension-1 (rank-2)
underlying real distribution. -/
theorem crStructure_threeDim_finrank_realDistribution (hdim : Module.finrank ℝ E = 3)
    {k : ℕ∞ω} (V : CRStructure I M k 1) (x : M) :
    Module.finrank ℝ (V.realDistribution x) = 2 ∧
      Module.finrank ℝ (V.realDistribution x) + 1 = Module.finrank ℝ E := by
  have := V.finrank_realDistribution x; omega

end RankOneInvolutivity

/-! ### 2. Canonical `Λ^{1,0}` Pairing and Intrinsic CR Quadratic Differentials -/

section IntrinsicCRQD

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {k : ℕ∞ω}

/-- Canonical `ℂ`-linear pairing embedding `Λ^{1,0}_x ⊗_ℂ Λ^{1,0}_x` into `ℂ`-bilinear forms
`V_x × V_x → ℂ`. -/
def lambda10PairEval {n : ℕ} (V : CRStructure I M k n) (x : M) :
    (lambda10Fiber (V.dist x) ⊗[ℂ] lambda10Fiber (V.dist x)) →ₗ[ℂ]
      (V.dist x →ₗ[ℂ] V.dist x →ₗ[ℂ] ℂ) :=
  TensorProduct.lift
    { toFun := fun α ↦
        { toFun := fun β ↦ LinearMap.mk₂ ℂ
            (fun z w ↦ lambda10FiberEquivDual (V.disjoint_conj x) α z *
              lambda10FiberEquivDual (V.disjoint_conj x) β w)
            (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [smul_eq_mul, mul_assoc])
            (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)
          map_add' := fun _ _ ↦ by ext z w; simp [mul_add]
          map_smul' := fun _ _ ↦ by ext z w; simp [smul_eq_mul]; ring }
      map_add' := fun _ _ ↦ by ext β z w; simp [add_mul]
      map_smul' := fun _ _ ↦ by ext β z w; simp [smul_eq_mul, mul_assoc] }

@[simp] theorem lambda10PairEval_tmul {n : ℕ} (V : CRStructure I M k n) (x : M)
    (α β : lambda10Fiber (V.dist x)) (z w : V.dist x) :
    lambda10PairEval V x (α ⊗ₜ[ℂ] β) z w =
      lambda10FiberEquivDual (V.disjoint_conj x) α z *
        lambda10FiberEquivDual (V.disjoint_conj x) β w := by
  rw [lambda10PairEval, TensorProduct.lift.tmul]; rfl

/-- Pointwise quadratic evaluation `q_x(z, z)` of `q_x ∈ Λ^{1,0}_x ⊗_ℂ Λ^{1,0}_x` on
`z ∈ V_x`. -/
def crQDPointwiseEval {n : ℕ} (V : CRStructure I M k n) (x : M)
    (q_x : lambda10Fiber (V.dist x) ⊗[ℂ] lambda10Fiber (V.dist x)) (z : V.dist x) : ℂ :=
  lambda10PairEval V x q_x z z

/-- Definitional unfolding of `crQDPointwiseEval`. -/
@[grind =] theorem crQDPointwiseEval_def {n : ℕ} (V : CRStructure I M k n) (x : M)
    (q_x : lambda10Fiber (V.dist x) ⊗[ℂ] lambda10Fiber (V.dist x)) (z : V.dist x) :
    crQDPointwiseEval V x q_x z = lambda10PairEval V x q_x z z := rfl

@[simp] theorem crQDPointwiseEval_tmul {n : ℕ} (V : CRStructure I M k n) (x : M)
    (α β : lambda10Fiber (V.dist x)) (z : V.dist x) :
    crQDPointwiseEval V x (α ⊗ₜ[ℂ] β) z =
      lambda10FiberEquivDual (V.disjoint_conj x) α z *
        lambda10FiberEquivDual (V.disjoint_conj x) β z := lambda10PairEval_tmul V x α β z z

@[simp] theorem crQDPointwiseEval_zero_left {n : ℕ} (V : CRStructure I M k n) (x : M)
    (z : V.dist x) : crQDPointwiseEval V x 0 z = 0 := by simp [crQDPointwiseEval]
@[simp] theorem crQDPointwiseEval_add_left {n : ℕ} (V : CRStructure I M k n) (x : M)
    (q₁ q₂ : lambda10Fiber (V.dist x) ⊗[ℂ] lambda10Fiber (V.dist x)) (z : V.dist x) :
    crQDPointwiseEval V x (q₁ + q₂) z =
      crQDPointwiseEval V x q₁ z + crQDPointwiseEval V x q₂ z := by simp [crQDPointwiseEval]
@[simp] theorem crQDPointwiseEval_neg_left {n : ℕ} (V : CRStructure I M k n) (x : M)
    (q_x : lambda10Fiber (V.dist x) ⊗[ℂ] lambda10Fiber (V.dist x)) (z : V.dist x) :
    crQDPointwiseEval V x (-q_x) z = -crQDPointwiseEval V x q_x z := by simp [crQDPointwiseEval]
@[simp] theorem crQDPointwiseEval_sub_left {n : ℕ} (V : CRStructure I M k n) (x : M)
    (q₁ q₂ : lambda10Fiber (V.dist x) ⊗[ℂ] lambda10Fiber (V.dist x)) (z : V.dist x) :
    crQDPointwiseEval V x (q₁ - q₂) z =
      crQDPointwiseEval V x q₁ z - crQDPointwiseEval V x q₂ z := by simp [crQDPointwiseEval]
@[simp] theorem crQDPointwiseEval_smul_left {n : ℕ} (V : CRStructure I M k n) (x : M) (c : ℂ)
    (q_x : lambda10Fiber (V.dist x) ⊗[ℂ] lambda10Fiber (V.dist x)) (z : V.dist x) :
    crQDPointwiseEval V x (c • q_x) z = c * crQDPointwiseEval V x q_x z := by
  simp [crQDPointwiseEval, smul_eq_mul]

/-- Quadratic homogeneity `q_x(c z, c z) = c² q_x(z, z)`. -/
@[simp] theorem crQDPointwiseEval_smul {n : ℕ} (V : CRStructure I M k n) (x : M)
    (q_x : lambda10Fiber (V.dist x) ⊗[ℂ] lambda10Fiber (V.dist x)) (c : ℂ) (z : V.dist x) :
    crQDPointwiseEval V x q_x (c • z) = c ^ 2 * crQDPointwiseEval V x q_x z := by
  simp only [crQDPointwiseEval_def, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- Injectivity of `lambda10PairEval V x`: a fiber tensor is uniquely determined by its bilinear
evaluation on `V.dist x × V.dist x`. -/
theorem lambda10PairEval_injective {n : ℕ} (V : CRStructure I M k n) (x : M) :
    Function.Injective (lambda10PairEval V x) := by
  let b := (Module.finBasis ℂ (V.dist x)).reindex (finCongr (V.finrank_eq x))
  let ψ := lambda10FiberEquivDual (V.disjoint_conj x)
  let e := fun p : Fin n ↦ ψ.symm (b.dualBasis p)
  have hr (α) : α = ∑ p, ψ α (b p) • e p := ψ.injective (b.ext fun q ↦ by simp [e])
  let inv (B : V.dist x →ₗ[ℂ] V.dist x →ₗ[ℂ] ℂ) := ∑ p, ∑ q, B (b p) (b q) • (e p ⊗ₜ[ℂ] e q)
  have hl (q) : inv (lambda10PairEval V x q) = q := by
    induction q using TensorProduct.inductionOn with
    | tmul α β =>
      conv_rhs => rw [hr α, hr β]
      simp only [inv, lambda10PairEval_tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
        TensorProduct.smul_tmul_smul]; exact Finset.sum_comm
    | add x y h₁ h₂ =>
      dsimp only [inv] at h₁ h₂ ⊢
      simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
      rw [h₁, h₂]
  intro q₁ q₂ hq; rw [← hl q₁, ← hl q₂, hq]

/-- **Rank-1 pointwise fiber characterization**: when `dim_ℂ V_x = 1` and `z ∈ V_x` is nonzero,
evaluating `q_x ↦ crQDPointwiseEval V x q_x z` is injective and recovers `q_x`. -/
theorem crQDPointwiseEval_injective_of_rankOne (V : CRStructure I M k 1) (x : M)
    {z : V.dist x} (hz : z ≠ 0) : Function.Injective (fun q_x ↦ crQDPointwiseEval V x q_x z) := by
  have hs : Submodule.span ℂ {z} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hz, V.finrank_eq x])
  intro q₁ q₂ hq; apply lambda10PairEval_injective V x; ext u v
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hs.symm ▸ Submodule.mem_top : u ∈ _)
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp (hs.symm ▸ Submodule.mem_top : v ∈ _)
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  dsimp only at hq; rw [← crQDPointwiseEval_def, ← crQDPointwiseEval_def, hq]

/-- Dual `(1,0)`-covector class `α_z ∈ Λ^{1,0}_x` satisfying `α_z(z) = 1` for a nonzero vector
`z ∈ V_x` in a rank-1 CR distribution. -/
def lambda10DualOfGenerator (V : CRStructure I M k 1) (x : M) {z : V.dist x} (hz : z ≠ 0) :
    lambda10Fiber (V.dist x) :=
  let hli : LinearIndependent ℂ (fun _ : Fin 1 ↦ z) := linearIndependent_unique_iff.mpr hz
  let b := (Module.Basis.span hli).map ((LinearEquiv.ofEq _ _ (Submodule.eq_top_of_finrank_eq (by
    rw [Set.range_const, finrank_span_singleton hz, V.finrank_eq x]))).trans Submodule.topEquiv)
  (lambda10FiberEquivDual (V.disjoint_conj x)).symm (b.dualBasis 0)

@[simp] theorem lambda10FiberEquivDual_lambda10DualOfGenerator (V : CRStructure I M k 1)
    (x : M) {z : V.dist x} (hz : z ≠ 0) :
    lambda10FiberEquivDual (V.disjoint_conj x) (lambda10DualOfGenerator V x hz) z = 1 := by
  dsimp only [lambda10DualOfGenerator]; rw [LinearEquiv.apply_symm_apply]
  let hli : LinearIndependent ℂ (fun _ : Fin 1 ↦ z) := linearIndependent_unique_iff.mpr hz
  let b := (Module.Basis.span hli).map ((LinearEquiv.ofEq _ _ (Submodule.eq_top_of_finrank_eq (by
    rw [Set.range_const, finrank_span_singleton hz, V.finrank_eq x]))).trans Submodule.topEquiv)
  exact (congrArg (b.dualBasis 0) (by simp [b, Module.Basis.span_apply] : z = b 0)).trans
    (by rw [Module.Basis.dualBasis_apply_self]; simp)

/-- In rank 1, every `q_x ∈ Λ^{1,0}_x ⊗_ℂ Λ^{1,0}_x` factors uniquely along any nonzero `z ∈ V_x`
as `q_x(z, z) • (α_z ⊗ α_z)`. -/
theorem eq_smul_lambda10DualOfGenerator_tmul (V : CRStructure I M k 1) (x : M)
    (q_x : lambda10Fiber (V.dist x) ⊗[ℂ] lambda10Fiber (V.dist x)) {z : V.dist x} (hz : z ≠ 0) :
    q_x = crQDPointwiseEval V x q_x z •
      (lambda10DualOfGenerator V x hz ⊗ₜ[ℂ] lambda10DualOfGenerator V x hz) := by
  apply crQDPointwiseEval_injective_of_rankOne V x hz; simp

private lemma cmdAt_cmul {E₀ H₀ M₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace M₀]
    [ChartedSpace H₀ M₀] {n : ℕ∞ω} {f g : M₀ → ℂ} {x : M₀}
    (hf : ContMDiffAt I₀ 𝓘(ℝ, ℂ) n f x) (hg : ContMDiffAt I₀ 𝓘(ℝ, ℂ) n g x) :
    ContMDiffAt I₀ 𝓘(ℝ, ℂ) n (fun y ↦ f y * g y) x :=
  (contDiff_mul.of_le le_top).contMDiff.contMDiffAt.comp x (hf.prodMk_space hg)

private lemma contMDiffOn_frame_ratio {U₁ U₂ : Set M} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {Z₁ Z₂ : Π y : M, ℂ ⊗[ℝ] TangentSpace I y}
    (hZ₁re : CMDiff[U₁] k (T% fun y ↦ realPart (TangentSpace I y) (Z₁ y)))
    (hZ₁im : CMDiff[U₁] k (T% fun y ↦ imaginaryPart (TangentSpace I y) (Z₁ y)))
    (hZ₂re : CMDiff[U₂] k (T% fun y ↦ realPart (TangentSpace I y) (Z₂ y)))
    (hZ₂im : CMDiff[U₂] k (T% fun y ↦ imaginaryPart (TangentSpace I y) (Z₂ y)))
    (V : CRStructure I M k 1) (hZ₁ne : ∀ y ∈ U₁, Z₁ y ≠ 0)
    (hZ₁mem : ∀ y ∈ U₁, Z₁ y ∈ V.dist y) (hZ₂mem : ∀ y ∈ U₂, Z₂ y ∈ V.dist y) :
    ∃ f : M → ℂ, ContMDiffOn I 𝓘(ℝ, ℂ) k f (U₁ ∩ U₂) ∧ ∀ y ∈ U₁ ∩ U₂, Z₂ y = f y • Z₁ y := by
  have hmem (y : M) (hy₁ : y ∈ U₁) (hy₂ : y ∈ U₂) : ∃ c : ℂ, Z₂ y = c • Z₁ y := by
    have hS : Submodule.span ℂ {(⟨Z₁ y, hZ₁mem y hy₁⟩ : V.dist y)} = ⊤ :=
      Submodule.eq_top_of_finrank_eq <| by
        rw [finrank_span_singleton (fun h ↦ hZ₁ne y hy₁ (congrArg Subtype.val h)), V.finrank_eq y]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hS ▸ Submodule.mem_top : (⟨Z₂ y, hZ₂mem y hy₂⟩ : V.dist y) ∈ _)
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  classical
  let f : M → ℂ := fun y ↦ if hy : y ∈ U₁ ∩ U₂ then (hmem y hy.1 hy.2).choose else 0
  refine ⟨f, fun x₀ hx₀ ↦ ?_, fun y hy ↦ by
    dsimp only [f]; split_ifs; exact (hmem y hy.1 hy.2).choose_spec⟩
  let e := trivializationAt E (TangentSpace I) x₀
  have hx₀B : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hinj {v : TangentSpace I x₀} (hv : v ≠ 0) : (e ⟨x₀, v⟩).2 ≠ 0 := fun h0 ↦ hv <| by
    rw [← e.symm_apply_apply_mk hx₀B v, h0, ← e.symmₗ_apply (R := ℝ) hx₀B, map_zero]
  let coord (ℓ : E →L[ℝ] ℝ) (Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y) (y : M) : ℂ :=
    (ℓ (e ⟨y, realPart (TangentSpace I y) (Z y)⟩).2 : ℂ) +
      Complex.I * (ℓ (e ⟨y, imaginaryPart (TangentSpace I y) (Z y)⟩).2 : ℂ)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : E →L[ℝ] ℝ, coord ℓ Z₁ x₀ ≠ 0 := by
    by_cases hre : realPart (TangentSpace I x₀) (Z₁ x₀) ≠ 0
    · obtain ⟨ℓ, -, hℓv⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr (hinj hre))
      exact ⟨ℓ, fun h0 ↦ norm_ne_zero_iff.mpr (hinj hre)
        (hℓv.symm.trans (by simpa [coord] using congrArg Complex.re h0))⟩
    · push Not at hre
      have him : imaginaryPart (TangentSpace I x₀) (Z₁ x₀) ≠ 0 := fun h0 ↦
        hZ₁ne x₀ hx₀.1 (complexification_ext (by simp [hre]) (by simp [h0]))
      obtain ⟨ℓ, -, hℓv⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr (hinj him))
      exact ⟨ℓ, fun h0 ↦ norm_ne_zero_iff.mpr (hinj him)
        (hℓv.symm.trans (by simpa [coord] using congrArg Complex.im h0))⟩
  have hcr {U : Set M} (hU : IsOpen U) (hxU : x₀ ∈ U) {Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y}
      (hre : CMDiff[U] k (T% fun y ↦ realPart (TangentSpace I y) (Z y)))
      (him : CMDiff[U] k (T% fun y ↦ imaginaryPart (TangentSpace I y) (Z y))) :
      ContMDiffAt I 𝓘(ℝ, ℂ) k (coord ℓ Z) x₀ :=
    let L : E →L[ℝ] ℂ := Complex.ofRealCLM.comp ℓ
    have hL (v : E) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) k L v :=
      (L.contDiff.of_le le_top).contMDiff.contMDiffAt
    ((hL _).comp x₀ ((contMDiffAt_section_iff x₀).mp ((hre x₀ hxU).contMDiffAt
      (hU.mem_nhds hxU)))).add (cmdAt_cmul contMDiffAt_const ((hL _).comp x₀
        ((contMDiffAt_section_iff x₀).mp ((him x₀ hxU).contMDiffAt (hU.mem_nhds hxU)))))
  have hc₁ := hcr hU₁ hx₀.1 hZ₁re hZ₁im
  have hdiv := cmdAt_cmul (hcr hU₂ hx₀.2 hZ₂re hZ₂im) (((contDiffAt_inv (𝕜 := ℝ) hℓ
    (n := ω)).of_le le_top).contMDiffAt.comp x₀ hc₁)
  refine (hdiv.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(hU₁.inter hU₂).mem_nhds hx₀, e.open_baseSet.mem_nhds hx₀B,
    hc₁.continuousAt.eventually_ne hℓ] with y hy hyB hy1
  have hfy : Z₂ y = f y • Z₁ y := by dsimp only [f]; split_ifs; exact (hmem y hy.1 hy.2).choose_spec
  have hlin := e.linear ℝ hyB
  have hsmul : coord ℓ Z₂ y = f y * coord ℓ Z₁ y := by
    simp only [coord, hfy, TauCeti.realPart_smul, TauCeti.imaginaryPart_smul, sub_eq_add_neg,
      ← neg_smul, hlin.1, hlin.2, map_add, map_smul, smul_eq_mul]
    exact Complex.ext (by simp [sub_eq_add_neg]) (by simp)
  dsimp only [Function.comp_apply]; rw [hsmul, mul_assoc, mul_inv_cancel₀ hy1, mul_one]

end IntrinsicCRQD

/-- A **`C^m` intrinsic CR quadratic differential** on `(M, V)` (`V : CRStructure I M k 1`): a
section `q : ∀ x : M, Λ^{1,0}_x ⊗_ℂ Λ^{1,0}_x` whose evaluation on every `C^k` local `(1,0)`
frame `(U, Z)` is `C^m` on `U`. -/
@[ext] structure CRQuadraticDifferential
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {k : ℕ∞ω} (V : CRStructure I M k 1) (m : ℕ∞ω) where
  /-- Underlying pointwise tensor section `x ↦ q_x ∈ Λ^{1,0}_x ⊗_ℂ Λ^{1,0}_x`. -/
  toFun : ∀ x : M, lambda10Fiber (V.dist x) ⊗[ℂ] lambda10Fiber (V.dist x)
  /-- Local evaluation along any `C^k` `(1,0)` frame `(U, Z)` is `C^m` on `U`. -/
  contMDiffOn_eval' : ∀ {U : Set M} {Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y} (f : M → ℂ),
    IsOpen U → CMDiff[U] k (T% fun y ↦ realPart (TangentSpace I y) (Z y)) →
    CMDiff[U] k (T% fun y ↦ imaginaryPart (TangentSpace I y) (Z y)) →
    (∀ y ∈ U, Z y ≠ 0) → (hZ : ∀ y ∈ U, Z y ∈ V.dist y) →
    (∀ (y : M) (hy : y ∈ U), f y = crQDPointwiseEval V y (toFun y) ⟨Z y, hZ y hy⟩) →
    ContMDiffOn I 𝓘(ℝ, ℂ) m f U

section IntrinsicCRQD

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {k : ℕ∞ω}

namespace CRQuadraticDifferential
variable {V : CRStructure I M k 1} {m : ℕ∞ω}
lemma exists_contMDiffOn_eval (q : CRQuadraticDifferential I M V m) {U : Set M}
    (hU : IsOpen U) {Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y}
    (hre : CMDiff[U] k (T% fun y ↦ realPart (TangentSpace I y) (Z y)))
    (him : CMDiff[U] k (T% fun y ↦ imaginaryPart (TangentSpace I y) (Z y)))
    (hne : ∀ y ∈ U, Z y ≠ 0) (hmem : ∀ y ∈ U, Z y ∈ V.dist y) :
    ∃ g : M → ℂ, ContMDiffOn I 𝓘(ℝ, ℂ) m g U ∧
      ∀ (y : M) (hy : y ∈ U), g y = crQDPointwiseEval V y (q.toFun y) ⟨Z y, hmem y hy⟩ := by
  classical
  exact ⟨fun y ↦ if hy : y ∈ U then crQDPointwiseEval V y (q.toFun y) ⟨Z y, hmem y hy⟩ else 0,
    q.contMDiffOn_eval' _ hU hre him hne hmem fun y hy ↦ by split_ifs; rfl,
    fun y hy ↦ by dsimp only; split_ifs; rfl⟩
instance : Zero (CRQuadraticDifferential I M V m) where
  zero := ⟨fun _ ↦ 0, fun _ _ _ _ _ _ hf ↦
    (contMDiffOn_const (c := (0 : ℂ))).congr fun y hy ↦ by rw [hf y hy]; simp⟩
instance : Add (CRQuadraticDifferential I M V m) where
  add q₁ q₂ := ⟨fun x ↦ q₁.toFun x + q₂.toFun x, fun _ hU hre him hne hmem hf ↦
    let ⟨_, hg₁, h₁⟩ := q₁.exists_contMDiffOn_eval hU hre him hne hmem
    let ⟨_, hg₂, h₂⟩ := q₂.exists_contMDiffOn_eval hU hre him hne hmem
    (hg₁.add hg₂).congr fun y hy ↦ by simp [hf y hy, h₁ y hy, h₂ y hy]⟩
instance : Neg (CRQuadraticDifferential I M V m) where
  neg q := ⟨fun x ↦ -q.toFun x, fun _ hU hre him hne hmem hf ↦
    let ⟨_, hg, h₁⟩ := q.exists_contMDiffOn_eval hU hre him hne hmem
    hg.neg.congr fun y hy ↦ by simp [hf y hy, h₁ y hy]⟩
instance : Sub (CRQuadraticDifferential I M V m) where
  sub q₁ q₂ := ⟨fun x ↦ q₁.toFun x - q₂.toFun x, fun _ hU hre him hne hmem hf ↦
    let ⟨_, hg₁, h₁⟩ := q₁.exists_contMDiffOn_eval hU hre him hne hmem
    let ⟨_, hg₂, h₂⟩ := q₂.exists_contMDiffOn_eval hU hre him hne hmem
    (hg₁.sub hg₂).congr fun y hy ↦ by simp [hf y hy, h₁ y hy, h₂ y hy]⟩
instance : SMul ℂ (CRQuadraticDifferential I M V m) where
  smul c q := ⟨fun x ↦ c • q.toFun x, fun _ hU hre him hne hmem hf ↦
    let ⟨_, hg, h₁⟩ := q.exists_contMDiffOn_eval hU hre him hne hmem
    ((contDiff_mul.of_le le_top).contMDiff.comp_contMDiffOn
      ((contMDiffOn_const (c := c)).prodMk_space hg)).congr fun y hy ↦ by
        dsimp only [Function.comp_apply]; rw [hf y hy, crQDPointwiseEval_smul_left, h₁ y hy]⟩
@[simp] theorem zero_toFun (x : M) : (0 : CRQuadraticDifferential I M V m).toFun x = 0 := rfl
@[simp] theorem add_toFun (q₁ q₂ : CRQuadraticDifferential I M V m) (x : M) :
    (q₁ + q₂).toFun x = q₁.toFun x + q₂.toFun x := rfl
@[simp] theorem neg_toFun (q : CRQuadraticDifferential I M V m) (x : M) :
    (-q).toFun x = -q.toFun x := rfl
@[simp] theorem sub_toFun (q₁ q₂ : CRQuadraticDifferential I M V m) (x : M) :
    (q₁ - q₂).toFun x = q₁.toFun x - q₂.toFun x := rfl
@[simp] theorem smul_toFun (c : ℂ) (q : CRQuadraticDifferential I M V m) (x : M) :
    (c • q).toFun x = c • q.toFun x := rfl
instance : AddCommGroup (CRQuadraticDifferential I M V m) where
  add_assoc _ _ _ := by ext x; simp [add_assoc]
  zero_add _ := by ext x; simp
  add_zero _ := by ext x; simp
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext x; simp
  add_comm _ _ := by ext x; simp [add_comm]
  sub_eq_add_neg _ _ := by ext x; simp [sub_eq_add_neg]
instance : Module ℂ (CRQuadraticDifferential I M V m) where
  one_smul _ := by ext x; simp
  mul_smul _ _ _ := by ext x; simp [mul_smul]
  smul_zero _ := by ext x; simp
  smul_add _ _ _ := by ext x; simp [smul_add]
  add_smul _ _ _ := by ext x; simp [add_smul]
  zero_smul _ := by ext x; simp

/-- Evaluation along a global `(1,0)` section `Z : ∀ y, V.dist y` is `C^m` on any open set `U`
where `Z` is `C^k` and nowhere zero. -/
theorem contMDiffOn_eval_local_frame (q : CRQuadraticDifferential I M V m) {U : Set M}
    (hU : IsOpen U) {Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y}
    (hZre : CMDiff[U] k (T% fun y ↦ realPart (TangentSpace I y) (Z y)))
    (hZim : CMDiff[U] k (T% fun y ↦ imaginaryPart (TangentSpace I y) (Z y)))
    (hZne : ∀ y ∈ U, Z y ≠ 0) (hZmem : ∀ y ∈ U, Z y ∈ V.dist y) {f : M → ℂ}
    (hf : ∀ (y : M) (hy : y ∈ U), f y = crQDPointwiseEval V y (q.toFun y) ⟨Z y, hZmem y hy⟩) :
    ContMDiffOn I 𝓘(ℝ, ℂ) m f U := q.contMDiffOn_eval' f hU hZre hZim hZne hZmem hf

/-- Frame-independence constructor (`ofLocal`): if `m ≤ k` and around every `x₀ : M` there is a
`C^k` local `(1,0)` frame `(U, Z)` along which `q` evaluates to a `C^m` function on `U`, then `q`
is `C^m` along **every** `C^k` local frame. -/
def ofLocal (hmk : m ≤ k)
    (q : ∀ x : M, lambda10Fiber (V.dist x) ⊗[ℂ] lambda10Fiber (V.dist x))
    (hloc : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y,
        CMDiff[U] k (T% fun y ↦ realPart (TangentSpace I y) (Z y)) ∧
        CMDiff[U] k (T% fun y ↦ imaginaryPart (TangentSpace I y) (Z y)) ∧
        (∀ y ∈ U, Z y ≠ 0) ∧ ∃ (hZ : ∀ y ∈ U, Z y ∈ V.dist y) (g : M → ℂ),
          ContMDiffOn I 𝓘(ℝ, ℂ) m g U ∧
          ∀ (y : M) (hy : y ∈ U), g y = crQDPointwiseEval V y (q y) ⟨Z y, hZ y hy⟩) :
    CRQuadraticDifferential I M V m where
  toFun := q
  contMDiffOn_eval' {U Z} f hU hZre hZim hZne hZmem hf x₀ hx₀ := by
    obtain ⟨U₁, hU₁, hx₀₁, Z₁, hZ₁re, hZ₁im, hZ₁ne, hZ₁mem, g, hg, hgeq⟩ := hloc x₀
    obtain ⟨r, hr, hratio⟩ := contMDiffOn_frame_ratio hU₁ hU hZ₁re hZ₁im hZre hZim V
      hZ₁ne hZ₁mem hZmem
    have hprod : ContMDiffOn I 𝓘(ℝ, ℂ) m (fun y ↦ r y ^ 2 * g y) (U₁ ∩ U) :=
      ((contDiff_mul.of_le le_top).contMDiff.comp_contMDiffOn
        (((contDiff_mul.of_le le_top).contMDiff.comp_contMDiffOn
          ((hr.of_le hmk).prodMk_space (hr.of_le hmk))).prodMk_space
          (hg.mono inter_subset_left))).congr fun y _ ↦ by dsimp only [Function.comp_apply]; ring
    exact ((hprod.contMDiffAt ((hU₁.inter hU).mem_nhds ⟨hx₀₁, hx₀⟩)).congr_of_eventuallyEq
      (eventually_of_mem ((hU₁.inter hU).mem_nhds ⟨hx₀₁, hx₀⟩) fun y ⟨hy₁, hy₂⟩ ↦ by
        rw [hf y hy₂, show (⟨Z y, hZmem y hy₂⟩ : V.dist y) = r y • ⟨Z₁ y, hZ₁mem y hy₁⟩ from
          Subtype.ext (hratio y ⟨hy₁, hy₂⟩), crQDPointwiseEval_smul, ← hgeq y hy₁]
        )).contMDiffWithinAt

end CRQuadraticDifferential
/-! #### Canonical Heisenberg `(1,0)` Form `dz` and Quadratic Differentials `[q dz²]_ω` -/
/-- Canonical `(1,0)`-covector `w ↦ (w · zCoord)(p)` in `B^{1,0}_p` on `CRHeisenberg 1`. -/
def heisenbergDZForm (p : CRHeisenberg 1) :
    b10Submodule (CRHeisenberg.standardCRStructure.dist p) :=
  ⟨{ toFun := fun w ↦ complexDirDeriv (𝓡 3) w CRHeisenberg.zCoord
     map_add' := fun _ _ ↦ complexDirDeriv_add_left (𝓡 3) _ _ CRHeisenberg.zCoord
     map_smul' := fun _ _ ↦ complexDirDeriv_smul_left (𝓡 3) _ _ CRHeisenberg.zCoord },
    mem_b10Submodule_iff.mpr fun w hw ↦ by
      have hw' : w ∈ CRHeisenberg.standardCRStructure.conjDist p :=
        (CRStructure.conjDist_def CRHeisenberg.standardCRStructure p).symm ▸ hw
      rw [CRHeisenberg.standardCRStructure_conjDist, Submodule.mem_span_singleton] at hw'
      obtain ⟨c, rfl⟩ := hw'
      rw [LinearMap.coe_mk, AddHom.coe_mk, complexDirDeriv_smul_left (𝓡 3),
        CRHeisenberg.complexDirDeriv_tmulConj_standardCRGenerator
          ((CRHeisenberg.contMDiff_zCoord (k := 1)).mdifferentiable one_ne_zero p),
        CRHeisenberg.crZBar1_zCoord, mul_zero]⟩
/-- Pointwise application of `heisenbergDZForm p` as `complexDirDeriv`. -/
theorem heisenbergDZForm_apply (p : CRHeisenberg 1) (w : ℂ ⊗[ℝ] TangentSpace (𝓡 3) p) :
    (heisenbergDZForm p).1 w = complexDirDeriv (𝓡 3) w CRHeisenberg.zCoord := rfl
/-- Quotient class `[dz]_ω ∈ Λ^{1,0}_p` of `heisenbergDZForm p`. -/
def heisenbergDZClass (p : CRHeisenberg 1) :
    lambda10Fiber (CRHeisenberg.standardCRStructure.dist p) :=
  Submodule.Quotient.mk (heisenbergDZForm p)
/-- Membership of `CRHeisenberg.standardCRGenerator p` in `standardCRStructure.dist p`. -/
theorem standardCRGenerator_mem_standardCRStructure (p : CRHeisenberg 1) :
    CRHeisenberg.standardCRGenerator p ∈ CRHeisenberg.standardCRStructure.dist p := by
  rw [CRHeisenberg.standardCRStructure_dist]; exact Submodule.mem_span_singleton_self _
/-- Canonical duality pairing `([dz]_ω)(Z_p) = 1` on `CRHeisenberg 1`. -/
@[simp] theorem lambda10FiberEquivDual_heisenbergDZClass (p : CRHeisenberg 1) :
    lambda10FiberEquivDual (CRHeisenberg.standardCRStructure.disjoint_conj p)
      (heisenbergDZClass p) ⟨CRHeisenberg.standardCRGenerator p,
        standardCRGenerator_mem_standardCRStructure p⟩ = 1 := by
  rw [heisenbergDZClass, lambda10FiberEquivDual_apply_mk, LinearMap.comp_apply,
    Submodule.coe_subtype, heisenbergDZForm_apply,
    CRHeisenberg.complexDirDeriv_standardCRGenerator
      ((CRHeisenberg.contMDiff_zCoord (k := 1)).mdifferentiable one_ne_zero p),
    CRHeisenberg.crZ1_zCoord]
/-- Pointwise section `p ↦ q(p) ([dz]_ω ⊗ [dz]_ω)` associated to `q : CRHeisenberg 1 → ℂ`. -/
def heisenbergQDSection (q : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) :
    lambda10Fiber (CRHeisenberg.standardCRStructure.dist p) ⊗[ℂ]
      lambda10Fiber (CRHeisenberg.standardCRStructure.dist p) :=
  q p • (heisenbergDZClass p ⊗ₜ[ℂ] heisenbergDZClass p)
/-- Definitional unfolding of `heisenbergQDSection`. -/
theorem heisenbergQDSection_def (q : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) :
    heisenbergQDSection q p = q p • (heisenbergDZClass p ⊗ₜ[ℂ] heisenbergDZClass p) := rfl
@[simp] theorem crQDPointwiseEval_heisenbergQDSection (q : CRHeisenberg 1 → ℂ)
    (p : CRHeisenberg 1) :
    crQDPointwiseEval CRHeisenberg.standardCRStructure p (heisenbergQDSection q p)
      ⟨CRHeisenberg.standardCRGenerator p, standardCRGenerator_mem_standardCRStructure p⟩ =
      q p := by simp [heisenbergQDSection]
private lemma heisenberg_contMDiff_of_euclid
    {V : Π p : CRHeisenberg 1, TangentSpace (𝓡 3) p} {W : Euclid3 → Euclid3} (hW : ContDiff ℝ ω W)
    (hV : ∀ p, CRHeisenberg.tangentEquivEuclid p (V p) = W (CRHeisenberg.euclidCoords 1 p))
    (k : ℕ∞ω) : ContMDiff (𝓡 3) (𝓡 3).tangent k (T% V) := by
  have hinv (p : CRHeisenberg 1) :
      (mfderiv (𝓡 3) (𝓡 3) (CRHeisenberg.euclidCoords 1) p).IsInvertible := by
    rw [show (CRHeisenberg.euclidCoords 1 : CRHeisenberg 1 → Euclid3) = extChartAt (𝓡 3) p from
      funext fun _ ↦ by simp [extChartAt]]
    exact isInvertible_mfderiv_extChartAt (mem_extChartAt_source p)
  let VP := VectorField.mpullback (𝓡 3) (𝓡 3) (CRHeisenberg.euclidCoords 1)
    (W : Π u, TangentSpace (𝓡 3) u)
  have heq (p : CRHeisenberg 1) : V p = VP p := by
    have hmfd : mfderiv (𝓡 3) (𝓡 3) (CRHeisenberg.euclidCoords 1) p (V p) =
        W (CRHeisenberg.euclidCoords 1 p) :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (CRHeisenberg.euclidCoords 1 p)).injective <| by
        rw [NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply,
          CRHeisenberg.mvfderiv_euclidCoords_one, hV]; rfl
    rw [show VP p = _ from VectorField.mpullback_apply, ← hmfd, (hinv p).inverse_apply_self]
  rw [show (T% V) = (T% VP) from funext fun p ↦ congrArg (TotalSpace.mk' Euclid3 p) (heq p)]
  exact ((contMDiff_vectorSpace_iff_contDiff.mpr hW).mpullback_vectorField
    (CRHeisenberg.contMDiff_euclidCoords 1 ω) hinv (by simp)).of_le le_top
/-- Global `C^k` regularity of `realPart` of `CRHeisenberg.standardCRGenerator`. -/
theorem contMDiff_realPart_standardCRGenerator_univ (k : ℕ∞ω) :
    ContMDiff (𝓡 3) (𝓡 3).tangent k (T% fun p : CRHeisenberg 1 ↦
      realPart (TangentSpace (𝓡 3) p) (CRHeisenberg.standardCRGenerator p)) :=
  heisenberg_contMDiff_of_euclid (((contDiff_const (c := EuclideanSpace.single (0 : Fin 3) 1)).add
    (((contDiff_const (c := (2 : ℝ))).mul (EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ).contDiff).smul
      (contDiff_const (c := EuclideanSpace.single (2 : Fin 3) 1)))).const_smul (2⁻¹ : ℝ))
    (fun p ↦ by simp) k
/-- Global `C^k` regularity of `imaginaryPart` of `CRHeisenberg.standardCRGenerator`. -/
theorem contMDiff_imaginaryPart_standardCRGenerator_univ (k : ℕ∞ω) :
    ContMDiff (𝓡 3) (𝓡 3).tangent k (T% fun p : CRHeisenberg 1 ↦
      imaginaryPart (TangentSpace (𝓡 3) p) (CRHeisenberg.standardCRGenerator p)) :=
  heisenberg_contMDiff_of_euclid (((contDiff_const (c := EuclideanSpace.single (1 : Fin 3) 1)).sub
    (((contDiff_const (c := (2 : ℝ))).mul (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ).contDiff).smul
      (contDiff_const (c := EuclideanSpace.single (2 : Fin 3) 1)))).const_smul (-(2⁻¹ : ℝ)))
    (fun p ↦ by simp) k
/-- Bundled `C^m` Heisenberg quadratic differential `[q dz²]_ω` for globally `C^m` `q`. -/
def heisenbergQD {m : ℕ∞ω} (hm : m ≤ ω) {q : CRHeisenberg 1 → ℂ}
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) m q) :
    CRQuadraticDifferential (𝓡 3) (CRHeisenberg 1) CRHeisenberg.standardCRStructure m :=
  CRQuadraticDifferential.ofLocal hm (heisenbergQDSection q) fun p₀ ↦
    ⟨Set.univ, isOpen_univ, Set.mem_univ p₀, CRHeisenberg.standardCRGenerator,
      (contMDiff_realPart_standardCRGenerator_univ ω).contMDiffOn,
      (contMDiff_imaginaryPart_standardCRGenerator_univ ω).contMDiffOn,
      fun y _ ↦ CRHeisenberg.standardCRGenerator_ne_zero y,
      fun y _ ↦ standardCRGenerator_mem_standardCRStructure y, q, hq.contMDiffOn,
      fun y _ ↦ (crQDPointwiseEval_heisenbergQDSection q y).symm⟩
@[simp] theorem heisenbergQD_toFun {m : ℕ∞ω} (hm : m ≤ ω) {q : CRHeisenberg 1 → ℂ}
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) m q) (p : CRHeisenberg 1) :
    (heisenbergQD hm hq).toFun p = heisenbergQDSection q p := rfl
/-- On any open `U ⊆ CRHeisenberg 1`, evaluating a `C^m` CR quadratic differential on
`standardCRGenerator` yields a `C^m` complex function on `U`. -/
theorem contMDiffOn_eval_standardCRGenerator {m : ℕ∞ω}
    (q : CRQuadraticDifferential (𝓡 3) (CRHeisenberg 1) CRHeisenberg.standardCRStructure m)
    {U : Set (CRHeisenberg 1)} (hU : IsOpen U) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) m
      (fun p ↦ crQDPointwiseEval CRHeisenberg.standardCRStructure p (q.toFun p)
        ⟨CRHeisenberg.standardCRGenerator p, standardCRGenerator_mem_standardCRStructure p⟩) U :=
  q.contMDiffOn_eval_local_frame hU (contMDiff_realPart_standardCRGenerator_univ ω).contMDiffOn
    (contMDiff_imaginaryPart_standardCRGenerator_univ ω).contMDiffOn
    (fun p _ ↦ CRHeisenberg.standardCRGenerator_ne_zero p)
    (fun p _ ↦ standardCRGenerator_mem_standardCRStructure p) (fun _ _ ↦ rfl)
end IntrinsicCRQD
/-! ### 3. Intrinsic Trajectories, `q`-Length, `q`-Volume, and Equivalences -/
section IntrinsicTrajectoryAndVolume

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {k m : ℕ∞ω}

/-- Canonical CR tangent lift of a horizontal vector `v ∈ V.realDistribution x` to `V.dist x`,
given by the inverse of `z ↦ 2 • realPart z`. -/
def crTangentLift {I : ModelWithCorners ℝ E H} [IsManifold I 1 M] (V : CRStructure I M k 1)
    {x : M} (v : TangentSpace I x) (hv : v ∈ V.realDistribution x) : V.dist x :=
  let z := (twoRealPartLinearEquiv (V.disjoint_conj x)).symm
    ⟨v, (CRStructure.realDistribution_def V x).symm ▸ hv⟩
  ⟨z.1, z.2⟩

@[simp] theorem two_smul_realPart_crTangentLift {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
    (V : CRStructure I M k 1) {x : M} (v : TangentSpace I x) (hv : v ∈ V.realDistribution x) :
    (2 : ℝ) • realPart (TangentSpace I x) (crTangentLift V v hv).1 = v := by simp [crTangentLift]
/-- Characterization of `crTangentLift V v hv`: unique `z ∈ V.dist x` with
`2 • realPart z = v`. -/
theorem crTangentLift_eq_iff {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
    (V : CRStructure I M k 1) {x : M} {v : TangentSpace I x} (hv : v ∈ V.realDistribution x)
    (z : V.dist x) :
    crTangentLift V v hv = z ↔ (2 : ℝ) • realPart (TangentSpace I x) z.1 = v := by
  refine ⟨fun h ↦ h ▸ two_smul_realPart_crTangentLift V v hv, fun h ↦ ?_⟩
  have h1 : (twoRealPartLinearEquiv (V.disjoint_conj x)).symm
      ⟨v, (CRStructure.realDistribution_def V x).symm ▸ hv⟩ = ⟨z.1, z.2⟩ :=
    (twoRealPartLinearEquiv (V.disjoint_conj x)).injective
      (Subtype.ext (by simpa [CRStructure.realDistribution_def] using h.symm))
  exact Subtype.ext (congrArg Subtype.val h1)
/-- A `C^1` Legendrian curve `γ` on `s ⊆ ℝ` is a **horizontal trajectory** of `q` if
`q(γ'(t))` is real and strictly positive for all `t ∈ s`. -/
def IsCRHorizontalTrajectoryOn (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    (V : CRStructure I M k 1) (q : CRQuadraticDifferential I M V m)
    (s : Set ℝ) (γ : ℝ → M) : Prop :=
  ∃ hγ : IsLegendrianCurveOn I V s γ, ∀ (t : ℝ) (ht : t ∈ s),
    (crQDPointwiseEval V (γ t) (q.toFun (γ t)) (crTangentLift V
      (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) ((isLegendrianCurveOn_iff.mp hγ).2 t ht))).im = 0 ∧
    0 < (crQDPointwiseEval V (γ t) (q.toFun (γ t)) (crTangentLift V
      (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) ((isLegendrianCurveOn_iff.mp hγ).2 t ht))).re
theorem isCRHorizontalTrajectoryOn_def {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
    (V : CRStructure I M k 1) (q : CRQuadraticDifferential I M V m) (s : Set ℝ) (γ : ℝ → M) :
    IsCRHorizontalTrajectoryOn I V q s γ ↔
      ∃ hγ : IsLegendrianCurveOn I V s γ, ∀ (t : ℝ) (ht : t ∈ s),
        (crQDPointwiseEval V (γ t) (q.toFun (γ t)) (crTangentLift V
          (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) ((isLegendrianCurveOn_iff.mp hγ).2 t ht))).im = 0 ∧
        0 < (crQDPointwiseEval V (γ t) (q.toFun (γ t)) (crTangentLift V
          (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) ((isLegendrianCurveOn_iff.mp hγ).2 t ht))).re :=
  Iff.rfl
/-- A `C^1` Legendrian curve `γ` on `s ⊆ ℝ` is a **vertical trajectory** of `q` if
`q(γ'(t))` is real and strictly negative for all `t ∈ s`. -/
def IsCRVerticalTrajectoryOn (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    (V : CRStructure I M k 1) (q : CRQuadraticDifferential I M V m)
    (s : Set ℝ) (γ : ℝ → M) : Prop :=
  ∃ hγ : IsLegendrianCurveOn I V s γ, ∀ (t : ℝ) (ht : t ∈ s),
    (crQDPointwiseEval V (γ t) (q.toFun (γ t)) (crTangentLift V
      (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) ((isLegendrianCurveOn_iff.mp hγ).2 t ht))).im = 0 ∧
    (crQDPointwiseEval V (γ t) (q.toFun (γ t)) (crTangentLift V
      (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) ((isLegendrianCurveOn_iff.mp hγ).2 t ht))).re < 0
@[simp] theorem isCRVerticalTrajectoryOn_iff_neg {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
    (V : CRStructure I M k 1) (q : CRQuadraticDifferential I M V m) (s : Set ℝ) (γ : ℝ → M) :
    IsCRVerticalTrajectoryOn I V q s γ ↔ IsCRHorizontalTrajectoryOn I V (-q) s γ := by
  simp [IsCRVerticalTrajectoryOn, IsCRHorizontalTrajectoryOn]
/-- Intrinsic **`q`-length** `l_q(γ) = ∫_s √|q(γ'(t))| dt` along a curve. -/
def crQLength (I : ModelWithCorners ℝ E H) [IsManifold I 1 M] (V : CRStructure I M k 1)
    (q : CRQuadraticDifferential I M V m) (s : Set ℝ) (γ : ℝ → M) : ℝ≥0∞ := by
  classical
  exact ∫⁻ t in s, if ht : mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) ∈ V.realDistribution (γ t) then
    ENNReal.ofReal √‖crQDPointwiseEval V (γ t) (q.toFun (γ t))
      (crTangentLift V (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) ht)‖ else 0
@[simp] theorem crQLength_zero {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
    (V : CRStructure I M k 1) (s : Set ℝ) (γ : ℝ → M) :
    crQLength I V (0 : CRQuadraticDifferential I M V m) s γ = 0 := by classical simp [crQLength]
@[simp] theorem crQLength_neg {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
    (V : CRStructure I M k 1) (q : CRQuadraticDifferential I M V m) (s : Set ℝ) (γ : ℝ → M) :
    crQLength I V (-q) s γ = crQLength I V q s γ := by classical simp [crQLength]

/-- Pointwise intrinsic `q`-volume 3-form at `x` expressed using a local contact 1-form `α` and a
nonzero `(1, 0)` vector `z ∈ V.dist x`. -/
def crQVolumeFormAt {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
    (V : CRStructure I M k 1) (x : M)
    (q_x : lambda10Fiber (V.dist x) ⊗[ℂ] lambda10Fiber (V.dist x))
    (α : RoughForm I M ℝ 1) (z : V.dist x) : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ :=
  ((4 : ℝ)⁻¹ * ‖crQDPointwiseEval V x q_x z‖ ^ 2 /
    (mextDeriv α x ![realPart (TangentSpace I x) z.1,
      imaginaryPart (TangentSpace I x) z.1]) ^ 2) •
    ((TauCeti.RoughForm.wedge α (mextDeriv α)) x)

private lemma alt_pair_complex_smul {E₀ : Type*} [AddCommGroup E₀] [Module ℝ E₀]
    [TopologicalSpace E₀] (β : E₀ [⋀^Fin 2]→L[ℝ] ℝ) (u v : E₀) (c : ℂ) :
    β ![c.re • u - c.im • v, c.im • u + c.re • v] = ‖c‖ ^ 2 * β ![u, v] := by
  have hsw (a b : E₀) : β ![a, b] = -β ![b, a] := by
    have hs := β.map_swap ![b, a] (by decide : (0 : Fin 2) ≠ 1)
    rwa [show (![b, a] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![a, b] by
      ext i; fin_cases i <;> rfl] at hs
  have aL (a b w : E₀) : β ![a + b, w] = β ![a, w] + β ![b, w] :=
    β.toAlternatingMap.map_vecCons_add ![w] a b
  have sL (r : ℝ) (a w : E₀) : β ![r • a, w] = r * β ![a, w] :=
    β.toAlternatingMap.map_vecCons_smul ![w] r a
  have aR (w a b : E₀) : β ![w, a + b] = β ![w, a] + β ![w, b] := by
    rw [hsw, aL, hsw a, hsw b]; ring
  have sR (w : E₀) (r : ℝ) (a : E₀) : β ![w, r • a] = r * β ![w, a] := by
    rw [hsw, sL, hsw a]; ring
  have huu := β.map_eq_zero_of_eq (i := 0) (j := 1) ![u, u] rfl (by decide)
  have hvv := β.map_eq_zero_of_eq (i := 0) (j := 1) ![v, v] rfl (by decide)
  rw [sub_eq_add_neg, ← neg_smul, aL, sL, sL, aR, aR, sR, sR, sR, sR, huu, hvv, hsw v u,
    Complex.sq_norm, Complex.normSq_apply]; ring

private lemma crQVolumeFormAt_smul {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
    (V : CRStructure I M k 1) (x : M)
    (q_x : lambda10Fiber (V.dist x) ⊗[ℂ] lambda10Fiber (V.dist x))
    (α : RoughForm I M ℝ 1) (c : ℂ) (hc : c ≠ 0) (z : V.dist x) :
    crQVolumeFormAt V x q_x α (c • z) = crQVolumeFormAt V x q_x α z := by
  dsimp only [crQVolumeFormAt]; congr 1
  rw [crQDPointwiseEval_smul, norm_mul, norm_pow, mul_pow, ← pow_mul,
    show realPart (TangentSpace I x) (c • z).1 =
      c.re • realPart (TangentSpace I x) z.1 - c.im • imaginaryPart (TangentSpace I x) z.1 from
      TauCeti.realPart_smul _ _ _,
    show imaginaryPart (TangentSpace I x) (c • z).1 =
      c.im • realPart (TangentSpace I x) z.1 + c.re • imaginaryPart (TangentSpace I x) z.1 from
      by rw [Submodule.coe_smul, TauCeti.imaginaryPart_smul, add_comm],
    alt_pair_complex_smul (mextDeriv α x) _ _ c, mul_pow, ← pow_mul]
  have := pow_ne_zero 4 (norm_ne_zero_iff.mpr hc)
  by_cases hd : mextDeriv α x
      ![realPart (TangentSpace I x) z.1, imaginaryPart (TangentSpace I x) z.1] = 0
  · simp [hd]
  · have := pow_ne_zero 2 hd; field_simp

private lemma wedge_mextDeriv_fun_smul {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
    {α β : RoughForm I M ℝ 1} {f : M → ℝ} {x : M}
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hβ : ∀ᶠ y in 𝓝 x, β y = f y • α y) :
    (TauCeti.RoughForm.wedge β (mextDeriv β)) x =
      (f x ^ 2) • ((TauCeti.RoughForm.wedge α (mextDeriv α)) x) := by
  ext v; let df := mextDeriv (TauCeti.RoughForm.ofFunction I f)
  have hα2 : TauCeti.RoughForm.wedge α α = 0 := by
    ext y w; rw [show w = ![w 0, w 1] by ext i; fin_cases i <;> rfl,
      TauCeti.RoughForm.wedge_apply_one_one]; simp; ring
  have hvan : TauCeti.RoughForm.wedge α (df.wedge α) x v = 0 := by
    rw [TauCeti.RoughForm.wedge_comm, TauCeti.RoughForm.wedge_assoc, hα2,
      TauCeti.RoughForm.wedge_zero_right]; simp
  have hdβ := TauCeti.mextDeriv_congr_of_eventuallyEq hβ
  rw [TauCeti.RoughForm.wedge_apply, ContinuousAlternatingMap.smul_apply,
    TauCeti.RoughForm.wedge_apply, smul_eq_mul]
  have hterm (σ : Equiv.Perm (Fin (1 + 2))) :
      Equiv.Perm.sign σ • (β x (fun i ↦ v (σ (Fin.castAdd 2 i))) *
        mextDeriv β x (fun j ↦ v (σ (Fin.natAdd 1 j)))) =
      f x * (Equiv.Perm.sign σ • (α x (fun i ↦ v (σ (Fin.castAdd 2 i))) *
        (df.wedge α) x (fun j ↦ v (σ (Fin.natAdd 1 j))))) +
      f x ^ 2 * (Equiv.Perm.sign σ • (α x (fun i ↦ v (σ (Fin.castAdd 2 i))) *
        mextDeriv α x (fun j ↦ v (σ (Fin.natAdd 1 j))))) := by
    rw [hdβ, TauCeti.mextDeriv_fun_smul hf hα, hβ.self_of_nhds,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      show (fun j : Fin 2 ↦ v (σ (Fin.natAdd 1 j))) ∘ Fin.cast (by omega) =
        fun j : Fin (0 + 1 + 1) ↦ v (σ (Fin.natAdd 1 j)) from
          funext fun j ↦ congrArg (fun k ↦ v (σ (Fin.natAdd 1 k))) (Fin.ext rfl)]
    simp only [Units.smul_def, zsmul_eq_mul]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hS := congrArg (fun r ↦ f x * r)
    ((TauCeti.RoughForm.wedge_apply α (df.wedge α) x v).symm.trans hvan)
  simp only [smul_eq_mul, Nat.factorial] at hS ⊢; linear_combination hS

private lemma crQVolumeFormAt_congr_form {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
    (V : CRStructure I M k 1) {x : M}
    (q_x : lambda10Fiber (V.dist x) ⊗[ℂ] lambda10Fiber (V.dist x))
    {α β : RoughForm I M ℝ 1} {f : M → ℝ}
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hf0 : f x ≠ 0)
    (hβ : ∀ᶠ y in 𝓝 x, β y = f y • α y) (hker : α.ker x = V.realDistribution x) (z : V.dist x) :
    crQVolumeFormAt V x q_x β z = crQVolumeFormAt V x q_x α z := by
  dsimp only [crQVolumeFormAt]
  have hmem0 {w : TangentSpace I x}
      (hw : w ∈ realDistributionSubmodule (V.dist x)) : α x ![w] = 0 :=
    RoughForm.mem_ker.mp (hker ▸ (CRStructure.realDistribution_def V x).symm ▸ hw)
  have hdβ : mextDeriv β x ![realPart (TangentSpace I x) z.1,
      imaginaryPart (TangentSpace I x) z.1] = f x * mextDeriv α x
        ![realPart (TangentSpace I x) z.1, imaginaryPart (TangentSpace I x) z.1] := by
    rw [TauCeti.mextDeriv_congr_of_eventuallyEq hβ, TauCeti.mextDeriv_fun_smul_apply hf hα,
      hmem0 (realPart_mem_realDistributionSubmodule z.2),
      hmem0 (imaginaryPart_mem_realDistributionSubmodule z.2)]; ring
  rw [hdβ, wedge_mextDeriv_fun_smul hα hf hβ, smul_smul, mul_pow]; congr 1
  by_cases hd0 : mextDeriv α x
      ![realPart (TangentSpace I x) z.1, imaginaryPart (TangentSpace I x) z.1] = 0
  · simp [hd0]
  · have := pow_ne_zero 2 hf0; have := pow_ne_zero 2 hd0; field_simp

private lemma exists_local_proportional_of_ker_eq {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
    {α β : RoughForm I M ℝ 1} {x : M}
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x)
    (hβ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (β y)) x)
    (hα0 : α x ≠ 0) (hβ0 : β x ≠ 0) (hker : ∀ᶠ y in 𝓝 x, α.ker y = β.ker y) :
    ∃ f : M → ℝ, MDifferentiableAt I 𝓘(ℝ, ℝ) f x ∧ f x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, β y = f y • α y := by
  obtain ⟨v₀, hv₀⟩ := RoughForm.exists_apply_ne_zero hα0
  let eT := trivializationAt E (TangentSpace I) x
  let eA := trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ) (fun y ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ) x
  have hxe : x ∈ eT.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let w₀ := (eT ⟨x, v₀⟩).2
  let evalW₀ : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    { toFun := fun A ↦ A ![w₀], map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_eval_const _ }
  have hcoord (γ : RoughForm I M ℝ 1) (y : M) :
      evalW₀ (eA ⟨y, γ y⟩).2 = γ y ![eT.symmL ℝ y w₀] := by
    dsimp only [evalW₀, eA]; rw [ContinuousLinearMap.coe_mk',
      FiberBundle.trivializationAt_continuousAlternatingMap_apply]
    simp only [ContinuousAlternatingMap.inCoordinates,
      Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.continuousLinearMapAt_trivialization]
    exact congrArg (γ y) (by ext i; fin_cases i; rfl)
  let a (y : M) := evalW₀ (eA ⟨y, α y⟩).2; let b (y : M) := evalW₀ (eA ⟨y, β y⟩).2
  have hax : a x ≠ 0 := by
    dsimp only [a]; rwa [hcoord α x, Trivialization.symmL_apply _ hxe, eT.symm_apply_apply_mk hxe]
  have ha_d := evalW₀.mdifferentiableAt.comp x ((mdifferentiableAt_section I α).mp hα)
  have hb_d := evalW₀.mdifferentiableAt.comp x ((mdifferentiableAt_section I β).mp hβ)
  have heq : ∀ᶠ y in 𝓝 x, β y = (b y / a y) • α y := by
    filter_upwards [hker, ha_d.continuousAt.eventually_ne hax] with y hyker hay
    have ha_y : α y ![eT.symmL ℝ y w₀] ≠ 0 := by rwa [← hcoord α y]
    ext u; rw [show u = ![u 0] by ext i; fin_cases i; rfl,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    let r : ℝ := α y ![u 0] / α y ![eT.symmL ℝ y w₀]
    have hadd (γ : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ) (c d : TangentSpace I y) :
        γ ![c + d] = γ ![c] + γ ![d] := γ.toAlternatingMap.map_vecCons_add ![] c d
    have hsmul (γ : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ) (s : ℝ) (c : TangentSpace I y) :
        γ ![s • c] = s * γ ![c] := γ.toAlternatingMap.map_vecCons_smul ![] s c
    have h0 := RoughForm.mem_ker.mp <| (hyker ▸ by
      rw [RoughForm.mem_ker, sub_eq_add_neg, ← neg_smul, hadd, hsmul]
      dsimp only [r]; field_simp [ha_y]; ring : u 0 - r • eT.symmL ℝ y w₀ ∈ β.ker y)
    rw [sub_eq_add_neg, ← neg_smul, hadd, hsmul] at h0
    have hbu : β y ![u 0] = r * β y ![eT.symmL ℝ y w₀] := by linarith
    rw [hbu, ← hcoord β y, show r = α y ![u 0] / a y from by dsimp only [r, a]; rw [hcoord α y]]
    ring
  exact ⟨fun y ↦ b y / a y, hb_d.div ha_d hax, fun h0 ↦ hβ0 <| by
    have := heq.self_of_nhds; dsimp only at h0; rwa [h0, zero_smul] at this, heq⟩

/-- Existence of a local differentiable contact 1-form defining `V.realDistribution` and a
nonzero `(1,0)` vector at `x` on a 3D strictly pseudoconvex CR manifold. -/
lemma exists_local_contactForm_and_frame
    {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [IsManifold I 2 M]
    (V : CRStructure I M k 1) (hk : 1 ≤ k) (hV : V.IsStrictlyPseudoconvex) (x : M) :
    ∃ (α : RoughForm I M ℝ 1) (z : V.dist x),
      MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x ∧
      (∀ᶠ y in 𝓝 x, α.ker y = V.realDistribution y) ∧ IsContactFormAt α x ∧ z ≠ 0 := by
  have hsp := (CRStructure.isStrictlyPseudoconvex_iff.mp hV).2
  have hcd1 : TauCeti.IsContactDistribution I 1 V.realDistribution :=
    ⟨hsp.isContMDiffDistribution.of_le hk, hsp.ne_top, hsp.bijective_distributionLeviForm⟩
  have : IsManifold I (1 + 1 : ℕ∞ω) M := inferInstanceAs (IsManifold I 2 M)
  obtain ⟨U₁, hU₁, hxU₁, α, hα, hα_prop⟩ := hcd1.exists_isContactFormAt le_rfl x
  obtain ⟨U₂, _, hxU₂, Z, _, _, hZli, hZspan⟩ := V.exists_local_frame x
  exact ⟨α, ⟨Z 0 x, hZspan x hxU₂ ▸ Submodule.subset_span ⟨0, rfl⟩⟩,
    ((hα x hxU₁).contMDiffAt (hU₁.mem_nhds hxU₁)).mdifferentiableAt one_ne_zero,
    eventually_of_mem (hU₁.mem_nhds hxU₁) fun y hy ↦ (hα_prop y hy).1, (hα_prop x hxU₁).2,
    fun h0 ↦ (linearIndependent_unique_iff.mp (hZli x hxU₂)) (congrArg Subtype.val h0)⟩

/-- Intrinsic **`q`-volume 3-form** on a 3D strictly pseudoconvex CR manifold. -/
def crQVolumeForm [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H) [IsManifold I 2 M]
    (V : CRStructure I M k 1) (hk : 1 ≤ k) (hV : V.IsStrictlyPseudoconvex)
    (q : CRQuadraticDifferential I M V m) : RoughForm I M ℝ 3 := fun x ↦
  let h := exists_local_contactForm_and_frame V hk hV x
  crQVolumeFormAt V x (q.toFun x) h.choose h.choose_spec.choose

/-- Characterization of `crQVolumeForm` via any local differentiable contact 1-form defining
`V.realDistribution` and any nonzero `(1,0)` vector in `V.dist x`. -/
theorem crQVolumeForm_eq_of_local [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H)
    [IsManifold I 2 M] (V : CRStructure I M k 1) (hk : 1 ≤ k) (hV : V.IsStrictlyPseudoconvex)
    (q : CRQuadraticDifferential I M V m) {x : M} {β : RoughForm I M ℝ 1}
    (hβ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (β y)) x)
    (hker : ∀ᶠ y in 𝓝 x, β.ker y = V.realDistribution y) (hβ_c : IsContactFormAt β x)
    {z' : V.dist x} (hz' : z' ≠ 0) :
    crQVolumeForm I V hk hV q x = crQVolumeFormAt V x (q.toFun x) β z' := by
  let h := exists_local_contactForm_and_frame V hk hV x
  let α := h.choose; let z := h.choose_spec.choose
  obtain ⟨hα_md, hα_ker, hα_c, hz⟩ := h.choose_spec.choose_spec
  have hspan : Submodule.span ℂ {z} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hz, V.finrank_eq x])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top : z' ∈ _)
  have hc0 : c ≠ 0 := fun h0 ↦ hz' (by rw [← hc, h0, zero_smul])
  obtain ⟨f, hf_md, hf0, hβ_eq⟩ := exists_local_proportional_of_ker_eq hα_md hβ hα_c.ne_zero
    hβ_c.ne_zero (by filter_upwards [hα_ker, hker] with y hy1 hy2; rw [hy1, hy2])
  calc crQVolumeForm I V hk hV q x = crQVolumeFormAt V x (q.toFun x) α z := rfl
    _ = crQVolumeFormAt V x (q.toFun x) α z' := by
        rw [← hc, crQVolumeFormAt_smul V x (q.toFun x) α c hc0 z]
    _ = crQVolumeFormAt V x (q.toFun x) β z' :=
        (crQVolumeFormAt_congr_form V (q.toFun x) hα_md hf_md hf0 hβ_eq
          hα_ker.self_of_nhds z').symm

/-- Every Heisenberg group `CRHeisenberg n` is a Lindelöf space. -/
theorem lindelofSpace_crHeisenberg (n : ℕ) : LindelofSpace (CRHeisenberg n) :=
  let _ := HomogeneousGroup.secondCountableTopology (CRHeisenberg n); inferInstance

/-- Intrinsic **`q`-volume measure** on a 3D strictly pseudoconvex CR manifold. -/
def crQVolumeMeasure [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H) [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] (V : CRStructure I M k 1)
    (hk : 1 ≤ k) (hV : V.IsStrictlyPseudoconvex) (q : CRQuadraticDifferential I M V m) :
    Measure M :=
  have : Fact (Module.finrank ℝ E = 3) :=
    ⟨by simpa using (CRStructure.isStrictlyPseudoconvex_iff.mp hV).1⟩
  (crQVolumeForm I V hk hV q).measure

/-- Intrinsic **`q`-volume** `Vol_q(Ω)` of a subset `Ω ⊆ M`. -/
def crQVolume [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H) [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] (V : CRStructure I M k 1)
    (hk : 1 ≤ k) (hV : V.IsStrictlyPseudoconvex) (q : CRQuadraticDifferential I M V m)
    (Ω : Set M) : ℝ≥0∞ :=
  crQVolumeMeasure I V hk hV q Ω

theorem crQVolume_def [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H) [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] (V : CRStructure I M k 1)
    (hk : 1 ≤ k) (hV : V.IsStrictlyPseudoconvex) (q : CRQuadraticDifferential I M V m)
    (Ω : Set M) : crQVolume I V hk hV q Ω = crQVolumeMeasure I V hk hV q Ω := rfl

@[simp] theorem crQVolume_zero [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H)
    [IsManifold I 2 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (V : CRStructure I M k 1) (hk : 1 ≤ k) (hV : V.IsStrictlyPseudoconvex) (Ω : Set M) :
    crQVolume I V hk hV (0 : CRQuadraticDifferential I M V m) Ω = 0 := by
  have : Fact (Module.finrank ℝ E = 3) :=
    ⟨by simpa using (CRStructure.isStrictlyPseudoconvex_iff.mp hV).1⟩
  simp [crQVolume, crQVolumeMeasure,
    show crQVolumeForm I V hk hV (0 : CRQuadraticDifferential I M V m) = 0 from by
      funext x; simp [crQVolumeForm, crQVolumeFormAt]]

@[simp] theorem crQVolume_neg [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H)
    [IsManifold I 2 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (V : CRStructure I M k 1) (hk : 1 ≤ k) (hV : V.IsStrictlyPseudoconvex)
    (q : CRQuadraticDifferential I M V m) (Ω : Set M) :
    crQVolume I V hk hV (-q) Ω = crQVolume I V hk hV q Ω := by
  have : Fact (Module.finrank ℝ E = 3) :=
    ⟨by simpa using (CRStructure.isStrictlyPseudoconvex_iff.mp hV).1⟩
  simp [crQVolume, crQVolumeMeasure,
    show crQVolumeForm I V hk hV (-q) = crQVolumeForm I V hk hV q from by
      funext x; simp [crQVolumeForm, crQVolumeFormAt]]
end IntrinsicTrajectoryAndVolume
/-! #### Exact Heisenberg Equivalence and Darboux Box Non-Vacuity -/
section HeisenbergDefVolEquivalence
local instance instLindelofSpaceCRHeisenbergOne : LindelofSpace (CRHeisenberg 1) :=
  lindelofSpace_crHeisenberg 1
private lemma crTangentLift_standardCRStructure_eq {s : Set ℝ} (hs : IsOpen s)
    {γ : ℝ → CRHeisenberg 1} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 γ s) {t : ℝ} (ht : t ∈ s)
    (hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ) ∈
      CRHeisenberg.standardCRStructure.realDistribution (γ t)) :
    crTangentLift CRHeisenberg.standardCRStructure (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) hv =
      deriv (CRHeisenberg.zCoord ∘ γ) t • ⟨CRHeisenberg.standardCRGenerator (γ t),
        standardCRGenerator_mem_standardCRStructure (γ t)⟩ := by
  rw [crTangentLift_eq_iff]
  have hγd := ((hγ t ht).contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt one_ne_zero
  have hdz : DifferentiableAt ℝ (CRHeisenberg.zCoord ∘ γ) t :=
    ((contMDiffOn_iff_contDiffOn.mp ((CRHeisenberg.contMDiff_zCoord (k := 1)).comp_contMDiffOn
      hγ)).differentiableOn one_ne_zero t ht).differentiableAt (hs.mem_nhds ht)
  set v := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ); let ve := CRHeisenberg.tangentEquivEuclid (γ t) v
  have hcoord (i : Fin 3) : ve i = deriv (fun u ↦ CRHeisenberg.euclidCoords 1 (γ u) i) t := by
    let pr := (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ)
    have hgi := (pr.contDiff.contMDiff.comp
      (CRHeisenberg.contMDiff_euclidCoords 1 1)).mdifferentiable one_ne_zero (γ t)
    have hmv : mvfderiv (𝓡 3) (pr ∘ CRHeisenberg.euclidCoords 1) (γ t) v = ve i := by
      rw [ContinuousLinearMap.mvfderiv_comp_apply _
        ((CRHeisenberg.contMDiff_euclidCoords 1 1).mdifferentiable one_ne_zero _) v,
        CRHeisenberg.mvfderiv_euclidCoords_one]; rfl
    exact hmv.symm.trans ((mvfderiv_comp_apply t hgi hγd (1 : ℝ)).symm.trans <| by
      rw [mvfderiv_eq_fderiv]; rfl)
  have hv0 : ve 0 = (deriv (CRHeisenberg.zCoord ∘ γ) t).re := by
    rw [hcoord 0, show (fun u ↦ CRHeisenberg.euclidCoords 1 (γ u) 0) =
      fun u ↦ ((CRHeisenberg.zCoord ∘ γ) u).re by funext u; simp]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdz.hasDerivAt).deriv
  have hv1 : ve 1 = (deriv (CRHeisenberg.zCoord ∘ γ) t).im := by
    rw [hcoord 1, show (fun u ↦ CRHeisenberg.euclidCoords 1 (γ u) 1) =
      fun u ↦ ((CRHeisenberg.zCoord ∘ γ) u).im by funext u; simp]
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hdz.hasDerivAt).deriv
  have hv_ker : CRHeisenberg.standardContactForm.1 (γ t) ![v] = 0 := by
    rwa [CRHeisenberg.realDistribution_standardCRStructure_eq_kerDistribution,
      SmoothForm.mem_kerDistribution] at hv
  rw [CRHeisenberg.standardContactForm_apply] at hv_ker
  apply (CRHeisenberg.tangentEquivEuclid (γ t)).injective
  rw [Submodule.coe_smul, TauCeti.realPart_smul, CRHeisenberg.realPart_standardCRGenerator,
    CRHeisenberg.imaginaryPart_standardCRGenerator, map_smul, map_sub, map_smul, map_smul,
    map_smul, map_smul]
  dsimp only [ve] at hv0 hv1; rw [hv0, hv1] at hv_ker
  ext i; fin_cases i <;> simp [hv0, hv1] <;> linarith

/-- On open `s ⊆ ℝ`, intrinsic CR horizontal trajectories of `[q dz²]_ω` on `CRHeisenberg 1`
coincide with `IsHeisenbergHorizontalTrajectoryOn q s γ`. -/
theorem isCRHorizontalTrajectoryOn_standardCRStructure_iff {m : ℕ∞ω} (hm : m ≤ ω)
    {q : CRHeisenberg 1 → ℂ} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) m q)
    {s : Set ℝ} (hs : IsOpen s) {γ : ℝ → CRHeisenberg 1} :
    IsCRHorizontalTrajectoryOn (𝓡 3) CRHeisenberg.standardCRStructure (heisenbergQD hm hq) s γ ↔
      IsHeisenbergHorizontalTrajectoryOn q s γ := by
  rw [isCRHorizontalTrajectoryOn_def, isHeisenbergHorizontalTrajectoryOn_def,
    ← CRHeisenberg.isLegendrianCurveOn_standardCRStructure_iff hs]
  refine ⟨fun ⟨hγ, h⟩ ↦ ⟨hγ, fun t ht ↦ ?_⟩, fun ⟨hγ, h⟩ ↦ ⟨hγ, fun t ht ↦ ?_⟩⟩
  · have hγ' := isLegendrianCurveOn_iff.mp hγ; have h' := h t ht
    rwa [crTangentLift_standardCRStructure_eq hs hγ'.1 ht (hγ'.2 t ht), crQDPointwiseEval_smul,
      heisenbergQD_toFun, crQDPointwiseEval_heisenbergQDSection, mul_comm] at h'
  · have hγ' := isLegendrianCurveOn_iff.mp hγ
    rw [crTangentLift_standardCRStructure_eq hs hγ'.1 ht (hγ'.2 t ht), crQDPointwiseEval_smul,
      heisenbergQD_toFun, crQDPointwiseEval_heisenbergQDSection, mul_comm]; exact h t ht

/-- On open `s ⊆ ℝ`, intrinsic CR vertical trajectories of `[q dz²]_ω` on `CRHeisenberg 1`
coincide with `IsHeisenbergVerticalTrajectoryOn q s γ`. -/
theorem isCRVerticalTrajectoryOn_standardCRStructure_iff {m : ℕ∞ω} (hm : m ≤ ω)
    {q : CRHeisenberg 1 → ℂ} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) m q)
    {s : Set ℝ} (hs : IsOpen s) {γ : ℝ → CRHeisenberg 1} :
    IsCRVerticalTrajectoryOn (𝓡 3) CRHeisenberg.standardCRStructure (heisenbergQD hm hq) s γ ↔
      IsHeisenbergVerticalTrajectoryOn q s γ := by
  rw [isCRVerticalTrajectoryOn_iff_neg, isHeisenbergVerticalTrajectoryOn_iff_neg,
    show (-heisenbergQD hm hq) = heisenbergQD hm hq.neg by
      ext p; simp [heisenbergQDSection_def]]
  exact isCRHorizontalTrajectoryOn_standardCRStructure_iff hm hq.neg hs

/-- On open `s ⊆ ℝ`, intrinsic `q`-length along any Legendrian curve in `CRHeisenberg 1` equals
`heisenbergQLength q s γ`. -/
theorem crQLength_standardCRStructure_eq {m : ℕ∞ω} (hm : m ≤ ω)
    {q : CRHeisenberg 1 → ℂ} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) m q) {s : Set ℝ} (hs : IsOpen s)
    {γ : ℝ → CRHeisenberg 1}
    (hγ : IsLegendrianCurveOn (𝓡 3) CRHeisenberg.standardCRStructure s γ) :
    crQLength (𝓡 3) CRHeisenberg.standardCRStructure (heisenbergQD hm hq) s γ =
      heisenbergQLength q s γ := by
  classical
  rw [crQLength, heisenbergQLength_def]
  refine setLIntegral_congr_fun hs.measurableSet fun t ht ↦ ?_
  have hγ' := isLegendrianCurveOn_iff.mp hγ
  split_ifs with h'
  · rw [crTangentLift_standardCRStructure_eq hs hγ'.1 ht h', crQDPointwiseEval_smul,
      heisenbergQD_toFun, crQDPointwiseEval_heisenbergQDSection, norm_mul, norm_pow, mul_comm,
      Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  · exact absurd (hγ'.2 t ht) h'

private lemma heisenberg_stdVolumeForm_eval (p : CRHeisenberg 1) :
    (TauCeti.RoughForm.wedge CRHeisenberg.standardContactForm.1
        (mextDeriv CRHeisenberg.standardContactForm.1)) p
      (fun i ↦ (CRHeisenberg.tangentEquivEuclid p).symm
        (EuclideanSpace.single i (1 : ℝ))) = 4 := by
  let e : Fin 3 → TangentSpace (𝓡 3) p := fun i ↦
    (CRHeisenberg.tangentEquivEuclid p).symm (EuclideanSpace.single i (1 : ℝ))
  have he0 (i : Fin 3) : CRHeisenberg.tangentEquivEuclid p (e i) = EuclideanSpace.single i 1 :=
    (CRHeisenberg.tangentEquivEuclid p).apply_symm_apply _
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2
  rw [TauCeti.RoughForm.wedge_apply, Finset.sum_eq_add σ₁ σ₂ (by decide) (fun σ _ h ↦ by
    have hσ12 : σ 1 = 2 ∨ σ 2 = 2 := by revert σ h; decide
    rw [show (fun j : Fin 2 ↦ e (σ (Fin.natAdd 1 j))) = ![e (σ 1), e (σ 2)] by
        ext j; fin_cases j <;> rfl, CRHeisenberg.mextDeriv_standardContactForm_apply, he0, he0]
    rcases hσ12 with h' | h' <;> simp [h']) (by simp) (by simp)]
  have hω2 : CRHeisenberg.standardContactForm.1 p ![e 2] = 1 := by
    rw [CRHeisenberg.standardContactForm_apply, he0]; simp
  have hd1 : mextDeriv CRHeisenberg.standardContactForm.1 p ![e 1, e 0] = -4 := by
    rw [CRHeisenberg.mextDeriv_standardContactForm_apply, he0, he0]; simp
  have hd2 : mextDeriv CRHeisenberg.standardContactForm.1 p ![e 0, e 1] = 4 := by
    rw [CRHeisenberg.mextDeriv_standardContactForm_apply, he0, he0]; simp
  rw [show (fun j : Fin 2 ↦ e (σ₁ (Fin.natAdd 1 j))) = ![e 1, e 0] by
      ext j; fin_cases j <;> rfl,
    show (fun j : Fin 2 ↦ e (σ₂ (Fin.natAdd 1 j))) = ![e 0, e 1] by
      ext j; fin_cases j <;> rfl,
    show (fun i : Fin 1 ↦ e (σ₁ (Fin.castAdd 2 i))) = ![e 2] by ext i; fin_cases i; rfl,
    show (fun i : Fin 1 ↦ e (σ₂ (Fin.castAdd 2 i))) = ![e 2] by ext i; fin_cases i; rfl,
    hω2, hd1, hd2, show σ₁.sign = -1 by decide, show σ₂.sign = 1 by decide]
  simp [Nat.factorial, smul_eq_mul]; norm_num

/-- On `CRHeisenberg 1`, `crQVolumeMeasure` for `heisenbergQD hm hq` equals
`(HomogeneousGroup.haarMeasure (CRHeisenberg 1)).withDensity (q ↦ |q|²)`. -/
theorem crQVolumeMeasure_standardCRStructure_eq {m : ℕ∞ω} (hm : m ≤ ω)
    {q : CRHeisenberg 1 → ℂ} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) m q) :
    crQVolumeMeasure (𝓡 3) CRHeisenberg.standardCRStructure (by simp)
        CRHeisenberg.isStrictlyPseudoconvex_standardCRStructure (heisenbergQD hm hq) =
      (HomogeneousGroup.haarMeasure (CRHeisenberg 1)).withDensity
        (fun p ↦ ENNReal.ofReal (‖q p‖ ^ 2)) := by
  have : Fact (Module.finrank ℝ Euclid3 = 3) := ⟨by simp⟩
  let φ := crQVolumeForm (𝓡 3) CRHeisenberg.standardCRStructure (by simp)
    CRHeisenberg.isStrictlyPseudoconvex_standardCRStructure (heisenbergQD hm hq)
  let Φ := CRHeisenberg.euclidCoords 1; let ψ := TauCeti.mpullback (𝓡 3) (𝓡 3) Φ.symm φ
  have hmp : MeasurePreserving Φ.symm ψ.measure φ.measure :=
    Φ.symm.measurePreserving_measure_mpullback
      ((CRHeisenberg.contMDiff_euclidCoords_symm 1 1).mdifferentiable one_ne_zero) φ
  let b : Module.Basis (Fin 3) ℝ Euclid3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hψ_meas :
      ψ.measure = volume.withDensity (fun y ↦ ENNReal.ofReal (‖q (Φ.symm y)‖ ^ 2)) := by
    rw [TauCeti.RoughForm.measure_eq_withDensity_addHaar ψ b,
      (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume]; congr 1; funext y
    let p := Φ.symm y
    have hmf (i : Fin 3) : mfderiv (𝓡 3) (𝓡 3) Φ.symm y (b i) =
        (CRHeisenberg.tangentEquivEuclid p).symm (EuclideanSpace.single i 1) := by
      apply (CRHeisenberg.tangentEquivEuclid p).injective
      rw [(CRHeisenberg.tangentEquivEuclid p).apply_symm_apply,
        ← CRHeisenberg.mvfderiv_euclidCoords_one p, mvfderiv_apply_eq_mfderiv_apply,
        ← mfderiv_comp_apply y
          ((CRHeisenberg.contMDiff_euclidCoords 1 1).mdifferentiable one_ne_zero p)
          ((CRHeisenberg.contMDiff_euclidCoords_symm 1 1).mdifferentiable one_ne_zero y) (b i),
        show (Φ ∘ Φ.symm : Euclid3 → Euclid3) = id from funext Φ.apply_symm_apply, mfderiv_id]
      change (EuclideanSpace.basisFun (Fin 3) ℝ) i = _; simp
    have hφ_eq := crQVolumeForm_eq_of_local (𝓡 3) CRHeisenberg.standardCRStructure (by simp)
      CRHeisenberg.isStrictlyPseudoconvex_standardCRStructure (heisenbergQD hm hq)
      (x := p) (β := CRHeisenberg.standardContactForm.1)
      (CRHeisenberg.standardContactForm.mdifferentiableAt p)
      (Eventually.of_forall fun r ↦ by
        rw [← SmoothForm.kerDistribution_eq_ker,
          CRHeisenberg.realDistribution_standardCRStructure_eq_kerDistribution])
      (SmoothForm.isContactForm_iff_forall_isContactFormAt.mp
        CRHeisenberg.isContactForm_standardContactForm p)
      (z' := ⟨CRHeisenberg.standardCRGenerator p, standardCRGenerator_mem_standardCRStructure p⟩)
      (fun h0 ↦ CRHeisenberg.standardCRGenerator_ne_zero p (congrArg Subtype.val h0))
    have hdω : mextDeriv CRHeisenberg.standardContactForm.1 p
        ![realPart (TangentSpace (𝓡 3) p) (CRHeisenberg.standardCRGenerator p),
          imaginaryPart (TangentSpace (𝓡 3) p) (CRHeisenberg.standardCRGenerator p)] = -1 := by
      rw [CRHeisenberg.realPart_standardCRGenerator,
        CRHeisenberg.imaginaryPart_standardCRGenerator,
        CRHeisenberg.mextDeriv_standardContactForm_apply]; simp [smul_eq_mul]; norm_num
    have hψ_val : ψ y b = ‖q p‖ ^ 2 := by
      rw [TauCeti.mpullback_apply (Φ.symm) φ y (fun i ↦ (b i : TangentSpace (𝓡 3) y)),
        show (fun i ↦ mfderiv (𝓡 3) (𝓡 3) Φ.symm y (b i)) =
          fun i ↦ (CRHeisenberg.tangentEquivEuclid p).symm (EuclideanSpace.single i 1)
        from funext hmf]
      dsimp only [φ]; rw [hφ_eq, crQVolumeFormAt, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        heisenbergQD_toFun, crQDPointwiseEval_heisenbergQDSection, hdω,
        heisenberg_stdVolumeForm_eval]; ring
    rw [hψ_val, abs_of_nonneg (sq_nonneg _)]
  ext s hs; rw [crQVolumeMeasure]
  have hpre : Φ.symm ⁻¹' s = Φ '' s := by
    ext y; exact ⟨fun hy ↦ ⟨Φ.symm y, hy, Φ.apply_symm_apply y⟩,
      fun ⟨r, hr, hre⟩ ↦ by simpa [← hre] using hr⟩
  change φ.measure s = _
  rw [← hmp.map_eq, Measure.map_apply Φ.symm.continuous.measurable hs, hpre, hψ_meas,
    withDensity_apply _ (Φ.measurableEmbedding.measurableSet_image.mpr hs), withDensity_apply _ hs]
  exact (setLIntegral_haarMeasure_eq_euclidCoords s (fun p ↦ ENNReal.ofReal (‖q p‖ ^ 2))).symm

/-- **Exact `q`-volume equivalence**: on `CRHeisenberg 1`, the intrinsic CR `q`-volume equals
`heisenbergQVolume q Ω` for every subset `Ω ⊆ CRHeisenberg 1`. -/
theorem crQVolume_standardCRStructure_eq {m : ℕ∞ω} (hm : m ≤ ω)
    {q : CRHeisenberg 1 → ℂ} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) m q) (Ω : Set (CRHeisenberg 1)) :
    crQVolume (𝓡 3) CRHeisenberg.standardCRStructure (by simp)
        CRHeisenberg.isStrictlyPseudoconvex_standardCRStructure (heisenbergQD hm hq) Ω =
      heisenbergQVolume q Ω := by
  rw [crQVolume_def, crQVolumeMeasure_standardCRStructure_eq hm hq,
    MeasureTheory.withDensity_apply', heisenbergQVolume_def]

/-- **Darboux unit-box non-vacuity witness** for Section 3: on
`(CRHeisenberg 1, standardCRStructure)` with `q = 1` on `heisenbergBoxDiffeomorph 1 1 1`, the
intrinsic CR `q`-volume of the box is `1` and every leaf is a horizontal trajectory of intrinsic
`q`-length `1`. -/
theorem crQVolume_heisenbergBox_nonvacuity :
    let Φ := heisenbergBoxDiffeomorph 1 1 1
    let q := heisenbergQD (m := ω) le_rfl (contMDiff_const (c := (1 : ℂ)))
    crQVolume (𝓡 3) CRHeisenberg.standardCRStructure (by simp)
        CRHeisenberg.isStrictlyPseudoconvex_standardCRStructure q Φ.target = 1 ∧
      ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        IsCRHorizontalTrajectoryOn (𝓡 3) CRHeisenberg.standardCRStructure q (Ioo 0 1)
          (fun s ↦ Φ (s, p)) ∧
        crQLength (𝓡 3) CRHeisenberg.standardCRStructure q (Ioo 0 1) (fun s ↦ Φ (s, p)) = 1 := by
  let Φ := heisenbergBoxDiffeomorph 1 1 1
  have hz_eq (p : ℝ × ℝ) : (CRHeisenberg.zCoord ∘ fun τ ↦ Φ (τ, p)) =
      fun τ : ℝ ↦ (τ : ℂ) + Complex.I * (p.1 : ℂ) := by ext τ; simp [Φ]
  have hdz (p : ℝ × ℝ) (s : ℝ) : deriv (CRHeisenberg.zCoord ∘ fun τ ↦ Φ (τ, p)) s = 1 := by
    rw [hz_eq]; exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_id s)).add_const _).deriv
  have hΓ (p : ℝ × ℝ) (_ : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
      IsHeisenbergHorizontalTrajectoryOn (fun _ ↦ 1) (Ioo 0 1) (fun s ↦ Φ (s, p)) := by
    refine ⟨⟨?_, ?_, fun s _ ↦ ?_⟩, fun s _ ↦ by rw [hdz p s]; simp⟩
    · rw [hz_eq]; exact (Complex.ofRealCLM.contDiff.add contDiff_const).contDiffOn
    · rw [show (CRHeisenberg.vert ∘ fun τ ↦ Φ (τ, p)) = fun τ ↦ p.2 + 2 * p.1 * τ by
        ext τ; simp [Φ]]
      exact (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
    · rw [show (CRHeisenberg.vert ∘ fun τ ↦ Φ (τ, p)) = fun τ ↦ p.2 + 2 * p.1 * τ by
        ext τ; simp [Φ], hdz p s]
      have hdt : deriv (fun τ ↦ p.2 + 2 * p.1 * τ) s = 2 * p.1 := by simp
      rw [hdt]; simp [Φ]
  have hlen (p : ℝ × ℝ) (_ : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
      heisenbergQLength (fun _ ↦ 1) (Ioo 0 1) (fun s ↦ Φ (s, p)) = 1 := by
    rw [heisenbergQLength_def]
    trans ∫⁻ _ in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞)
    · exact setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [hdz p s]; simp
    · simp [Real.volume_Ioo]
  refine ⟨?_, fun p hp ↦ ⟨?_, ?_⟩⟩
  · rw [crQVolume_standardCRStructure_eq le_rfl contMDiff_const]
    have hmod := heisenbergModulus4_heisenbergBox (a := 1) (b := 1) (c := 1)
      zero_lt_one zero_lt_one zero_lt_one
    have hcor := heisenbergModulus4_foliation_of_const_length isOpen_Ioo ordConnected_Ioo
      ⟨1 / 2, by norm_num, by norm_num⟩ (isOpen_Ioo.prod isOpen_Ioo) Φ rfl rfl contMDiffOn_const
      (fun x _ ↦ congrFun (heisenbergB2_const 1) x) hΓ zero_lt_one
      (by rintro γ ⟨p, hp, rfl⟩; simpa using hlen p hp)
    simp only [Φ, heisenbergBoxDiffeomorph_apply, heisenbergBoxDiffeomorph_target] at hcor
    rw [hcor] at hmod; norm_num at hmod; simpa [Φ] using hmod
  · exact (isCRHorizontalTrajectoryOn_standardCRStructure_iff le_rfl contMDiff_const
      isOpen_Ioo).mpr (hΓ p hp)
  · rw [crQLength_standardCRStructure_eq le_rfl contMDiff_const isOpen_Ioo
      ((CRHeisenberg.isLegendrianCurveOn_standardCRStructure_iff isOpen_Ioo).mpr (hΓ p hp).1)]
    exact hlen p hp

end HeisenbergDefVolEquivalence

/-! ### 4. Spherical CR Cocycle Representation -/

section SphericalQDCocycleSection

private lemma pd_left_inv {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {k : ℕ∞ω} (φ : PartialDiffeomorph I₁ I₂ M₁ M₂ k) {x : M₁} (hx : x ∈ φ.source) :
    φ.symm (φ x) = x := by rw [PartialDiffeomorph.symm_toPartialEquiv]; exact φ.left_inv hx

private lemma pd_right_inv {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {k : ℕ∞ω} (φ : PartialDiffeomorph I₁ I₂ M₁ M₂ k) {p : M₂} (hp : p ∈ φ.target) :
    φ (φ.symm p) = p := by rw [PartialDiffeomorph.symm_toPartialEquiv]; exact φ.right_inv hp

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Euclid3 H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] {k k' m : ℕ∞ω} {ι : Type*}

/-- Pulled-back `(1,0)` complex frame `sphericalChartFrame A i` on `(A.chart i).source`. -/
def sphericalChartFrame (A : SphericalCRAtlas I M k ι) (i : ι) (y : M) :
    ℂ ⊗[ℝ] TangentSpace I y :=
  let φ := A.chart i
  (1 : ℂ) ⊗ₜ[ℝ] VectorField.mpullbackWithin I (𝓡 3) φ
      (fun p ↦ realPart (TangentSpace (𝓡 3) p) (CRHeisenberg.standardCRGenerator p))
      φ.source y +
    Complex.I ⊗ₜ[ℝ] VectorField.mpullbackWithin I (𝓡 3) φ
      (fun p ↦ imaginaryPart (TangentSpace (𝓡 3) p) (CRHeisenberg.standardCRGenerator p))
      φ.source y

theorem complexMfderiv_sphericalChartFrame (A : SphericalCRAtlas I M k ι) (hk : k ≠ 0) {i : ι}
    {y : M} (hy : y ∈ (A.chart i).source) :
    complexMfderiv I (𝓡 3) (A.chart i) y (sphericalChartFrame A i y) =
      CRHeisenberg.standardCRGenerator (A.chart i y) := by
  have hinv := ((A.chart i).isLocalDiffeomorphAt I (𝓡 3) k hy).isInvertible_mfderiv hk
  have hmw := mfderivWithin_eq_mfderiv ((A.chart i).open_source.uniqueMDiffWithinAt hy)
    ((A.chart i).mdifferentiableAt hk hy)
  have pull (V : Π q : CRHeisenberg 1, TangentSpace (𝓡 3) q) :
      mfderiv I (𝓡 3) (A.chart i) y
        (VectorField.mpullbackWithin I (𝓡 3) (A.chart i) V (A.chart i).source y) =
        V (A.chart i y) := by
    rw [VectorField.mpullbackWithin_apply, hmw]; exact hinv.self_apply_inverse _
  simp only [sphericalChartFrame, map_add, complexMfderiv_tmul, pull]
  exact one_tmul_realPart_add_I_tmul_imaginaryPart _ _

theorem sphericalChartFrame_mem (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k') (hkk' : k' + 1 ≤ k)
    {i : ι} {y : M} (hy : y ∈ (A.chart i).source) :
    sphericalChartFrame A i y ∈ (A.inducedCRStructure hk' hkk').dist y := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hkk'
  have hmem : complexMfderiv I (𝓡 3) (A.chart i) y (sphericalChartFrame A i y) ∈
      ((A.inducedCRStructure hk' hkk').dist y).map (complexMfderiv I (𝓡 3) (A.chart i) y) := by
    rw [A.map_inducedCRStructure_dist hk' hkk' i hy, complexMfderiv_sphericalChartFrame A hk0 hy]
    exact standardCRGenerator_mem_standardCRStructure _
  obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.mp hmem
  exact ((A.chart i).bijective_complexMfderiv hk0 hy).injective hweq ▸ hw

theorem sphericalChartFrame_ne_zero (A : SphericalCRAtlas I M k ι) (hk : k ≠ 0) {i : ι} {y : M}
    (hy : y ∈ (A.chart i).source) : sphericalChartFrame A i y ≠ 0 := fun h0 ↦
  CRHeisenberg.standardCRGenerator_ne_zero (A.chart i y)
    (by rw [← complexMfderiv_sphericalChartFrame A hk hy, h0, map_zero])

lemma contMDiffOn_sphericalChartFrame_parts (A : SphericalCRAtlas I M k ι)
    (hkk' : k' + 1 ≤ k) (i : ι) :
    CMDiff[(A.chart i).source] k'
        (T% fun y ↦ realPart (TangentSpace I y) (sphericalChartFrame A i y)) ∧
      CMDiff[(A.chart i).source] k'
        (T% fun y ↦ imaginaryPart (TangentSpace I y) (sphericalChartFrame A i y)) := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hkk'
  have hinv (y : M) (hy : y ∈ (A.chart i).source) :
      (mfderivWithin I (𝓡 3) (A.chart i) (A.chart i).source y).IsInvertible := by
    rw [mfderivWithin_eq_mfderiv ((A.chart i).open_source.uniqueMDiffWithinAt hy)
      ((A.chart i).mdifferentiableAt hk0 hy)]
    exact ((A.chart i).isLocalDiffeomorphAt I (𝓡 3) k hy).isInvertible_mfderiv hk0
  have pull {V : Π q : CRHeisenberg 1, TangentSpace (𝓡 3) q}
      (hV : ContMDiff (𝓡 3) (𝓡 3).tangent k' (T% V)) :
      CMDiff[(A.chart i).source] k'
        (T% fun y ↦ VectorField.mpullbackWithin I (𝓡 3) (A.chart i) V (A.chart i).source y) := by
    have h1 := (hV.contMDiffOn (s := Set.univ)).mpullbackWithin_vectorField_inter
      (A.chart i).contMDiffOn (fun y hy ↦ hinv y hy.1)
      (A.chart i).open_source.uniqueMDiffOn hkk'
    rwa [preimage_univ, inter_univ] at h1
  have h1 := pull (contMDiff_realPart_standardCRGenerator_univ k')
  have h2 := pull (contMDiff_imaginaryPart_standardCRGenerator_univ k')
  exact ⟨by simpa [sphericalChartFrame] using h1, by simpa [sphericalChartFrame] using h2⟩

/-- **Spherical chart frame transition**: on overlaps `U_i ∩ U_j`, `Z_i = (Z g_{j,i}^1) • Z_j`. -/
theorem sphericalChartFrame_trans (A : SphericalCRAtlas I M k ι) (hk : k ≠ 0) {i j : ι} {y : M}
    (hyi : y ∈ (A.chart i).source) (hyj : y ∈ (A.chart j).source) :
    sphericalChartFrame A i y =
      CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ (A.chart j ∘ (A.chart i).symm)) (A.chart i y) •
        sphericalChartFrame A j y := by
  let g := A.chart j ∘ (A.chart i).symm; let ec := CRHeisenberg.euclidCoords 1
  let toE (q : CRHeisenberg 1) : (ℂ ⊗[ℝ] TangentSpace (𝓡 3) q) →ₗ[ℂ] (ℂ ⊗[ℝ] Euclid3) :=
    (CRHeisenberg.tangentEquivEuclid q).toLinearMap.baseChange ℂ
  have hleftE (q : CRHeisenberg 1) : Function.Injective (toE q) :=
    Function.LeftInverse.injective (g :=
      (CRHeisenberg.tangentEquivEuclid q).symm.toLinearMap.baseChange ℂ) fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul c v => simp [toE]
      | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  have hec (q) := (CRHeisenberg.contMDiff_euclidCoords 1 1).mdifferentiable one_ne_zero q
  have hpU : A.chart i y ∈ (A.chart i).symm ⁻¹' (A.chart j).source ∩ (A.chart i).target :=
    ⟨by rw [Set.mem_preimage, pd_left_inv (A.chart i) hyi]; exact hyj, (A.chart i).map_source hyi⟩
  have hgp : g (A.chart i y) = A.chart j y := congrArg (A.chart j) (pd_left_inv (A.chart i) hyi)
  have hev : (ec ∘ A.chart j) =ᶠ[𝓝 y] (ec ∘ g ∘ A.chart i) :=
    eventually_of_mem ((A.chart i).open_source.mem_nhds hyi) fun z hz ↦
      congrArg ec (congrArg (A.chart j) (pd_left_inv (A.chart i) hz)).symm
  have hmd_g : MDifferentiableAt (𝓡 3) (𝓡 3) g (A.chart i y) :=
    ((A.chart j).mdifferentiableAt hk hpU.1).comp _ ((A.chart i).symm.mdifferentiableAt hk hpU.2)
  have hmf (v : TangentSpace I y) :
      CRHeisenberg.tangentEquivEuclid (A.chart j y) (mfderiv I (𝓡 3) (A.chart j) y v) =
        CRHeisenberg.tangentEquivEuclid (g (A.chart i y))
          (mfderiv (𝓡 3) (𝓡 3) g (A.chart i y) (mfderiv I (𝓡 3) (A.chart i) y v)) := by
    have h1 : mvfderiv I (ec ∘ A.chart j) y v =
        CRHeisenberg.tangentEquivEuclid (A.chart j y) (mfderiv I (𝓡 3) (A.chart j) y v) := by
      rw [mvfderiv_comp_apply y (hec _) ((A.chart j).mdifferentiableAt hk hyj) v,
        CRHeisenberg.mvfderiv_euclidCoords_one]
    have h2 : mvfderiv I (ec ∘ g ∘ A.chart i) y v =
        CRHeisenberg.tangentEquivEuclid (g (A.chart i y))
          (mfderiv (𝓡 3) (𝓡 3) g (A.chart i y) (mfderiv I (𝓡 3) (A.chart i) y v)) := by
      rw [show ec ∘ g ∘ A.chart i = ec ∘ (g ∘ A.chart i) from rfl,
        mvfderiv_comp_apply y (hec _) (hmd_g.comp y ((A.chart i).mdifferentiableAt hk hyi)) v,
        CRHeisenberg.mvfderiv_euclidCoords_one,
        mfderiv_comp_apply y hmd_g ((A.chart i).mdifferentiableAt hk hyi) v]; rfl
    exact h1.symm.trans ((congrArg (fun L ↦ L v) hev.mvfderiv_eq).trans h2)
  have hcmf (u : ℂ ⊗[ℝ] TangentSpace I y) :
      toE (A.chart j y) (complexMfderiv I (𝓡 3) (A.chart j) y u) =
        toE (g (A.chart i y)) (complexMfderiv (𝓡 3) (𝓡 3) g (A.chart i y)
          (complexMfderiv I (𝓡 3) (A.chart i) y u)) := by
    induction u using TensorProduct.inductionOn with
    | tmul c v => simp only [toE, complexMfderiv_tmul, LinearMap.baseChange_tmul]
                  exact congrArg (c ⊗ₜ[ℝ] ·) (hmf v)
    | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  apply ((A.chart j).bijective_complexMfderiv hk hyj).injective; apply hleftE (A.chart j y)
  have hcr := CRHeisenberg.complexMfderiv_standardCRGenerator_of_isAnalyticCRMapOn
    (A.transition_cr i j) (A.isOpen_overlap i j) hpU
  dsimp only [g] at hgp hcmf hcr ⊢
  rw [hcmf, complexMfderiv_sphericalChartFrame A hk hyi, hcr, hgp, map_smul,
    complexMfderiv_sphericalChartFrame A hk hyj]; rfl

end SphericalQDCocycleSection

/-- **Spherical CR cocycle**: a family of `C^m` functions `q_i` on chart
targets `(A.chart i).target` satisfying `q_i = (q_j ∘ g_{j,i}) (Z g_{j,i}^1)²` on overlaps. -/
@[ext] structure SphericalQDCocycle {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ Euclid3 H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M] {k : ℕ∞ω} {ι : Type*}
    (A : SphericalCRAtlas I M k ι) (m : ℕ∞ω) where
  /-- Chart representatives `q_i : CRHeisenberg 1 → ℂ`. -/
  toFun : ι → CRHeisenberg 1 → ℂ
  /-- Canonical zero extension outside `(A.chart i).target`. -/
  zero_of_notMem : ∀ i p, p ∉ (A.chart i).target → toFun i p = 0
  /-- `C^m` regularity of `q_i` on `(A.chart i).target`. -/
  contMDiffOn : ∀ i, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) m (toFun i) (A.chart i).target
  /-- Cocycle transformation law on chart overlaps. -/
  cocycle : ∀ i j, ∀ p ∈ (A.chart i).symm ⁻¹' (A.chart j).source ∩ (A.chart i).target,
    toFun i p = toFun j (A.chart j ((A.chart i).symm p)) *
      (CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ (A.chart j ∘ (A.chart i).symm)) p) ^ 2

section SphericalQDCocycleSection

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Euclid3 H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] {k k' m : ℕ∞ω} {ι : Type*}

lemma eval_sphericalChartFrame_trans (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) {i j : ι} {y : M} (hyi : y ∈ (A.chart i).source)
    (hyj : y ∈ (A.chart j).source)
    (q_y : lambda10Fiber ((A.inducedCRStructure hk' hkk').dist y) ⊗[ℂ]
      lambda10Fiber ((A.inducedCRStructure hk' hkk').dist y)) :
    crQDPointwiseEval (A.inducedCRStructure hk' hkk') y q_y
        ⟨sphericalChartFrame A i y, sphericalChartFrame_mem A hk' hkk' hyi⟩ =
      crQDPointwiseEval (A.inducedCRStructure hk' hkk') y q_y
        ⟨sphericalChartFrame A j y, sphericalChartFrame_mem A hk' hkk' hyj⟩ *
        (CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ (A.chart j ∘ (A.chart i).symm))
          (A.chart i y)) ^ 2 := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hkk'
  rw [show (⟨sphericalChartFrame A i y, sphericalChartFrame_mem A hk' hkk' hyi⟩ :
      (A.inducedCRStructure hk' hkk').dist y) =
      CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ (A.chart j ∘ (A.chart i).symm)) (A.chart i y) •
        ⟨sphericalChartFrame A j y, sphericalChartFrame_mem A hk' hkk' hyj⟩ from
    Subtype.ext (sphericalChartFrame_trans A hk0 hyi hyj), crQDPointwiseEval_smul, mul_comm]

lemma crQD_chart_eval_congr (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m)
    (i : ι) {x₁ x₂ : M} (hx₁ : x₁ ∈ (A.chart i).source) (hx₂ : x₂ ∈ (A.chart i).source)
    (heq : x₁ = x₂) :
    crQDPointwiseEval (A.inducedCRStructure hk' hkk') x₁ (q.toFun x₁)
        ⟨sphericalChartFrame A i x₁, sphericalChartFrame_mem A hk' hkk' hx₁⟩ =
      crQDPointwiseEval (A.inducedCRStructure hk' hkk') x₂ (q.toFun x₂)
        ⟨sphericalChartFrame A i x₂, sphericalChartFrame_mem A hk' hkk' hx₂⟩ := by subst heq; rfl

lemma crQD_eval_chart_smul_dual (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) (i : ι) {x : M} (hx : x ∈ (A.chart i).source) (c : ℂ)
    {j : ι} (hj : x ∈ (A.chart j).source) :
    let hk0 : k ≠ 0 := by rintro rfl; simp at hkk'
    let V := A.inducedCRStructure hk' hkk'
    let z : V.dist x := ⟨sphericalChartFrame A j x, sphericalChartFrame_mem A hk' hkk' hj⟩
    let hz : z ≠ 0 := fun h0 ↦ sphericalChartFrame_ne_zero A hk0 hj (congrArg Subtype.val h0)
    let α := lambda10DualOfGenerator V x hz
    crQDPointwiseEval V x (c • (α ⊗ₜ[ℂ] α))
        ⟨sphericalChartFrame A i x, sphericalChartFrame_mem A hk' hkk' hx⟩ =
      c * (CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ (A.chart j ∘ (A.chart i).symm))
        (A.chart i x)) ^ 2 := by
  intro hk0 V z hz α
  rw [eval_sphericalChartFrame_trans A hk' hkk' hx hj, crQDPointwiseEval_smul_left,
    crQDPointwiseEval_tmul, lambda10FiberEquivDual_lambda10DualOfGenerator, mul_one, mul_one]

lemma cocycle_invFun_eval (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) (c : SphericalQDCocycle A m) (x : M)
    {j : ι} (hj : x ∈ (A.chart j).source) :
    let hk0 : k ≠ 0 := by rintro rfl; simp at hkk'
    let V := A.inducedCRStructure hk' hkk'
    let i := (A.exists_mem_source x).choose
    let hi : x ∈ (A.chart i).source := (A.exists_mem_source x).choose_spec
    let z : V.dist x := ⟨sphericalChartFrame A i x, sphericalChartFrame_mem A hk' hkk' hi⟩
    let hz : z ≠ 0 := fun h0 ↦ sphericalChartFrame_ne_zero A hk0 hi (congrArg Subtype.val h0)
    let α := lambda10DualOfGenerator V x hz
    c.toFun j (A.chart j x) =
      crQDPointwiseEval V x (c.toFun i (A.chart i x) • (α ⊗ₜ[ℂ] α))
        ⟨sphericalChartFrame A j x, sphericalChartFrame_mem A hk' hkk' hj⟩ := by
  intro hk0 V i hi z hz α; rw [crQD_eval_chart_smul_dual A hk' hkk' j hj _ hi]
  have hcoc := c.cocycle j i (A.chart j x)
    ⟨by rw [Set.mem_preimage, pd_left_inv (A.chart j) hj]; exact hi, (A.chart j).map_source hj⟩
  rwa [pd_left_inv (A.chart j) hj] at hcoc

/-- Forward map from global CR quadratic differentials to spherical CR cocycles. -/
def sphericalQDCocycleToFun (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) (hmk' : m ≤ k')
    (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m) :
    SphericalQDCocycle A m := by
  classical
  let hk0 : k ≠ 0 := by rintro rfl; simp at hkk'
  let hmk : m ≤ k := hmk'.trans (le_self_add.trans hkk')
  let V := A.inducedCRStructure hk' hkk'
  exact
    { toFun := fun i p ↦ if hp : p ∈ (A.chart i).target then
        crQDPointwiseEval V ((A.chart i).symm p) (q.toFun ((A.chart i).symm p))
          ⟨sphericalChartFrame A i ((A.chart i).symm p),
            sphericalChartFrame_mem A hk' hkk' ((A.chart i).symm.map_source hp)⟩ else 0
      zero_of_notMem := fun i p hp ↦ by split_ifs; rfl
      contMDiffOn := fun i ↦ by
        obtain ⟨_, hg, hgeq⟩ := q.exists_contMDiffOn_eval (A.chart i).open_source
          (contMDiffOn_sphericalChartFrame_parts A hkk' i).1
          (contMDiffOn_sphericalChartFrame_parts A hkk' i).2
          (fun y hy ↦ sphericalChartFrame_ne_zero A hk0 hy)
          (fun y hy ↦ sphericalChartFrame_mem A hk' hkk' hy)
        exact (hg.comp ((A.chart i).symm.contMDiffOn.of_le hmk)
          (A.chart i).symm.mapsTo).congr fun p hp ↦ by
            dsimp only [Function.comp_apply]; split_ifs with hp'
            exacts [(hgeq _ ((A.chart i).symm.map_source hp')).symm, absurd hp hp']
      cocycle := fun i j p hp ↦ by
        have hs := (A.chart i).symm.map_source hp.2
        have hj : (A.chart i).symm p ∈ (A.chart j).source := Set.mem_preimage.mp hp.1
        split_ifs with h1 h2
        · rw [crQD_chart_eval_congr A hk' hkk' q j
              ((A.chart j).symm.map_source ((A.chart j).map_source hj)) hj
              (pd_left_inv (A.chart j) hj),
            eval_sphericalChartFrame_trans A hk' hkk' hs hj, pd_right_inv (A.chart i) hp.2]
        · exact absurd ((A.chart j).map_source hj) h2
        · exact absurd hp.2 h1
        · exact absurd hp.2 h1 }
/-- Equivalence between global `C^m` CR quadratic differentials on `(M, A.inducedCRStructure)` and
`SphericalQDCocycle A m`. -/
def sphericalQDCocycleEquiv (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k') (hkk' : k' + 1 ≤ k)
    (hmk' : m ≤ k') :
    CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m ≃ SphericalQDCocycle A m := by
  classical
  let hk0 : k ≠ 0 := by rintro rfl; simp at hkk'
  let hmk : m ≤ k := hmk'.trans (le_self_add.trans hkk')
  let V := A.inducedCRStructure hk' hkk'
  exact
    { toFun := sphericalQDCocycleToFun A hk' hkk' hmk'
      invFun := fun c ↦ CRQuadraticDifferential.ofLocal hmk'
        (fun x ↦ let i := (A.exists_mem_source x).choose
          let hi := (A.exists_mem_source x).choose_spec
          let z : V.dist x := ⟨sphericalChartFrame A i x, sphericalChartFrame_mem A hk' hkk' hi⟩
          let hz : z ≠ 0 := fun h0 ↦ sphericalChartFrame_ne_zero A hk0 hi (congrArg Subtype.val h0)
          let α := lambda10DualOfGenerator V x hz
          c.toFun i (A.chart i x) • (α ⊗ₜ[ℂ] α))
        (fun x₀ ↦ let ⟨j, hj⟩ := A.exists_mem_source x₀
          ⟨(A.chart j).source, (A.chart j).open_source, hj, sphericalChartFrame A j,
            (contMDiffOn_sphericalChartFrame_parts A hkk' j).1,
            (contMDiffOn_sphericalChartFrame_parts A hkk' j).2,
            fun y hy ↦ sphericalChartFrame_ne_zero A hk0 hy,
            fun y hy ↦ sphericalChartFrame_mem A hk' hkk' hy, fun y ↦ c.toFun j (A.chart j y),
            (c.contMDiffOn j).comp ((A.chart j).contMDiffOn.of_le hmk) (A.chart j).mapsTo,
            fun y hy ↦ cocycle_invFun_eval A hk' hkk' c y hy⟩)
      left_inv := fun q ↦ by
        ext x
        have hx := (A.exists_mem_source x).choose_spec; let i := (A.exists_mem_source x).choose
        let hz : (⟨sphericalChartFrame A i x, sphericalChartFrame_mem A hk' hkk' hx⟩ :
            V.dist x) ≠ 0 := fun h0 ↦ sphericalChartFrame_ne_zero A hk0 hx (congrArg Subtype.val h0)
        change (CRQuadraticDifferential.ofLocal hmk' _ _).toFun x = q.toFun x
        dsimp only [CRQuadraticDifferential.ofLocal, sphericalQDCocycleToFun]; split_ifs with h1
        · conv_rhs => rw [eq_smul_lambda10DualOfGenerator_tmul V x (q.toFun x) hz]
          rw [crQD_chart_eval_congr A hk' hkk' q i ((A.chart i).symm.map_source
            ((A.chart i).map_source hx)) hx (pd_left_inv (A.chart i) hx)]
        · exact absurd ((A.chart i).map_source hx) h1
      right_inv := fun c ↦ by
        ext i p; dsimp only [sphericalQDCocycleToFun]; split_ifs with hp
        · have hx := (A.chart i).symm.map_source hp
          dsimp only [CRQuadraticDifferential.ofLocal]
          rw [crQD_eval_chart_smul_dual A hk' hkk' i hx _
              (A.exists_mem_source ((A.chart i).symm p)).choose_spec, pd_right_inv (A.chart i) hp]
          exact (c.cocycle i (A.exists_mem_source ((A.chart i).symm p)).choose p
            ⟨(A.exists_mem_source ((A.chart i).symm p)).choose_spec, hp⟩).symm
        · exact (c.zero_of_notMem i p hp).symm }
/-- Evaluation of `sphericalQDCocycleEquiv` on chart target points. -/
@[simp] theorem sphericalQDCocycleEquiv_apply (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) (hmk' : m ≤ k')
    (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m) (i : ι)
    {p : CRHeisenberg 1} (hp : p ∈ (A.chart i).target) :
    (sphericalQDCocycleEquiv A hk' hkk' hmk' q).toFun i p =
      crQDPointwiseEval (A.inducedCRStructure hk' hkk') ((A.chart i).symm p)
        (q.toFun ((A.chart i).symm p))
        ⟨sphericalChartFrame A i ((A.chart i).symm p),
          sphericalChartFrame_mem A hk' hkk' ((A.chart i).symm.map_source hp)⟩ := by
  classical
  dsimp only [sphericalQDCocycleEquiv, Equiv.coe_fn_mk, sphericalQDCocycleToFun]; split_ifs; rfl
theorem sphericalQDCocycleEquiv_eval_chart (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) (hmk' : m ≤ k')
    (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m) (i : ι) {x : M}
    (hx : x ∈ (A.chart i).source) :
    (sphericalQDCocycleEquiv A hk' hkk' hmk' q).toFun i (A.chart i x) =
      crQDPointwiseEval (A.inducedCRStructure hk' hkk') x (q.toFun x)
        ⟨sphericalChartFrame A i x, sphericalChartFrame_mem A hk' hkk' hx⟩ := by
  rw [sphericalQDCocycleEquiv_apply A hk' hkk' hmk' q i ((A.chart i).map_source hx)]
  exact crQD_chart_eval_congr A hk' hkk' q i
    ((A.chart i).symm.map_source ((A.chart i).map_source hx)) hx (pd_left_inv (A.chart i) hx)
end SphericalQDCocycleSection
end Papers.arxiv_2012_02694
