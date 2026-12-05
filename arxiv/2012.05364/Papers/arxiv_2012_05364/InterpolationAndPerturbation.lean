module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Scarabel, Odo Diekmann, Rossana
   Vermiglio, "Numerical bifurcation analysis of renewal equations via pseudospectral
   approximation", arXiv:2012.05364, https://arxiv.org/abs/2012.05364. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Lagrange
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2012_05364.Defs
public import Papers.arxiv_2012_05364.Discretization
public import Papers.arxiv_2012_05364.Stieltjes
public import Papers.arxiv_2012_05364.Volterra

import PaperLib.Analysis.Convolution.TemporalMultiplier
import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.JacksonRates
import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.ZeroLebesgue
import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Interior Lagrange Interpolation, Volterra Resolvent, and Perturbation Bounds

Formalizes Section 4 (lines 639–666 and 727–791) of `arXiv:2012.05364`:
1. The interior Lagrange interpolation operator `innerInterpOp` (`\mathcal{L}_{M-1}`), its
   Lebesgue constant `innerLebesgueConst` (`\tilde\Lambda_M`), polynomial reproduction for
   degrees `< M`, and the sublinear Lebesgue growth condition `HasSublinearLebesgue` (verified for
   the shifted Chebyshev zero mesh `chebMesh`).
2. Lipschitz uniform interpolation error bounds (eq. (4.6)) for `ℝ` and `ℂ`, the
   operator-norm bound `‖(I - \mathcal{L}_{M-1}) V‖ ≤ C \tilde\Lambda_M / M`, and convergence on
   the generator domain `D(C₀)`.
3. Explicit formula and norm bound for `(I - λ V)⁻¹` on `C([-τ, 0], ℂ)` via
   `oneSubLambdaVolterraInv`.
4. The Banach perturbation bound (eq. (4.13)) for `I - λ \mathcal{L}_{M-1} V`
   uniformly on bounded subsets of `ℂ`, and invertibility of `λ I - D_M` (`λ ∉ spectrum ℂ D_M`).

## Source correspondence

`arXiv:2012.05364`, Section 4, lines 639–666 and 727–791.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Polynomial Topology ENNReal NNReal

namespace Papers.arxiv_2012_05364

private theorem continuous_algebraMap_real (𝕜 : Type*) [RCLike 𝕜] :
    Continuous (algebraMap ℝ 𝕜) := by
  simpa only [RCLike.algebraMap_eq_ofReal] using RCLike.continuous_ofReal

/-! ### Interior Lebesgue Constant and Sublinear Growth Condition -/

section LebesgueConstant

variable {M : ℕ} {τ : ℝ}

private def nodesFinSucc (m : CollocMesh M τ) : Fin ((M - 1) + 1) → ℝ :=
  fun j ↦ m.nodes (j.cast (Nat.sub_add_cancel m.pos))

private theorem injective_nodesFinSucc (m : CollocMesh M τ) :
    Function.Injective (nodesFinSucc m) := fun _ _ hij ↦
  Fin.ext (by simpa [nodesFinSucc] using congrArg Fin.val (m.injective hij))

/-- The interior Lebesgue constant `\tilde\Lambda_M = \max_{\theta \in [-\tau, 0]} \sum_j
|\tilde\ell_j(\theta)|` associated with the interior nodes `m.nodes`. -/
def innerLebesgueConst (m : CollocMesh M τ) : ℝ :=
  Lagrange.lebesgueConstant (-τ) 0 (nodesFinSucc m)

/-- Definitional unfolding of `innerLebesgueConst`. -/
theorem innerLebesgueConst_def (m : CollocMesh M τ) :
    innerLebesgueConst m =
      Lagrange.lebesgueConstant (-τ) 0
        (fun j : Fin ((M - 1) + 1) ↦ m.nodes (j.cast (Nat.sub_add_cancel m.pos))) := by rfl

/-- For any collocation mesh `m`, `1 ≤ innerLebesgueConst m`. -/
theorem one_le_innerLebesgueConst (m : CollocMesh M τ) : 1 ≤ innerLebesgueConst m :=
  Lagrange.one_le_lebesgueConstant (fun _ ↦ m.nodes_mem_Icc _) (injective_nodesFinSucc m)

/-- The interior Lebesgue constant is nonnegative. -/
theorem innerLebesgueConst_nonneg (m : CollocMesh M τ) : 0 ≤ innerLebesgueConst m :=
  zero_le_one.trans (one_le_innerLebesgueConst m)

/-- Sublinear Lebesgue growth hypothesis `\lim_{M → ∞} \tilde\Lambda_M / M = 0`. -/
def HasSublinearLebesgue {τ : ℝ} (seq : ∀ M, 0 < M → CollocMesh M τ) : Prop :=
  Tendsto (fun M ↦ if hM : 0 < M then innerLebesgueConst (seq M hM) / (M : ℝ) else 0)
    atTop (𝓝 0)

/-- Characterization of `HasSublinearLebesgue`. -/
theorem hasSublinearLebesgue_iff {τ : ℝ} (seq : ∀ M, 0 < M → CollocMesh M τ) :
    HasSublinearLebesgue seq ↔
      Tendsto (fun M ↦ if hM : 0 < M then innerLebesgueConst (seq M hM) / (M : ℝ) else 0)
        atTop (𝓝 0) := by rfl

/-- Affine invariance of the Lebesgue constant on `chebMesh`. -/
theorem innerLebesgueConst_chebMesh_eq {M : ℕ} (hM : 0 < M) {τ : ℝ} (hτ : 0 < τ) :
    innerLebesgueConst (chebMesh M hM τ hτ) =
      Lagrange.lebesgueConstant (-1) 1 (Polynomial.Chebyshev.chebyshevZeroNode (M - 1)) := by
  let x := Polynomial.Chebyshev.chebyshevZeroNode (M - 1)
  have hdt : (τ / 2) ≠ 0 := by positivity
  have hnodes : nodesFinSucc (chebMesh M hM τ hτ) = fun k ↦ -τ / 2 + (τ / 2) * x k := by
    ext k; simp only [nodesFinSucc]; dsimp [x]
    rw [chebMesh_apply, Polynomial.Chebyshev.chebyshevZeroNode_def,
      show ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) by exact_mod_cast Nat.sub_add_cancel hM]
    simp only [Fin.val_cast]; ring
  have hle_on : ∀ (t : Set.Icc (-τ) 0) (z : Set.Icc (-1 : ℝ) 1), t.1 = -τ / 2 + (τ / 2) * z.1 →
      Lagrange.lebesgueFunction (-τ) 0 (nodesFinSucc (chebMesh M hM τ hτ)) t =
        Lagrange.lebesgueFunction (-1) 1 x z := fun t z htz ↦ by
    rw [Lagrange.lebesgueFunction_apply, Lagrange.lebesgueFunction_apply, hnodes, htz]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg abs (Lagrange.eval_basis_affine hdt j z.1)
  refine le_antisymm ?_ ?_
  · rw [innerLebesgueConst, Lagrange.lebesgueConstant_def]
    refine (ContinuousMap.norm_le _ (Lagrange.lebesgueConstant_nonneg (-1) 1 x)).mpr fun t ↦ ?_
    have hzmem : (2 / τ) * t.1 + 1 ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by nlinarith [t.2.1, div_mul_cancel₀ 2 hτ.ne', show (0 : ℝ) ≤ 2 / τ by positivity],
        by nlinarith [t.2.2, show (0 : ℝ) ≤ 2 / τ by positivity]⟩
    rw [hle_on t ⟨_, hzmem⟩ (by field_simp [hτ.ne']; ring)]
    simpa [Real.norm_eq_abs, Lagrange.lebesgueConstant_def] using
      ContinuousMap.norm_coe_le_norm (Lagrange.lebesgueFunction (-1) 1 x) ⟨_, hzmem⟩
  · rw [Lagrange.lebesgueConstant_def]
    refine (ContinuousMap.norm_le _ (innerLebesgueConst_nonneg _)).mpr fun z ↦ ?_
    have htmem : -τ / 2 + (τ / 2) * z.1 ∈ Set.Icc (-τ) 0 :=
      ⟨by nlinarith [z.2.1], by nlinarith [z.2.2]⟩
    rw [← hle_on ⟨_, htmem⟩ z rfl]
    simpa [Real.norm_eq_abs, innerLebesgueConst, Lagrange.lebesgueConstant_def] using
      ContinuousMap.norm_coe_le_norm
        (Lagrange.lebesgueFunction (-τ) 0 (nodesFinSucc (chebMesh M hM τ hτ))) ⟨_, htmem⟩

/-- The shifted Chebyshev zero mesh `chebMesh` satisfies `HasSublinearLebesgue`. -/
theorem hasSublinearLebesgue_chebMesh {τ : ℝ} (hτ : 0 < τ) :
    HasSublinearLebesgue (fun M hM ↦ chebMesh M hM τ hτ) := by
  rw [hasSublinearLebesgue_iff]
  have hlog : Tendsto (fun M : ℕ ↦ ((2 / Real.pi) * Real.log (M : ℝ) + 1) / (M : ℝ))
      atTop (𝓝 0) := by
    simpa [mul_div_assoc, add_div] using ((tendsto_const_nhds (x := 2 / Real.pi)).mul
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop)).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog ?_ ?_
  · filter_upwards with M; split_ifs
    · exact div_nonneg (innerLebesgueConst_nonneg _) (Nat.cast_nonneg M)
    · exact le_rfl
  · filter_upwards [eventually_ge_atTop 1] with M hM
    simp only [show 0 < M from hM, ↓reduceDIte]; rw [innerLebesgueConst_chebMesh_eq hM hτ]
    have hle := Polynomial.Chebyshev.lebesgueConstant_chebyshevZeroNode_le (M - 1)
    rw [show ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) by exact_mod_cast Nat.sub_add_cancel hM] at hle
    exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg M)

end LebesgueConstant

/-! ### Interior Lagrange Interpolation Operator `L_{M-1}` -/

section InnerInterpOp

variable {M : ℕ} {τ : ℝ}

private theorem basis_nodesFinSucc_eq (m : CollocMesh M τ) (k : Fin ((M - 1) + 1)) :
    Lagrange.basis Finset.univ (nodesFinSucc m) k =
      innerBasis m (k.cast (Nat.sub_add_cancel m.pos)) := by
  let e : Fin ((M - 1) + 1) ≃ Fin M := finCongr (Nat.sub_add_cancel m.pos)
  rw [innerBasis_def, Lagrange.basis, Lagrange.basis]
  exact Finset.prod_bij (fun i _ ↦ e i)
    (fun i hi ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hi).1 (e.injective h),
      Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun b hb ↦ ⟨e.symm b, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hb).1
      ((e.apply_symm_apply b).symm.trans (congrArg e h)), Finset.mem_univ _⟩,
      e.apply_symm_apply b⟩)
    (fun _ _ ↦ rfl)

private theorem sum_abs_innerBasis_eq (m : CollocMesh M τ) (θ : ℝ) :
    ∑ j : Fin M, |(innerBasis m j).eval θ| =
      ∑ k : Fin ((M - 1) + 1),
        |(Lagrange.basis Finset.univ (nodesFinSucc m) k).eval θ| :=
  (Fintype.sum_equiv (finCongr (Nat.sub_add_cancel m.pos)) _ _
    fun k ↦ by rw [basis_nodesFinSucc_eq m k]; rfl).symm

private def innerInterpLinearMap (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] :
    C(Set.Icc (-τ) 0, 𝕜) →ₗ[𝕜] C(Set.Icc (-τ) 0, 𝕜) where
  toFun f := ⟨fun θ ↦ ∑ j : Fin M, f ⟨m.nodes j, m.nodes_mem_Icc j⟩ *
      algebraMap ℝ 𝕜 ((innerBasis m j).eval θ.1), by
    exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul
      ((continuous_algebraMap_real 𝕜).comp
        ((innerBasis m j).continuous.comp continuous_subtype_val))⟩
  map_add' f g := by ext θ; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by ext θ; simp [mul_assoc, Finset.mul_sum]

/-- Interior Lagrange polynomial interpolation operator `\mathcal{L}_{M-1}` on
`C(Set.Icc (-τ) 0, 𝕜)` associated with the interior collocation nodes `m.nodes`. -/
def innerInterpOp (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] :
    C(Set.Icc (-τ) 0, 𝕜) →L[𝕜] C(Set.Icc (-τ) 0, 𝕜) :=
  (innerInterpLinearMap m 𝕜).mkContinuous (innerLebesgueConst m) fun f ↦ by
    refine (ContinuousMap.norm_le _ (mul_nonneg (innerLebesgueConst_nonneg m)
      (norm_nonneg f))).mpr fun θ ↦ ?_
    change ‖∑ j : Fin M, f ⟨m.nodes j, m.nodes_mem_Icc j⟩ *
      algebraMap ℝ 𝕜 ((innerBasis m j).eval θ.1)‖ ≤ _
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ ↦
      (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _)
        (norm_nonneg _))).trans ?_
    simp_rw [norm_algebraMap', Real.norm_eq_abs]
    rw [← Finset.mul_sum, sum_abs_innerBasis_eq, ← Lagrange.lebesgueFunction_apply, mul_comm]
    refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (norm_nonneg f)
    simpa [Real.norm_eq_abs, innerLebesgueConst, Lagrange.lebesgueConstant_def] using
      ContinuousMap.norm_coe_le_norm (Lagrange.lebesgueFunction (-τ) 0 (nodesFinSucc m)) θ

/-- Pointwise evaluation of `innerInterpOp`. -/
@[simp]
theorem innerInterpOp_apply (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜]
    (f : C(Set.Icc (-τ) 0, 𝕜)) (θ : Set.Icc (-τ) 0) :
    innerInterpOp m 𝕜 f θ =
      ∑ j : Fin M, f ⟨m.nodes j, m.nodes_mem_Icc j⟩ *
        algebraMap ℝ 𝕜 ((innerBasis m j).eval θ.1) := by rfl

/-- Operator norm bound `‖innerInterpOp m 𝕜‖ ≤ innerLebesgueConst m`. -/
theorem norm_innerInterpOp_le (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜] :
    ‖innerInterpOp m 𝕜‖ ≤ innerLebesgueConst m :=
  LinearMap.mkContinuous_norm_le _ (innerLebesgueConst_nonneg m) _

/-- Interpolation property `(innerInterpOp m 𝕜 f)(θ_k) = f(θ_k)` at every interior node. -/
theorem innerInterpOp_node (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜]
    (f : C(Set.Icc (-τ) 0, 𝕜)) (k : Fin M) :
    innerInterpOp m 𝕜 f ⟨m.nodes k, m.nodes_mem_Icc k⟩ = f ⟨m.nodes k, m.nodes_mem_Icc k⟩ := by
  simp [innerInterpOp_apply, eval_innerBasis_node]

/-- Congruence of `innerInterpOp`: functions agreeing at all nodes `m.nodes` have identical
interpolants. -/
theorem innerInterpOp_congr_nodes (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜]
    {f g : C(Set.Icc (-τ) 0, 𝕜)}
    (hfg : ∀ j : Fin M, f ⟨m.nodes j, m.nodes_mem_Icc j⟩ = g ⟨m.nodes j, m.nodes_mem_Icc j⟩) :
    innerInterpOp m 𝕜 f = innerInterpOp m 𝕜 g := by
  ext θ; simp only [innerInterpOp_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hfg j]

/-- Exact polynomial reproduction: `innerInterpOp m 𝕜` fixes real polynomials of degree `< M`
embedded into `C(Set.Icc (-τ) 0, 𝕜)`. -/
theorem innerInterpOp_of_degree_lt (m : CollocMesh M τ) (𝕜 : Type*) [RCLike 𝕜]
    {p : ℝ[X]} (hp : p.natDegree < M) :
    let pC : C(Set.Icc (-τ) 0, 𝕜) :=
      ⟨fun θ ↦ algebraMap ℝ 𝕜 (p.eval θ.1), Continuous.comp (by
        simpa only [RCLike.algebraMap_eq_ofReal] using RCLike.continuous_ofReal)
        (p.continuous.comp continuous_subtype_val)⟩
    innerInterpOp m 𝕜 pC = pC := by
  intro pC
  have hinterp := (Lagrange.eq_interpolate m.injective.injOn (by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp))).symm
  ext θ; simp only [innerInterpOp_apply, pC, ContinuousMap.coe_mk]
  rw [show ∑ j : Fin M, algebraMap ℝ 𝕜 (p.eval (m.nodes j)) *
        algebraMap ℝ 𝕜 ((innerBasis m j).eval θ.1) =
      algebraMap ℝ 𝕜 ((Lagrange.interpolate Finset.univ m.nodes
        (fun j ↦ p.eval (m.nodes j))).eval θ.1) by
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, map_sum]
    simp [map_mul, innerBasis_def], hinterp]

/-- Identification of `innerInterpOp m ℝ` with `Lagrange.nodalProjector`. -/
theorem innerInterpOp_eq_nodalProjector (m : CollocMesh M τ) :
    innerInterpOp m ℝ =
      Lagrange.nodalProjector (-τ) 0
        (fun j : Fin ((M - 1) + 1) ↦ m.nodes (j.cast (Nat.sub_add_cancel m.pos)))
        (fun _ ↦ m.nodes_mem_Icc _) := by
  ext f θ; rw [innerInterpOp_apply, Lagrange.nodalProjector_apply]
  exact (Fintype.sum_equiv (finCongr (Nat.sub_add_cancel m.pos)) _ _ fun k ↦ by
    change f ⟨m.nodes (k.cast _), _⟩ *
      (Lagrange.basis Finset.univ (nodesFinSucc m) k).eval θ.1 = _
    rw [basis_nodesFinSucc_eq m k]; rfl).symm

end InnerInterpOp

/-! ### Lipschitz Interpolation Bounds `\eqref{interp_error_sup}` and `D(C₀)` Convergence -/

section LipschitzError

private theorem bestUniformError_Icc_le_of_lipschitzWith {τ : ℝ} (hτ : 0 < τ) :
    ∃ C > 0, ∀ {M : ℕ}, 0 < M → ∀ (f : C(Set.Icc (-τ) 0, ℝ)) (K : ℝ≥0),
      LipschitzWith K f →
        Polynomial.bestUniformError (-τ) 0 (M - 1) f ≤ C * (K : ℝ) / (M : ℝ) := by
  obtain ⟨C_J, hCJ_pos, hJack⟩ :=
    Polynomial.Chebyshev.exists_bestUniformError_le_of_iteratedDeriv_holder 0 one_pos
  refine ⟨max (C_J * τ) τ, by positivity, fun {M} hM f K hlip ↦ ?_⟩
  rcases Nat.eq_or_lt_of_le hM with rfl | hM_ge2
  · let a₀ : Set.Icc (-τ) 0 := ⟨-τ, Set.left_mem_Icc.mpr (by linarith)⟩
    refine (Polynomial.bestUniformError_le_of_mem_degreeLE f (p := Polynomial.C (f a₀))
      (Polynomial.mem_degreeLE.mpr Polynomial.degree_C_le)).trans ?_
    have hnorm : ‖f - (Polynomial.C (f a₀)).toContinuousMapOn (Set.Icc (-τ) 0)‖ ≤ τ * (K : ℝ) :=
      (ContinuousMap.norm_le _ (mul_nonneg hτ.le K.coe_nonneg)).mpr fun θ ↦ by
        have hdist := hlip.dist_le_mul θ a₀
        rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at hdist
        have hθ : |θ.1 - (-τ)| ≤ τ := by
          rw [abs_of_nonneg (by linarith [θ.2.1])]; linarith [θ.2.2]
        simpa [mul_comm] using hdist.trans (mul_le_mul_of_nonneg_left hθ K.coe_nonneg)
    exact hnorm.trans (by simpa only [Nat.cast_one, div_one] using
      mul_le_mul_of_nonneg_right (le_max_right (C_J * τ) τ) K.coe_nonneg)
  · have hle_Icc : -τ ≤ 0 := by linarith
    let a_map : ℝ → ℝ := fun z ↦ (τ / 2) * (z - 1)
    have ha_mem : ∀ z ∈ Set.Icc (-1 : ℝ) 1, a_map z ∈ Set.Icc (-τ) 0 := fun z hz ↦ by
      dsimp [a_map]; exact ⟨by nlinarith [hz.1, hz.2], by nlinarith [hz.1, hz.2]⟩
    let g : ℝ → ℝ := fun z ↦ f (Set.projIcc (-τ) 0 hle_Icc (a_map z))
    have hg_cont : Continuous g := f.continuous.comp (continuous_projIcc.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))
    let g_cont : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨fun x ↦ g x.1, hg_cont.comp continuous_subtype_val⟩
    have hg_hol : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ z' ∈ Set.Icc (-1 : ℝ) 1,
        |iteratedDerivWithin 0 g (Set.Icc (-1) 1) z -
          iteratedDerivWithin 0 g (Set.Icc (-1) 1) z'| ≤
            ((τ / 2) * (K : ℝ)) * |z - z'| ^ (1 : ℝ) :=
      fun z hz z' hz' ↦ by
        have hd := hlip.dist_le_mul ⟨a_map z, ha_mem z hz⟩ ⟨a_map z', ha_mem z' hz'⟩
        rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, show a_map z - a_map z' =
          (τ / 2) * (z - z') by dsimp [a_map]; ring, abs_mul, abs_of_pos (half_pos hτ)] at hd
        simp only [iteratedDerivWithin_zero, g, Set.projIcc_of_mem hle_Icc (ha_mem _ hz),
          Set.projIcc_of_mem hle_Icc (ha_mem _ hz'), Real.rpow_one]; linarith
    have hJ : Polynomial.bestUniformError (-1) 1 (M - 1) g_cont ≤
        C_J * ((τ / 2) * (K : ℝ)) / ((M - 1 : ℕ) : ℝ) ^ (1 : ℝ) := by
      simpa using hJack g ((τ / 2) * (K : ℝ)) (by positivity)
        (contDiffOn_zero.mpr hg_cont.continuousOn) hg_hol (M - 1) (by omega)
    obtain ⟨q, hq_deg, hq_err⟩ := Polynomial.exists_bestUniformApproximant (-1) 1 (M - 1) g_cont
    let p : ℝ[X] := q.comp (Polynomial.C (2 / τ) * Polynomial.X + 1)
    have hp_deg : p ∈ Polynomial.degreeLE ℝ ((M - 1 : ℕ) : WithBot ℕ) :=
      Polynomial.mem_degreeLE.mpr <| Polynomial.degree_le_natDegree.trans <|
        WithBot.coe_le_coe.mpr <| (Polynomial.natDegree_comp_le (p := q)).trans <| by
          have hlin : (Polynomial.C (2 / τ) * Polynomial.X + 1).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans
              (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
          exact (Nat.mul_le_mul_left _ hlin).trans_eq (mul_one _) |>.trans
            (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hq_deg))
    have hbest_le : Polynomial.bestUniformError (-τ) 0 (M - 1) f ≤
        Polynomial.bestUniformError (-1) 1 (M - 1) g_cont := by
      refine (Polynomial.bestUniformError_le_of_mem_degreeLE f hp_deg).trans ?_
      rw [← hq_err]; refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun θ ↦ ?_
      have hz : (2 / τ) * θ.1 + 1 ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨by nlinarith [θ.2.1, div_mul_cancel₀ 2 hτ.ne', show (0 : ℝ) ≤ 2 / τ by positivity],
          by nlinarith [θ.2.2, show (0 : ℝ) ≤ 2 / τ by positivity]⟩
      have ha_z : a_map ((2 / τ) * θ.1 + 1) = θ.1 := by dsimp [a_map]; field_simp [hτ.ne']; ring
      have hfz : f θ = g_cont ⟨(2 / τ) * θ.1 + 1, hz⟩ := by
        dsimp [g_cont, g]; congr 1
        rw [Set.projIcc_of_mem hle_Icc (by rw [ha_z]; exact θ.2)]; exact Subtype.ext ha_z.symm
      change |f θ - p.eval θ.1| ≤ ‖g_cont - q.toContinuousMapOn (Set.Icc (-1) 1)‖
      rw [hfz, show p.eval θ.1 = q.eval ((2 / τ) * θ.1 + 1) by simp [p, Polynomial.eval_comp]]
      simpa [Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (g_cont - q.toContinuousMapOn (Set.Icc (-1) 1)) ⟨_, hz⟩
    have hM_le : (M : ℝ) ≤ 2 * ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ 2 * (M - 1))
    calc Polynomial.bestUniformError (-τ) 0 (M - 1) f
        ≤ (C_J * (τ / 2) * (K : ℝ)) / ((M - 1 : ℕ) : ℝ) := by
          simpa [Real.rpow_one, mul_assoc] using hbest_le.trans hJ
      _ ≤ (C_J * τ * (K : ℝ)) / (M : ℝ) := by
          rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < M - 1))
            (by positivity : (0 : ℝ) < M)]
          nlinarith [mul_nonneg hCJ_pos.le (mul_nonneg hτ.le K.coe_nonneg)]
      _ ≤ max (C_J * τ) τ * (K : ℝ) / (M : ℝ) := by gcongr; exact le_max_left _ _

private theorem norm_sub_innerInterpOp_real_le_of_lipschitzWith {τ : ℝ} (hτ : 0 < τ) :
    ∃ C > 0, ∀ {M : ℕ} (m : CollocMesh M τ) (f : C(Set.Icc (-τ) 0, ℝ)) (K : ℝ≥0),
      LipschitzWith K f →
        ‖f - innerInterpOp m ℝ f‖ ≤ C * (innerLebesgueConst m / (M : ℝ)) * (K : ℝ) := by
  obtain ⟨C_b, _, hbest⟩ := bestUniformError_Icc_le_of_lipschitzWith hτ
  refine ⟨2 * C_b, by positivity, fun {M} m f K hlip ↦ ?_⟩
  have hquasi : ‖f - innerInterpOp m ℝ f‖ ≤
      (1 + innerLebesgueConst m) * Polynomial.bestUniformError (-τ) 0 (M - 1) f := by
    rw [innerInterpOp_eq_nodalProjector, innerLebesgueConst_def]
    exact Lagrange.norm_sub_nodalProjector_le (fun _ ↦ m.nodes_mem_Icc _)
      (injective_nodesFinSucc m) f
  exact hquasi.trans <| (mul_le_mul (by linarith [one_le_innerLebesgueConst m])
    (hbest m.pos f K hlip) (Polynomial.bestUniformError_nonneg _ _ _ _)
    (mul_nonneg zero_le_two (innerLebesgueConst_nonneg m))).trans_eq (by ring)

/-- Lipschitz uniform interpolation error bound: for `τ > 0`, there exists `C > 0`
(independent of `M`, `m`, `𝕜`, `φ`, and `K`) such that for every `K`-Lipschitz
`φ : C(Set.Icc (-τ) 0, 𝕜)`, `‖φ - innerInterpOp m 𝕜 φ‖ ≤ C * (innerLebesgueConst m / M) * K`. -/
theorem norm_sub_innerInterpOp_le_of_lipschitzWith (τ : ℝ) (hτ : 0 < τ) :
    ∃ C > 0, ∀ {M : ℕ} (m : CollocMesh M τ) {𝕜 : Type*} [RCLike 𝕜]
      (φ : C(Set.Icc (-τ) 0, 𝕜)) (K : ℝ≥0), LipschitzWith K φ →
        ‖φ - innerInterpOp m 𝕜 φ‖ ≤ C * (innerLebesgueConst m / (M : ℝ)) * (K : ℝ) := by
  obtain ⟨C_r, _, hreal⟩ := norm_sub_innerInterpOp_real_le_of_lipschitzWith hτ
  refine ⟨2 * C_r, by positivity, fun {M} m {𝕜} _ φ K hlip ↦ ?_⟩
  let φ_re : C(Set.Icc (-τ) 0, ℝ) :=
    ⟨fun θ ↦ RCLike.re (φ θ), RCLike.continuous_re.comp φ.continuous⟩
  let φ_im : C(Set.Icc (-τ) 0, ℝ) :=
    ⟨fun θ ↦ RCLike.im (φ θ), RCLike.continuous_im.comp φ.continuous⟩
  have hlip_re : LipschitzWith K φ_re := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, ← Real.norm_eq_abs]; dsimp [φ_re]; rw [← map_sub]
    exact (RCLike.norm_re_le_norm _).trans (by simpa [dist_eq_norm] using hlip.dist_le_mul x y)
  have hlip_im : LipschitzWith K φ_im := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, ← Real.norm_eq_abs]; dsimp [φ_im]; rw [← map_sub]
    exact (RCLike.norm_im_le_norm _).trans (by simpa [dist_eq_norm] using hlip.dist_le_mul x y)
  have hsplit (θ : Set.Icc (-τ) 0) : (φ - innerInterpOp m 𝕜 φ) θ =
      algebraMap ℝ 𝕜 ((φ_re - innerInterpOp m ℝ φ_re) θ) +
        algebraMap ℝ 𝕜 ((φ_im - innerInterpOp m ℝ φ_im) θ) * (RCLike.I : 𝕜) := by
    have hterm (j : Fin M) : φ ⟨m.nodes j, m.nodes_mem_Icc j⟩ *
        algebraMap ℝ 𝕜 ((innerBasis m j).eval θ.1) =
        algebraMap ℝ 𝕜 (RCLike.re (φ ⟨m.nodes j, m.nodes_mem_Icc j⟩) *
          (innerBasis m j).eval θ.1) + algebraMap ℝ 𝕜 (RCLike.im
          (φ ⟨m.nodes j, m.nodes_mem_Icc j⟩) * (innerBasis m j).eval θ.1) * (RCLike.I : 𝕜) := by
      conv_lhs => rw [← RCLike.re_add_im (φ ⟨m.nodes j, m.nodes_mem_Icc j⟩)]
      simp only [RCLike.algebraMap_eq_ofReal, map_mul]; ring
    have hL : innerInterpOp m 𝕜 φ θ = algebraMap ℝ 𝕜 (innerInterpOp m ℝ φ_re θ) +
        algebraMap ℝ 𝕜 (innerInterpOp m ℝ φ_im θ) * (RCLike.I : 𝕜) := by
      simp only [innerInterpOp_apply, φ_re, φ_im, ContinuousMap.coe_mk, Algebra.algebraMap_self,
        RingHom.id_apply]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum]
    simp only [ContinuousMap.sub_apply, hL, map_sub]
    conv_lhs => rw [← RCLike.re_add_im (φ θ)]
    simp only [RCLike.algebraMap_eq_ofReal, φ_re, φ_im, ContinuousMap.coe_mk]; ring
  have hnorm_I : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
    have : ‖(RCLike.I : 𝕜)‖ ^ 2 ≤ 1 := by
      rw [sq, ← norm_mul]; rcases RCLike.I_mul_I (K := 𝕜) with h | h <;> simp [h]
    nlinarith [norm_nonneg (RCLike.I : 𝕜)]
  refine (ContinuousMap.norm_le _
    (by have := innerLebesgueConst_nonneg m; positivity)).mpr fun θ ↦ ?_
  rw [hsplit θ]; refine (norm_add_le _ _).trans ?_
  have h1 := (ContinuousMap.norm_coe_le_norm _ θ).trans (hreal m φ_re K hlip_re)
  have h2 := (ContinuousMap.norm_coe_le_norm _ θ).trans (hreal m φ_im K hlip_im)
  rw [norm_algebraMap', norm_mul, norm_algebraMap']
  nlinarith [norm_nonneg ((φ_im - innerInterpOp m ℝ φ_im) θ)]

/-- Operator norm bound `‖(I - \mathcal{L}_{M-1}) V‖ ≤ C \tilde\Lambda_M / M`. -/
theorem norm_comp_sub_innerInterpOp_volterraCont_le (τ : ℝ) [hτ : Fact (0 < τ)] :
    ∃ C > 0, ∀ {M : ℕ} (m : CollocMesh M τ) {𝕜 : Type*} [RCLike 𝕜],
      ‖(1 - innerInterpOp m 𝕜).comp (volterraCont τ 𝕜)‖ ≤
        C * (innerLebesgueConst m / (M : ℝ)) := by
  obtain ⟨C, hC_pos, hbound⟩ := norm_sub_innerInterpOp_le_of_lipschitzWith τ hτ.out
  refine ⟨C, hC_pos, fun {M} m {𝕜} _ ↦ ContinuousLinearMap.opNorm_le_bound _
    (by have := innerLebesgueConst_nonneg m; positivity) fun φ ↦ ?_⟩
  change ‖volterraCont τ 𝕜 φ - innerInterpOp m 𝕜 (volterraCont τ 𝕜 φ)‖ ≤ _
  simpa using hbound m (volterraCont τ 𝕜 φ) ‖φ‖₊ (lipschitzWith_volterraCont φ)

/-- Any continuous function on `[-τ, 0]` agreeing with `volterraNBV τ 𝕜 η` is `‖η‖`-Lipschitz. -/
theorem lipschitzWith_of_volterraNBV {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
    {η : NBVFun τ 𝕜} {φ : C(Set.Icc (-τ) 0, 𝕜)}
    (hφ : ∀ θ : Set.Icc (-τ) 0, φ θ = volterraNBV τ 𝕜 η θ.1) :
    LipschitzWith ‖η‖₊ φ := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, hφ x, hφ y, volterraNBV_apply, volterraNBV_apply,
    volterraFun_of_mem x.2, volterraFun_of_mem y.2]
  have hi : ∀ a ∈ Set.Icc (-τ) 0, IntervalIntegrable η volume 0 a := fun a ha ↦
    η.intervalIntegrable.mono_set (by
      rw [Set.uIcc_of_le (neg_nonpos.mpr hτ.out.le)]
      exact Set.uIcc_subset_Icc (Set.right_mem_Icc.mpr (by linarith [hτ.out])) ha)
  rw [intervalIntegral.integral_symm 0 x.1, intervalIntegral.integral_symm 0 y.1,
    neg_neg, neg_neg, intervalIntegral.integral_interval_sub_left (hi x.1 x.2) (hi y.1 y.2)]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦
    η.norm_apply_le_norm s).trans_eq (by rw [coe_nnNorm, Subtype.dist_eq, Real.dist_eq])

/-- Interpolation error estimate on `D(C₀)`: for `ψ = V η` with `η ∈ NBV`,
`‖ψ|_{[-τ,0]} - \mathcal{L}_{M-1} ψ|_{[-τ,0]}‖ ≤ C (\tilde\Lambda_M / M) ‖η‖_{NBV}`. -/
theorem norm_sub_innerInterpOp_volterraNBV_le (τ : ℝ) [hτ : Fact (0 < τ)] :
    ∃ C > 0, ∀ {M : ℕ} (m : CollocMesh M τ) {𝕜 : Type*} [RCLike 𝕜] (η : NBVFun τ 𝕜)
      (φ : C(Set.Icc (-τ) 0, 𝕜)),
      (∀ θ : Set.Icc (-τ) 0, φ θ = volterraNBV τ 𝕜 η θ.1) →
        ‖φ - innerInterpOp m 𝕜 φ‖ ≤ C * (innerLebesgueConst m / (M : ℝ)) * ‖η‖ :=
  let ⟨C, hC_pos, hbound⟩ := norm_sub_innerInterpOp_le_of_lipschitzWith τ hτ.out
  ⟨C, hC_pos, fun {M} m {𝕜} _ η φ hφ ↦ by
    simpa using hbound m φ ‖η‖₊ (lipschitzWith_of_volterraNBV hφ)⟩

/-- Convergence `‖φ - \mathcal{L}_{M-1} φ‖ → 0` for `φ` coming from `D(C₀)` under the
sublinear Lebesgue hypothesis `HasSublinearLebesgue`. -/
theorem tendsto_innerInterpOp_of_mem_C0Domain {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hτ : Fact (0 < τ)]
    {seq : ∀ M, 0 < M → CollocMesh M τ} (hseq : HasSublinearLebesgue seq)
    {ψ : NBVFun τ 𝕜} (hψ : ψ ∈ C0Domain τ 𝕜) {φ : C(Set.Icc (-τ) 0, 𝕜)}
    (hφ : ∀ θ : Set.Icc (-τ) 0, φ θ = ψ θ.1) :
    Tendsto (fun M ↦ if hM : 0 < M then ‖φ - innerInterpOp (seq M hM) 𝕜 φ‖ else 0)
      atTop (𝓝 0) := by
  obtain ⟨η, rfl⟩ := (mem_C0Domain_iff _).mp hψ
  obtain ⟨C, _, hbound⟩ := norm_sub_innerInterpOp_volterraNBV_le τ
  have hlim : Tendsto (fun M ↦ (C * ‖η‖) *
      (if hM : 0 < M then innerLebesgueConst (seq M hM) / (M : ℝ) else 0)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C * ‖η‖)).mul hseq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun M ↦ by dsimp only; split_ifs <;> [exact norm_nonneg _; exact le_rfl]) fun M ↦ by
    dsimp only; split_ifs with hM
    · exact (hbound (seq M hM) η φ hφ).trans_eq (by ring)
    · rw [mul_zero]

end LipschitzError

/-! ### Explicit Inverse `(I - λ V)⁻¹` and Norm Bound -/

section VolterraResolvent

private def extIcc {τ : ℝ} (hτ : 0 < τ) {𝕜 : Type*} [TopologicalSpace 𝕜]
    (ζ : C(Set.Icc (-τ) 0, 𝕜)) (s : ℝ) : 𝕜 := ζ (Set.projIcc (-τ) 0 (by linarith) s)

private theorem continuous_extIcc {τ : ℝ} (hτ : 0 < τ) {𝕜 : Type*} [TopologicalSpace 𝕜]
    (ζ : C(Set.Icc (-τ) 0, 𝕜)) : Continuous (extIcc hτ ζ) :=
  ζ.continuous.comp continuous_projIcc

private theorem hasDerivAt_integral_to_zero {g : ℝ → ℂ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ s in t..0, g s) (-g x) x :=
  ((intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).neg).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ intervalIntegral.integral_symm 0 t)

private def invTailFun {τ : ℝ} (hτ : 0 < τ) (lam : ℂ) (ζ : C(Set.Icc (-τ) 0, ℂ)) (x : ℝ) : ℂ :=
  ∫ s in x..0, Complex.exp (lam * ((x : ℂ) - (s : ℂ))) * extIcc hτ ζ s

private theorem invTailFun_eq_mul {τ : ℝ} (hτ : 0 < τ) (lam : ℂ) (ζ : C(Set.Icc (-τ) 0, ℂ))
    (x : ℝ) : invTailFun hτ lam ζ x = Complex.exp (lam * (x : ℂ)) *
      ∫ s in x..0, Complex.exp (-lam * (s : ℂ)) * extIcc hτ ζ s := by
  rw [invTailFun, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring

private theorem hasDerivAt_invTailFun {τ : ℝ} (hτ : 0 < τ) (lam : ℂ)
    (ζ : C(Set.Icc (-τ) 0, ℂ)) (x : ℝ) :
    HasDerivAt (invTailFun hτ lam ζ) (lam * invTailFun hτ lam ζ x - extIcc hτ ζ x) x := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (-lam * (s : ℂ)) * extIcc hτ ζ s
  have hg : Continuous g := (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).mul (continuous_extIcc hτ ζ)
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)))
      (Complex.exp (lam * (x : ℂ)) * lam) x :=
    (by simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul lam :
      HasDerivAt (fun t : ℝ ↦ lam * (t : ℂ)) lam x).cexp
  have hmul := (hexp.mul (hasDerivAt_integral_to_zero hg x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ invTailFun_eq_mul hτ lam ζ t)
  refine hmul.congr_deriv ?_
  have hexp1 : Complex.exp (lam * (x : ℂ)) * Complex.exp (-lam * (x : ℂ)) = 1 := by
    rw [← Complex.exp_add, show lam * (x : ℂ) + -lam * (x : ℂ) = 0 by ring, Complex.exp_zero]
  rw [invTailFun_eq_mul hτ lam ζ x]; dsimp [g]; linear_combination -(extIcc hτ ζ x) * hexp1

private theorem continuous_invTailFun {τ : ℝ} (hτ : 0 < τ) (lam : ℂ) (ζ : C(Set.Icc (-τ) 0, ℂ)) :
    Continuous (invTailFun hτ lam ζ) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_invTailFun hτ lam ζ x).continuousAt

private theorem integrable_exp_extIcc {τ : ℝ} (hτ : 0 < τ) (lam : ℂ) (ζ : C(Set.Icc (-τ) 0, ℂ))
    (a b : ℝ) : IntervalIntegrable (fun s ↦ Complex.exp (lam * ((a : ℂ) - s)) * extIcc hτ ζ s)
      volume a b :=
  ((Complex.continuous_exp.comp (continuous_const.mul (continuous_const.sub
    Complex.continuous_ofReal))).mul (continuous_extIcc hτ ζ)).intervalIntegrable a b

private def oneSubLambdaVolterraInvLM (τ : ℝ) (lam : ℂ) [hτ : Fact (0 < τ)] :
    C(Set.Icc (-τ) 0, ℂ) →ₗ[ℂ] C(Set.Icc (-τ) 0, ℂ) where
  toFun ζ := ⟨fun θ ↦ ζ θ - lam * invTailFun hτ.out lam ζ θ.1,
    ζ.continuous.sub (continuous_const.mul ((continuous_invTailFun hτ.out lam ζ).comp
      continuous_subtype_val))⟩
  map_add' ζ₁ ζ₂ := by
    ext θ; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, invTailFun]
    rw [show (fun s : ℝ ↦ Complex.exp (lam * ((θ.1 : ℂ) - s)) * extIcc hτ.out (ζ₁ + ζ₂) s) =
        fun s : ℝ ↦ Complex.exp (lam * ((θ.1 : ℂ) - s)) * extIcc hτ.out ζ₁ s +
          Complex.exp (lam * ((θ.1 : ℂ) - s)) * extIcc hτ.out ζ₂ s from
      funext fun s ↦ by simp [extIcc, mul_add],
      intervalIntegral.integral_add (integrable_exp_extIcc hτ.out lam ζ₁ θ.1 0)
        (integrable_exp_extIcc hτ.out lam ζ₂ θ.1 0)]; ring
  map_smul' c ζ := by
    ext θ; simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, invTailFun]
    rw [show (fun s : ℝ ↦ Complex.exp (lam * ((θ.1 : ℂ) - s)) * extIcc hτ.out (c • ζ) s) =
      fun s : ℝ ↦ c * (Complex.exp (lam * ((θ.1 : ℂ) - s)) * extIcc hτ.out ζ s) from
      funext fun s ↦ by simp [extIcc]; ring, intervalIntegral.integral_const_mul]; ring

/-- Explicit inverse `(I - λ V)⁻¹` on `C(Set.Icc (-τ) 0, ℂ)` defined by
`ζ ↦ (θ ↦ ζ θ - λ ∫_θ^0 exp(λ(θ - s)) ζ(s) ds)`. -/
def oneSubLambdaVolterraInv (τ : ℝ) (lam : ℂ) [hτ : Fact (0 < τ)] :
    C(Set.Icc (-τ) 0, ℂ) →L[ℂ] C(Set.Icc (-τ) 0, ℂ) :=
  (oneSubLambdaVolterraInvLM τ lam).mkContinuous (1 + ‖lam‖ * expInt τ lam.re) fun ζ ↦ by
    have hexp_nn := expInt_nonneg hτ.out.le lam.re
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun θ ↦ ?_
    change ‖ζ θ - lam * invTailFun hτ.out lam ζ θ.1‖ ≤ _
    have hc3 : Continuous (fun u : ℝ ↦ Real.exp (-u * lam.re)) :=
      Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)
    have h12 : ‖invTailFun hτ.out lam ζ θ.1‖ ≤
        ∫ s in θ.1..0, Real.exp (-(s - θ.1) * lam.re) * ‖ζ‖ := by
      rw [invTailFun, intervalIntegral.integral_of_le θ.2.2]
      refine (norm_integral_le_integral_norm _).trans (by
        rw [← intervalIntegral.integral_of_le θ.2.2]
        exact intervalIntegral.integral_mono_on θ.2.2
          (integrable_exp_extIcc hτ.out lam ζ θ.1 0).norm
          (((Real.continuous_exp.comp ((continuous_id.sub continuous_const).neg.mul
            continuous_const)).mul continuous_const).intervalIntegrable _ _) fun s _ ↦ by
          rw [norm_mul, Complex.norm_exp, show (lam * ((θ.1 : ℂ) - (s : ℂ))).re =
            -(s - θ.1) * lam.re by simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
              Complex.sub_im, Complex.ofReal_im, sub_zero, mul_zero]; ring]
          exact mul_le_mul_of_nonneg_left (ζ.norm_coe_le_norm _) (Real.exp_pos _).le)
    have h3 : ∫ s in θ.1..0, Real.exp (-(s - θ.1) * lam.re) * ‖ζ‖ =
        ‖ζ‖ * ∫ u in (0 : ℝ)..(-θ.1), Real.exp (-u * lam.re) := by
      rw [intervalIntegral.integral_mul_const, mul_comm,
        intervalIntegral.integral_comp_sub_right (fun u ↦ Real.exp (-u * lam.re)) θ.1,
        sub_self, zero_sub]
    have h4 : ∫ u in (0 : ℝ)..(-θ.1), Real.exp (-u * lam.re) ≤ expInt τ lam.re := by
      have := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hc3.intervalIntegrable 0 (-θ.1)) (hc3.intervalIntegrable (-θ.1) τ)
      have : 0 ≤ ∫ u in (-θ.1)..τ, Real.exp (-u * lam.re) :=
        intervalIntegral.integral_nonneg (by linarith [θ.2.1]) fun _ _ ↦ (Real.exp_pos _).le
      rw [expInt_def]; linarith
    have hint_le := h12.trans (h3.trans_le (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)))
    have hsub := norm_sub_le (ζ θ) (lam * invTailFun hτ.out lam ζ θ.1)
    rw [norm_mul] at hsub; have := ζ.norm_coe_le_norm θ; nlinarith [norm_nonneg lam]

/-- Pointwise evaluation formula for `oneSubLambdaVolterraInv`. -/
@[simp]
theorem oneSubLambdaVolterraInv_apply (τ : ℝ) (lam : ℂ) [hτ : Fact (0 < τ)]
    (ζ : C(Set.Icc (-τ) 0, ℂ)) (θ : Set.Icc (-τ) 0) :
    oneSubLambdaVolterraInv τ lam ζ θ =
      ζ θ - lam * ∫ s in θ.1..0, Complex.exp (lam * ((θ.1 : ℂ) - s)) *
        ζ (Set.projIcc (-τ) 0 (by linarith [hτ.out]) s) := by rfl

/-- Operator norm bound `‖(I - λ V)⁻¹‖ ≤ 1 + ‖λ‖ * expInt τ (Re λ)`. -/
theorem norm_oneSubLambdaVolterraInv_le (τ : ℝ) (lam : ℂ) [hτ : Fact (0 < τ)] :
    ‖oneSubLambdaVolterraInv τ lam‖ ≤ 1 + ‖lam‖ * expInt τ lam.re :=
  LinearMap.mkContinuous_norm_le _
    (add_nonneg zero_le_one (mul_nonneg (norm_nonneg _) (expInt_nonneg hτ.out.le _))) _

/-- Split-case norm bound (Section 4, lines 753–759) for `(I - λ V)⁻¹`. -/
theorem norm_oneSubLambdaVolterraInv_le_split (τ : ℝ) (lam : ℂ) [hτ : Fact (0 < τ)] :
    ‖oneSubLambdaVolterraInv τ lam‖ ≤
      if lam.re = 0 then 1 + τ * ‖lam‖
      else 1 + ‖lam‖ * ((1 - Real.exp (-τ * lam.re)) / lam.re) := by
  have hle := norm_oneSubLambdaVolterraInv_le τ lam
  split_ifs with hre
  · rw [hre, expInt_zero] at hle; linarith
  · rwa [expInt_eq_div τ hre] at hle

/-- Right-composition inverse identity `(I - λ V) ∘ (I - λ V)⁻¹ = I`. -/
theorem comp_oneSubLambdaVolterraInv (τ : ℝ) (lam : ℂ) [hτ : Fact (0 < τ)] :
    (1 - lam • volterraCont τ ℂ).comp (oneSubLambdaVolterraInv τ lam) = 1 := by
  ext ζ θ
  simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, smul_apply,
    ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, volterraCont_apply,
    volterraContOp_apply_mem _ θ.2]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ -invTailFun hτ.out lam ζ t)
    (f' := fun s ↦ extIcc hτ.out ζ s - lam * invTailFun hτ.out lam ζ s)
    (fun s _ ↦ ((hasDerivAt_invTailFun hτ.out lam ζ s).neg).congr_deriv (by ring))
    (((continuous_extIcc hτ.out ζ).sub (continuous_const.mul
      (continuous_invTailFun hτ.out lam ζ))).intervalIntegrable θ.1 0)
  rw [show invTailFun hτ.out lam ζ 0 = 0 by simp [invTailFun],
    neg_zero, zero_sub, neg_neg] at hftc
  have hcongr : ∫ s in θ.1..0, (oneSubLambdaVolterraInv τ lam ζ)
        (Set.projIcc (-τ) 0 (by linarith [hτ.out]) s) =
      ∫ s in θ.1..0, (extIcc hτ.out ζ s - lam * invTailFun hτ.out lam ζ s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      have hs_mem := Set.uIcc_subset_Icc θ.2 (Set.right_mem_Icc.mpr (by linarith [hτ.out])) hs
      rw [oneSubLambdaVolterraInv_apply]; dsimp [extIcc, invTailFun]
      rw [Set.projIcc_of_mem (by linarith [hτ.out]) hs_mem]
  rw [hcongr, hftc, oneSubLambdaVolterraInv_apply]
  change (ζ θ - lam * invTailFun hτ.out lam ζ θ.1) - lam * (-invTailFun hτ.out lam ζ θ.1) = ζ θ
  ring

/-- Left-composition inverse identity `(I - λ V)⁻¹ ∘ (I - λ V) = I`. -/
theorem oneSubLambdaVolterraInv_comp (τ : ℝ) (lam : ℂ) [hτ : Fact (0 < τ)] :
    (oneSubLambdaVolterraInv τ lam).comp (1 - lam • volterraCont τ ℂ) = 1 := by
  ext φ θ
  simp only [ContinuousLinearMap.comp_apply, oneSubLambdaVolterraInv_apply, sub_apply,
    one_apply_eq_self, smul_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    smul_eq_mul, volterraCont_apply, volterraContOp_apply_mem _ θ.2]
  let Vtail : ℝ → ℂ := fun t ↦ ∫ s in t..0, extIcc hτ.out φ s
  have hV_deriv := hasDerivAt_integral_to_zero (continuous_extIcc hτ.out φ)
  let u : ℝ → ℂ := fun t ↦ Complex.exp (lam * ((θ.1 : ℂ) - (t : ℂ))) * Vtail t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ -u t)
    (f' := fun s ↦ Complex.exp (lam * ((θ.1 : ℂ) - (s : ℂ))) *
      (extIcc hτ.out φ s + lam * Vtail s))
    (fun s _ ↦ ((show HasDerivAt (fun t : ℝ ↦ lam * ((θ.1 : ℂ) - (t : ℂ))) (-lam) s by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_sub
        (θ.1 : ℂ)).const_mul lam).cexp.mul (hV_deriv s)).neg.congr_deriv (by ring))
    (((Complex.continuous_exp.comp (continuous_const.mul (continuous_const.sub
      Complex.continuous_ofReal))).mul ((continuous_extIcc hτ.out φ).add
      (continuous_const.mul (continuous_iff_continuousAt.mpr fun t ↦
        (hV_deriv t).continuousAt)))).intervalIntegrable θ.1 0)
  rw [show u 0 = 0 by simp [u, Vtail], show u θ.1 = Vtail θ.1 by simp [u],
    neg_zero, zero_sub, neg_neg] at hftc
  have hcongr : ∫ s in θ.1..0, Complex.exp (lam * ((θ.1 : ℂ) - s)) *
      ((φ (Set.projIcc (-τ) 0 (by linarith [hτ.out]) s)) -
        lam * volterraContOp τ ℂ φ (Set.projIcc (-τ) 0 (by linarith [hτ.out]) s)) =
      ∫ s in θ.1..0, Complex.exp (lam * ((θ.1 : ℂ) - (s : ℂ))) *
        (extIcc hτ.out φ s + lam * Vtail s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      have hs_mem := Set.uIcc_subset_Icc θ.2 (Set.right_mem_Icc.mpr (by linarith [hτ.out])) hs
      rw [volterraContOp_apply_mem _ (Set.projIcc _ _ _ _).2]; dsimp [extIcc, Vtail]
      rw [Set.projIcc_of_mem (by linarith [hτ.out]) hs_mem]; ring
  rw [hcongr, hftc]; change (φ θ - lam * (-Vtail θ.1)) - lam * Vtail θ.1 = φ θ; ring

/-- Continuous linear equivalence `I - λ V : C([-τ, 0], ℂ) ≃L[ℂ] C([-τ, 0], ℂ)`. -/
def oneSubLambdaVolterraCLE (τ : ℝ) (lam : ℂ) [Fact (0 < τ)] :
    C(Set.Icc (-τ) 0, ℂ) ≃L[ℂ] C(Set.Icc (-τ) 0, ℂ) :=
  let fwd : C(Set.Icc (-τ) 0, ℂ) →L[ℂ] C(Set.Icc (-τ) 0, ℂ) := 1 - lam • volterraCont τ ℂ
  { toFun := fwd, map_add' := fwd.map_add, map_smul' := fwd.map_smul,
    invFun := oneSubLambdaVolterraInv τ lam, continuous_toFun := fwd.continuous,
    continuous_invFun := (oneSubLambdaVolterraInv τ lam).continuous,
    left_inv φ := DFunLike.congr_fun (oneSubLambdaVolterraInv_comp τ lam) φ,
    right_inv ζ := DFunLike.congr_fun (comp_oneSubLambdaVolterraInv τ lam) ζ }

/-- Coercion of `oneSubLambdaVolterraCLE` to `ContinuousLinearMap` equals `1 - λ • V`. -/
@[simp]
theorem coe_oneSubLambdaVolterraCLE (τ : ℝ) (lam : ℂ) [hτ : Fact (0 < τ)] :
    (oneSubLambdaVolterraCLE τ lam : C(Set.Icc (-τ) 0, ℂ) →L[ℂ] C(Set.Icc (-τ) 0, ℂ)) =
      1 - lam • volterraCont τ ℂ := by ext; rfl

/-- Coercion of `(oneSubLambdaVolterraCLE τ lam).symm` equals `oneSubLambdaVolterraInv`. -/
@[simp]
theorem coe_oneSubLambdaVolterraCLE_symm (τ : ℝ) (lam : ℂ) [hτ : Fact (0 < τ)] :
    ((oneSubLambdaVolterraCLE τ lam).symm : C(Set.Icc (-τ) 0, ℂ) →L[ℂ] C(Set.Icc (-τ) 0, ℂ)) =
      oneSubLambdaVolterraInv τ lam := by ext; rfl

end VolterraResolvent

/-! ### Banach Perturbation Bound `\eqref{bound_discr}` and `λI - D_M` Invertibility -/

section PerturbationAndInvertibility

/-- Discretized Volterra perturbation operator `I - λ \mathcal{L}_{M-1} V` on
`C(Set.Icc (-τ) 0, ℂ)`. -/
def perturbationOp {M : ℕ} {τ : ℝ} [Fact (0 < τ)] (m : CollocMesh M τ) (lam : ℂ) :
    C(Set.Icc (-τ) 0, ℂ) →L[ℂ] C(Set.Icc (-τ) 0, ℂ) :=
  1 - lam • (innerInterpOp m ℂ).comp (volterraCont τ ℂ)

/-- Definitional formula for `perturbationOp`. -/
theorem perturbationOp_def {M : ℕ} {τ : ℝ} [hτ : Fact (0 < τ)] (m : CollocMesh M τ) (lam : ℂ) :
    perturbationOp m lam = 1 - lam • (innerInterpOp m ℂ).comp (volterraCont τ ℂ) := by rfl

/-- Pointwise evaluation of `perturbationOp`. -/
@[simp]
theorem perturbationOp_apply {M : ℕ} {τ : ℝ} [hτ : Fact (0 < τ)] (m : CollocMesh M τ)
    (lam : ℂ) (φ : C(Set.Icc (-τ) 0, ℂ)) :
    perturbationOp m lam φ = φ - lam • innerInterpOp m ℂ (volterraCont τ ℂ φ) := by rfl

private theorem perturbationOp_eq_comp {M : ℕ} {τ : ℝ} [hτ : Fact (0 < τ)]
    (m : CollocMesh M τ) (lam : ℂ) :
    let G := -((oneSubLambdaVolterraInv τ lam).comp
      (lam • ((1 - innerInterpOp m ℂ).comp (volterraCont τ ℂ))))
    perturbationOp m lam = (1 - lam • volterraCont τ ℂ).comp (1 - G) := by
  intro G
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_neg,
    ← ContinuousLinearMap.comp_assoc, comp_oneSubLambdaVolterraInv]
  ext φ θ; simp [perturbationOp_def]; ring

/-- Uniform Banach perturbation bound: for any bounded subset `B ⊂ ℂ` and mesh sequence
satisfying `HasSublinearLebesgue`, there exists `M₀ : ℕ` such that for all `M ≥ M₀` (`0 < M`)
and `λ ∈ B`, `perturbationOp (seq M hM) λ` is invertible as a continuous linear equivalence with
inverse norm at most `2 * (1 + ‖λ‖ * expInt τ (Re λ))`. -/
theorem exists_uniform_perturbation_bound {τ : ℝ} [hτ : Fact (0 < τ)]
    {seq : ∀ M, 0 < M → CollocMesh M τ} (hseq : HasSublinearLebesgue seq)
    {B : Set ℂ} (hB : Bornology.IsBounded B) :
    ∃ M₀ : ℕ, ∀ (M : ℕ) (hM : 0 < M), M₀ ≤ M → ∀ lam ∈ B,
      ∃ e : C(Set.Icc (-τ) 0, ℂ) ≃L[ℂ] C(Set.Icc (-τ) 0, ℂ),
        (e : C(Set.Icc (-τ) 0, ℂ) →L[ℂ] C(Set.Icc (-τ) 0, ℂ)) =
          perturbationOp (seq M hM) lam ∧
        ‖(e.symm : C(Set.Icc (-τ) 0, ℂ) →L[ℂ] C(Set.Icc (-τ) 0, ℂ))‖ ≤
          2 * (1 + ‖lam‖ * expInt τ lam.re) := by
  have : CompactSpace (Set.Icc (-τ) 0) := isCompact_iff_compactSpace.mp isCompact_Icc
  let κ : ℂ → ℝ := fun lam ↦ ‖lam‖ * (1 + ‖lam‖ * expInt τ lam.re)
  obtain ⟨R₀, hR₀⟩ := (hB.isCompact_closure.bddAbove_image (continuous_norm.mul
    (continuous_const.add (continuous_norm.mul ((continuous_expInt τ).comp
      Complex.continuous_re)))).continuousOn).exists_ge 0
  let R : ℝ := max R₀ 1; have hR_pos : 0 < R := by positivity
  obtain ⟨C_V, hCV_pos, hV⟩ := norm_comp_sub_innerInterpOp_volterraCont_le τ
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hseq) (1 / (2 * C_V * R)) (by positivity)
  refine ⟨M₀, fun M hM hMM₀ lam hlam ↦ ?_⟩
  let m := seq M hM
  let G : C(Set.Icc (-τ) 0, ℂ) →L[ℂ] C(Set.Icc (-τ) 0, ℂ) :=
    -((oneSubLambdaVolterraInv τ lam).comp
      (lam • ((1 - innerInterpOp m ℂ).comp (volterraCont τ ℂ))))
  have hseq_lt : innerLebesgueConst m / (M : ℝ) < 1 / (2 * C_V * R) := by
    have hm := hM₀ M hMM₀; simp only [hM, ↓reduceDIte, Real.dist_eq, sub_zero] at hm
    rwa [abs_of_nonneg (div_nonneg (innerLebesgueConst_nonneg m) (Nat.cast_nonneg M))] at hm
  have hexp_nn := expInt_nonneg hτ.out.le lam.re
  have hG_norm : ‖G‖ ≤ 1 / 2 := by
    have hcomp : ‖G‖ ≤ κ lam * C_V * (innerLebesgueConst m / (M : ℝ)) := by
      have hbd : ‖G‖ ≤
          (1 + ‖lam‖ * expInt τ lam.re) * (‖lam‖ * (C_V * (innerLebesgueConst m / (M : ℝ)))) :=
        (norm_neg _).trans_le <| (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
          mul_le_mul (norm_oneSubLambdaVolterraInv_le τ lam)
            ((norm_smul lam _).trans_le (mul_le_mul_of_nonneg_left (hV m (𝕜 := ℂ))
              (norm_nonneg _))) (norm_nonneg _) (by positivity)
      exact hbd.trans_eq (by dsimp [κ]; ring)
    have hκ_bd : κ lam ≤ R := (hR₀.2 _ ⟨lam, subset_closure hlam, rfl⟩).trans (le_max_left _ _)
    exact hcomp.trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ_bd
      hCV_pos.le) (div_nonneg (innerLebesgueConst_nonneg m) (Nat.cast_nonneg M))).trans <|
      (mul_le_mul_of_nonneg_left hseq_lt.le (mul_nonneg hR_pos.le hCV_pos.le)).trans_eq
        (by field_simp [hCV_pos.ne', hR_pos.ne'])
  have hG_lt : ‖G‖ < 1 := hG_norm.trans_lt (by norm_num)
  let e := (ContinuousLinearMap.oneSubCLE G hG_lt).trans (oneSubLambdaVolterraCLE τ lam)
  refine ⟨e, ?_, ?_⟩
  · rw [show (e : C(Set.Icc (-τ) 0, ℂ) →L[ℂ] C(Set.Icc (-τ) 0, ℂ)) =
        (oneSubLambdaVolterraCLE τ lam : C(Set.Icc (-τ) 0, ℂ) →L[ℂ] C(Set.Icc (-τ) 0, ℂ)).comp
          (ContinuousLinearMap.oneSubCLE G hG_lt :
            C(Set.Icc (-τ) 0, ℂ) →L[ℂ] C(Set.Icc (-τ) 0, ℂ)) from by ext1 φ; rfl,
      coe_oneSubLambdaVolterraCLE, ContinuousLinearMap.coe_oneSubCLE,
      ← perturbationOp_eq_comp m lam]
  · have hsymm : (e.symm : C(Set.Icc (-τ) 0, ℂ) →L[ℂ] C(Set.Icc (-τ) 0, ℂ)) =
        ((ContinuousLinearMap.oneSubCLE G hG_lt).symm :
          C(Set.Icc (-τ) 0, ℂ) →L[ℂ] C(Set.Icc (-τ) 0, ℂ)).comp
          (oneSubLambdaVolterraInv τ lam) := by ext1 φ; rfl
    rw [hsymm]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (ContinuousLinearMap.norm_oneSubCLE_symm_le G hG_lt)
        (norm_oneSubLambdaVolterraInv_le τ lam) (norm_nonneg _) (by positivity)).trans
        (mul_le_mul_of_nonneg_right ((inv_anti₀ (by norm_num)
          (by linarith : (1 / 2 : ℝ) ≤ 1 - ‖G‖)).trans_eq (by norm_num)) (by positivity))

/-- Split-case corollary of `exists_uniform_perturbation_bound` for `Re λ ≠ 0` and `Re λ = 0`. -/
theorem exists_uniform_perturbation_bound_split {τ : ℝ} [hτ : Fact (0 < τ)]
    {seq : ∀ M, 0 < M → CollocMesh M τ} (hseq : HasSublinearLebesgue seq)
    {B : Set ℂ} (hB : Bornology.IsBounded B) :
    ∃ M₀ : ℕ, ∀ (M : ℕ) (hM : 0 < M), M₀ ≤ M → ∀ lam ∈ B,
      ∃ e : C(Set.Icc (-τ) 0, ℂ) ≃L[ℂ] C(Set.Icc (-τ) 0, ℂ),
        (e : C(Set.Icc (-τ) 0, ℂ) →L[ℂ] C(Set.Icc (-τ) 0, ℂ)) =
          perturbationOp (seq M hM) lam ∧
        ‖(e.symm : C(Set.Icc (-τ) 0, ℂ) →L[ℂ] C(Set.Icc (-τ) 0, ℂ))‖ ≤
          if lam.re = 0 then 2 * (1 + τ * ‖lam‖)
          else 2 * (1 + ‖lam‖ * ((1 - Real.exp (-τ * lam.re)) / lam.re)) := by
  obtain ⟨M₀, hM₀⟩ := exists_uniform_perturbation_bound hseq hB
  refine ⟨M₀, fun M hM hMM₀ lam hlam ↦
    let ⟨e, he, hbd⟩ := hM₀ M hM hMM₀ lam hlam; ⟨e, he, ?_⟩⟩
  split_ifs with hre
  · rw [hre, expInt_zero] at hbd; linarith
  · rwa [expInt_eq_div τ hre] at hbd

/-- Whenever `perturbationOp m λ = I - λ \mathcal{L}_{M-1} V` is injective on `C([-τ, 0], ℂ)`,
the finite-dimensional collocation operator `λ I - D_M` is invertible. -/
theorem collocMatrixInvertible_of_perturbationInjective {M : ℕ} {τ : ℝ} [hτ : Fact (0 < τ)]
    (m : CollocMesh M τ) (lam : ℂ) (hinj : Function.Injective (perturbationOp m lam)) :
    IsUnit (lam • (1 : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) - diffOp m ℂ) := by
  have hker : Function.Injective (lam • (1 : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) - diffOp m ℂ) := by
    rw [injective_iff_map_eq_zero]; intro y hy
    have hdiff : diffOp m ℂ y = lam • y := (sub_eq_zero.mp (by simpa using hy)).symm
    let basisC : Fin M → C(Set.Icc (-τ) 0, ℂ) := fun j ↦
      ⟨fun θ ↦ algebraMap ℝ ℂ ((augBasis m j.succ).derivative.eval θ.1),
        (continuous_algebraMap_real ℂ).comp
          ((augBasis m j.succ).derivative.continuous.comp continuous_subtype_val)⟩
    let q : C(Set.Icc (-τ) 0, ℂ) := ∑ j : Fin M, y j • basisC j
    have hinterp_q : innerInterpOp m ℂ q = q := by
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul]; congr 1
      exact innerInterpOp_of_degree_lt m ℂ ((Polynomial.natDegree_derivative_le
        (p := augBasis m j.succ)).trans_lt <| by
        rw [natDegree_augBasis]; exact Nat.sub_lt m.pos Nat.zero_lt_one)
    have hV_q : ∀ θ : Set.Icc (-τ) 0, volterraCont τ ℂ q θ = liftNBV m ℂ y θ.1 := fun θ ↦ by
      rw [volterraCont_apply, volterraContOp_apply_mem _ θ.2, liftNBV_apply_mem m ℂ y θ.2,
        intervalIntegral.integral_congr (g := fun s : ℝ ↦ ∑ j : Fin M,
          y j * algebraMap ℝ ℂ ((augBasis m j.succ).derivative.eval s)) (fun s hs ↦ by
          have hs_mem := Set.uIcc_subset_Icc θ.2
            (Set.right_mem_Icc.mpr (by linarith [hτ.out])) hs
          simp [q, basisC, Set.projIcc_of_mem (by linarith [hτ.out]) hs_mem])]
      rw [intervalIntegral.integral_finsetSum]
      · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ ↦ algebraMap ℝ ℂ ((augBasis m j.succ).eval t))
          (f' := fun s : ℝ ↦ algebraMap ℝ ℂ ((augBasis m j.succ).derivative.eval s))
          (fun s _ ↦ by simpa [Algebra.algebraMap_eq_smul_one] using
            ((augBasis m j.succ).hasDerivAt s).smul_const (1 : ℂ))
          (((continuous_algebraMap_real ℂ).comp
            (augBasis m j.succ).derivative.continuous).intervalIntegrable θ.1 0),
          eval_augBasis_succ_zero, map_zero, zero_sub, mul_neg, neg_neg]
      · intro j _; exact (continuous_const.mul ((continuous_algebraMap_real ℂ).comp
          (augBasis m j.succ).derivative.continuous)).intervalIntegrable θ.1 0
    have hq_nodes : ∀ k : Fin M, q ⟨m.nodes k, m.nodes_mem_Icc k⟩ =
        (lam • volterraCont τ ℂ q) ⟨m.nodes k, m.nodes_mem_Icc k⟩ := fun k ↦ by
      rw [show q ⟨m.nodes k, m.nodes_mem_Icc k⟩ = diffOp m ℂ y k by
        simp [q, basisC, diffOp_apply, diffMatrix_apply, mul_comm],
        ContinuousMap.smul_apply, smul_eq_mul, hV_q, liftNBV_apply_node, hdiff,
        Pi.smul_apply, smul_eq_mul]
    have hq_zero : q = 0 := hinj (by
      rw [perturbationOp_apply, ← map_smul, ← innerInterpOp_congr_nodes m ℂ hq_nodes,
        hinterp_q, sub_self, map_zero])
    ext k; have hk := hV_q ⟨m.nodes k, m.nodes_mem_Icc k⟩
    rw [hq_zero, map_zero, ContinuousMap.zero_apply, liftNBV_apply_node] at hk; exact hk.symm
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hker, LinearMap.injective_iff_surjective.mp hker⟩

/-- Whenever `perturbationOp m λ` is invertible (`IsUnit`), `λ I - D_M` is invertible. -/
theorem collocMatrixInvertible_of_perturbationInvertible {M : ℕ} {τ : ℝ} [Fact (0 < τ)]
    (m : CollocMesh M τ) (lam : ℂ) (hinv : IsUnit (perturbationOp m lam)) :
    IsUnit (lam • (1 : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) - diffOp m ℂ) :=
  collocMatrixInvertible_of_perturbationInjective m lam
    ((ContinuousLinearMap.isUnit_iff_bijective.mp hinv).1)

/-- Whenever `perturbationOp m λ` is invertible (`IsUnit`), `λ ∉ spectrum ℂ (diffOp m ℂ)`. -/
theorem notMem_spectrum_diffOp_of_perturbationInvertible {M : ℕ} {τ : ℝ} [hτ : Fact (0 < τ)]
    (m : CollocMesh M τ) (lam : ℂ) (hinv : IsUnit (perturbationOp m lam)) :
    lam ∉ spectrum ℂ (diffOp m ℂ) := by
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one]
  exact collocMatrixInvertible_of_perturbationInvertible m lam hinv

end PerturbationAndInvertibility

end Papers.arxiv_2012_05364
