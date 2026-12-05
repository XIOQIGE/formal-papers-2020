module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Kamm, Stefano Pagliarani, Andrea
   Pascucci, "On the Stochastic Magnus Expansion and Its Application to SPDEs",
   arXiv:2001.01098v5 (2022-05-19), https://arxiv.org/abs/2001.01098, DOI:
   https://doi.org/10.1007/s10915-021-01633-6. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.LowRankTangent
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sobolev $W^{1, 2p}$ Regularity for Complex-Parameter Matrix Processes on Balls

This module develops the Euclidean volume-preserving identification
$\mathbb{C}^2 \simeq_{\mathbb{R}} \mathbb{R} \times \mathbb{R}^3$, the running-maximum Frobenius
norm functional $f_t(\varepsilon, \delta) = \sup_{s \in [0, t]} \|g_s(\varepsilon, \delta)\|_F$,
its local Lipschitz regularity and Fréchet gradient domination, and its canonical Sobolev lift in
$W^{1, 2p}(B_h(0))$ with explicit $2p$-power norm bound (`arXiv:2001.01098v5`).

## Main declarations

- `Papers.arxiv_2001_01098.complexPairEquivReal4`,
  `Papers.arxiv_2001_01098.measurePreserving_complexPairEquivReal4`,
  `Papers.arxiv_2001_01098.measurePreserving_complexPairEquivReal4_symm`,
  `Papers.arxiv_2001_01098.preimage_complexPairEquivReal4_ball`,
  `Papers.arxiv_2001_01098.preimage_complexPairEquivReal4_symm_ball`: $\mathbb{R}$-linear
  isometric and volume-preserving identification
  $\mathbb{C}^2 \simeq_{\mathbb{R}} \mathbb{R} \times \mathbb{R}^3$.
- `Papers.arxiv_2001_01098.runningMaxFrob`,
  `Papers.arxiv_2001_01098.continuousOn_runningMaxFrob`,
  `Papers.arxiv_2001_01098.abs_runningMaxFrob_sub_le`: running-maximum Frobenius functional,
  continuity, and reverse-triangle inequality.
- `Papers.arxiv_2001_01098.partialDerivEps`, `Papers.arxiv_2001_01098.partialDerivDel`,
  `Papers.arxiv_2001_01098.hasDerivAt_partialDerivEps`,
  `Papers.arxiv_2001_01098.hasDerivAt_partialDerivDel`,
  `Papers.arxiv_2001_01098.differentiableOn_matrix_iff`,
  `Papers.arxiv_2001_01098.locallyLipschitzOn_runningMaxFrob`,
  `Papers.arxiv_2001_01098.norm_fderiv_runningMaxFrob_le`,
  `Papers.arxiv_2001_01098.real4BallOpens`,
  `Papers.arxiv_2001_01098.runningMaxFrobW1p`,
  `Papers.arxiv_2001_01098.value_runningMaxFrobW1p_ae`,
  `Papers.arxiv_2001_01098.norm_runningMaxFrobW1p_rpow_le`: holomorphic partial derivatives,
  local Lipschitz regularity, gradient domination, and $W^{1, 2p}(B_h(0))$ Sobolev lift.

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`), proof of
  `\label{th:convergence}` Part (iii) (`\label{eq:sobolev}`, `\label{eq:estimate_L2p}`,
  lines 1915–2015).
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Matrix.Norms.L2Operator

/-! ### 1. Isometric Identification of $\mathbb{C}^2$ with $\mathbb{R} \times \mathbb{R}^3$ -/

/-- Canonical $\mathbb{R}$-linear isometric equivalence identifying `WithLp 2 (ℂ × ℂ)` with
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))` via
$(\varepsilon, \delta) \mapsto (\mathrm{Re}\,\varepsilon,
(\mathrm{Im}\,\varepsilon, \mathrm{Re}\,\delta, \mathrm{Im}\,\delta))$. -/
def complexPairEquivReal4 :
    WithLp 2 (ℂ × ℂ) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) where
  toFun z :=
    WithLp.toLp 2 ((WithLp.ofLp z).1.re,
      WithLp.toLp 2 ![(WithLp.ofLp z).1.im, (WithLp.ofLp z).2.re, (WithLp.ofLp z).2.im])
  invFun w :=
    WithLp.toLp 2
      (⟨(WithLp.ofLp w).1, (WithLp.ofLp (WithLp.ofLp w).2) 0⟩,
       ⟨(WithLp.ofLp (WithLp.ofLp w).2) 1, (WithLp.ofLp (WithLp.ofLp w).2) 2⟩)
  map_add' x y := by
    rw [WithLp.ext_iff]; refine Prod.ext (by simp) ?_
    rw [WithLp.ext_iff]; ext i; fin_cases i <;> simp
  map_smul' c x := by
    rw [WithLp.ext_iff]; refine Prod.ext (by simp) ?_
    rw [WithLp.ext_iff]; ext i; fin_cases i <;> simp
  left_inv z := by
    rw [WithLp.ext_iff]; refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp
  right_inv w := by
    rw [WithLp.ext_iff]; refine Prod.ext (by simp) ?_
    rw [WithLp.ext_iff]; ext i; fin_cases i <;> simp
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    dsimp only
    rw [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, WithLp.fst, WithLp.snd, Complex.sq_norm,
      Complex.normSq_apply]
    change (WithLp.ofLp z).1.re ^ 2 +
      ((WithLp.ofLp z).1.im ^ 2 + (WithLp.ofLp z).2.re ^ 2 + (WithLp.ofLp z).2.im ^ 2) = _
    ring

/-- Definitional expansion of `complexPairEquivReal4`. -/
theorem complexPairEquivReal4_def (z : WithLp 2 (ℂ × ℂ)) :
    complexPairEquivReal4 z = WithLp.toLp 2 ((WithLp.ofLp z).1.re,
      WithLp.toLp 2 ![(WithLp.ofLp z).1.im, (WithLp.ofLp z).2.re, (WithLp.ofLp z).2.im]) := by
  unfold complexPairEquivReal4; rfl

@[simp, grind =]
theorem complexPairEquivReal4_toLp (ε δ : ℂ) :
    complexPairEquivReal4 (WithLp.toLp 2 (ε, δ)) =
      WithLp.toLp 2 (ε.re, WithLp.toLp 2 ![ε.im, δ.re, δ.im]) := by
  unfold complexPairEquivReal4; rfl

/-- Definitional expansion of `complexPairEquivReal4.symm`. -/
theorem complexPairEquivReal4_symm_def (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))) :
    complexPairEquivReal4.symm w = WithLp.toLp 2
      (⟨(WithLp.ofLp w).1, (WithLp.ofLp (WithLp.ofLp w).2) 0⟩,
       ⟨(WithLp.ofLp (WithLp.ofLp w).2) 1, (WithLp.ofLp (WithLp.ofLp w).2) 2⟩) := by
  unfold complexPairEquivReal4; rfl

@[simp, grind =]
theorem complexPairEquivReal4_symm_toLp (r : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    complexPairEquivReal4.symm (WithLp.toLp 2 (r, v)) =
      WithLp.toLp 2 (⟨r, WithLp.ofLp v 0⟩, ⟨WithLp.ofLp v 1, WithLp.ofLp v 2⟩) := by
  unfold complexPairEquivReal4; rfl

/-- `complexPairEquivReal4` preserves Lebesgue volume measure. -/
theorem measurePreserving_complexPairEquivReal4 :
    MeasurePreserving complexPairEquivReal4 volume volume :=
  complexPairEquivReal4.measurePreserving

/-- `complexPairEquivReal4.symm` preserves Lebesgue volume measure. -/
theorem measurePreserving_complexPairEquivReal4_symm :
    MeasurePreserving complexPairEquivReal4.symm volume volume :=
  complexPairEquivReal4.symm.measurePreserving

private lemma finrank_real4 :
    Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))) = 4 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 3))).finrank_eq,
    Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]

private lemma finrank_complexPair : Module.finrank ℝ (WithLp 2 (ℂ × ℂ)) = 4 := by
  rw [complexPairEquivReal4.toLinearEquiv.finrank_eq, finrank_real4]

/-- Preimage of an origin-centered Euclidean ball under `complexPairEquivReal4`. -/
theorem preimage_complexPairEquivReal4_ball (h : ℝ) :
    complexPairEquivReal4 ⁻¹' Metric.ball 0 h = Metric.ball 0 h := by
  ext z; rw [mem_preimage, mem_ball, mem_ball, dist_zero_right, dist_zero_right,
    LinearIsometryEquiv.norm_map]

/-- Preimage of an origin-centered Euclidean ball under `complexPairEquivReal4.symm`. -/
theorem preimage_complexPairEquivReal4_symm_ball (h : ℝ) :
    complexPairEquivReal4.symm ⁻¹' Metric.ball 0 h = Metric.ball 0 h := by
  ext w; rw [mem_preimage, mem_ball, mem_ball, dist_zero_right, dist_zero_right,
    LinearIsometryEquiv.norm_map]

/-! ### 2. Running-Maximum Frobenius Functional $f_t(\varepsilon, \delta)$ -/

/-- The running-maximum Frobenius norm functional
$f_t(z) = \sup_{s \in [0, t]} \|g_s(z)\|_F$ for a time-indexed family of complex $d \times d$
matrices parameterized by $z = (\varepsilon, \delta) \in \mathbb{C}^2$. -/
def runningMaxFrob {d : ℕ} (g : ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ)
    (t : ℝ≥0) (z : WithLp 2 (ℂ × ℂ)) : ℝ :=
  sSup ((fun s ↦ Matrix.matrixFrobNorm (g s z)) '' Set.Icc 0 t)

/-- Definitional expansion of `runningMaxFrob`. -/
theorem runningMaxFrob_def {d : ℕ} (g : ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ)
    (t : ℝ≥0) (z : WithLp 2 (ℂ × ℂ)) :
    runningMaxFrob g t z = sSup ((fun s ↦ Matrix.matrixFrobNorm (g s z)) '' Set.Icc 0 t) := by
  unfold runningMaxFrob; rfl

@[simp, grind =]
theorem runningMaxFrob_zero {d : ℕ}
    (g : ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ) (z : WithLp 2 (ℂ × ℂ)) :
    runningMaxFrob g 0 z = Matrix.matrixFrobNorm (g 0 z) := by
  simp [runningMaxFrob_def]

private lemma bddAbove_matrixFrobNorm_image_Icc {d : ℕ}
    {f : ℝ≥0 → Matrix (Fin d) (Fin d) ℂ} {t : ℝ≥0} (hf : ContinuousOn f (Set.Icc 0 t)) :
    BddAbove ((fun s ↦ Matrix.matrixFrobNorm (f s)) '' Set.Icc 0 t) :=
  (isCompact_Icc.image_of_continuousOn
    (Matrix.continuous_matrixFrobNorm.comp_continuousOn hf)).bddAbove

/-- `runningMaxFrob g t z` is unconditionally nonnegative. -/
theorem runningMaxFrob_nonneg {d : ℕ} (g : ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ)
    (t : ℝ≥0) (z : WithLp 2 (ℂ × ℂ)) :
    0 ≤ runningMaxFrob g t z := by
  rw [runningMaxFrob_def]
  by_cases hbdd : BddAbove ((fun s ↦ Matrix.matrixFrobNorm (g s z)) '' Set.Icc 0 t)
  · exact (Matrix.matrixFrobNorm_nonneg (g 0 z)).trans
      (le_csSup hbdd (mem_image_of_mem _ (left_mem_Icc.mpr zero_le)))
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Pointwise upper bound `Matrix.matrixFrobNorm (g s z) ≤ runningMaxFrob g t z` for `s ∈ [0, t]`
when `s ↦ g s z` is continuous on `[0, t]`. -/
theorem le_runningMaxFrob {d : ℕ} {g : ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ}
    {t s : ℝ≥0} {z : WithLp 2 (ℂ × ℂ)}
    (hg : ContinuousOn (fun u ↦ g u z) (Set.Icc 0 t)) (hs : s ∈ Set.Icc 0 t) :
    Matrix.matrixFrobNorm (g s z) ≤ runningMaxFrob g t z :=
  le_csSup (bddAbove_matrixFrobNorm_image_Icc hg) (mem_image_of_mem _ hs)

/-- Characterization `runningMaxFrob g t z ≤ c ↔ ∀ s ∈ [0, t], Matrix.matrixFrobNorm (g s z) ≤ c`
when `s ↦ g s z` is continuous on `[0, t]`. -/
theorem runningMaxFrob_le_iff {d : ℕ} {g : ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ}
    {t : ℝ≥0} {z : WithLp 2 (ℂ × ℂ)} {c : ℝ}
    (hg : ContinuousOn (fun s ↦ g s z) (Set.Icc 0 t)) :
    runningMaxFrob g t z ≤ c ↔ ∀ s ∈ Set.Icc 0 t, Matrix.matrixFrobNorm (g s z) ≤ c := by
  rw [runningMaxFrob_def, csSup_le_iff (bddAbove_matrixFrobNorm_image_Icc hg)
    (nonempty_Icc.mpr zero_le |>.image _), forall_mem_image]

private lemma continuousOn_slice {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : ℝ≥0 → X → Y} {t : ℝ≥0} {U : Set X} {x : X}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 t ×ˢ U)) (hx : x ∈ U) :
    ContinuousOn (fun s ↦ f s x) (Set.Icc 0 t) :=
  hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ hs ↦ ⟨hs, hx⟩

private lemma continuousOn_sSup_Icc {X : Type*} [TopologicalSpace X]
    {Φ : ℝ≥0 → X → ℝ} {t : ℝ≥0} {U : Set X}
    (hΦ : ContinuousOn (Function.uncurry Φ) (Set.Icc 0 t ×ˢ U)) :
    ContinuousOn (fun x ↦ sSup ((fun s ↦ Φ s x) '' Set.Icc 0 t)) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hcont : Continuous (fun p : U × Set.Icc (0 : ℝ≥0) t ↦ Φ p.2.1 p.1.1) :=
    (continuousOn_iff_continuous_domRestrict.mp hΦ).comp
      (Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_snd).prodMk
          (continuous_subtype_val.comp continuous_fst))
        fun p ↦ ⟨p.2.2, p.1.2⟩)
  refine (isCompact_univ.continuous_sSup
    (f := fun (x : U) (s : Set.Icc (0 : ℝ≥0) t) ↦ Φ s.1 x.1) hcont).congr fun x ↦ ?_
  change sSup _ = sSup ((fun s ↦ Φ s x.1) '' Set.Icc 0 t)
  congr 1; ext y; simp

/-- Joint continuity of `(s, z) ↦ g s z` on `[0, t] × U` implies continuity of
`runningMaxFrob g t` on `U`. -/
theorem continuousOn_runningMaxFrob {d : ℕ}
    {g : ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ}
    {t : ℝ≥0} {U : Set (WithLp 2 (ℂ × ℂ))}
    (hg : ContinuousOn (Function.uncurry g) (Set.Icc 0 t ×ˢ U)) :
    ContinuousOn (runningMaxFrob g t) U :=
  continuousOn_sSup_Icc (Matrix.continuous_matrixFrobNorm.comp_continuousOn hg)

/-- Pointwise reverse-triangle inequality for `runningMaxFrob`:
`|runningMaxFrob g t z - runningMaxFrob g t z'| ≤ sup_{s ∈ [0, t]} ‖g s z - g s z'‖_F`. -/
theorem abs_runningMaxFrob_sub_le {d : ℕ}
    {g : ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ}
    {t : ℝ≥0} {z z' : WithLp 2 (ℂ × ℂ)}
    (hz : ContinuousOn (fun s ↦ g s z) (Set.Icc 0 t))
    (hz' : ContinuousOn (fun s ↦ g s z') (Set.Icc 0 t)) :
    |runningMaxFrob g t z - runningMaxFrob g t z'| ≤
      sSup ((fun s ↦ Matrix.matrixFrobNorm (g s z - g s z')) '' Set.Icc 0 t) := by
  have hsub : ∀ {w w' : WithLp 2 (ℂ × ℂ)},
      ContinuousOn (fun s ↦ g s w) (Set.Icc 0 t) →
      ContinuousOn (fun s ↦ g s w') (Set.Icc 0 t) →
      runningMaxFrob g t w - runningMaxFrob g t w' ≤
        sSup ((fun s ↦ Matrix.matrixFrobNorm (g s w - g s w')) '' Set.Icc 0 t) := by
    intro w w' hw hw'
    rw [sub_le_iff_le_add, runningMaxFrob_le_iff hw]
    intro s hs
    have hbdd := bddAbove_matrixFrobNorm_image_Icc (f := fun u ↦ g u w - g u w') (hw.sub hw')
    calc Matrix.matrixFrobNorm (g s w)
        = Matrix.matrixFrobNorm ((g s w - g s w') + g s w') := by rw [sub_add_cancel]
      _ ≤ Matrix.matrixFrobNorm (g s w - g s w') + Matrix.matrixFrobNorm (g s w') :=
          Matrix.matrixFrobNorm_add_le _ _
      _ ≤ sSup ((fun u ↦ Matrix.matrixFrobNorm (g u w - g u w')) '' Set.Icc 0 t) +
            runningMaxFrob g t w' :=
          add_le_add (le_csSup hbdd (mem_image_of_mem _ hs)) (le_runningMaxFrob hw' hs)
  rw [abs_sub_le_iff]
  refine ⟨hsub hz hz', (hsub hz' hz).trans_eq ?_⟩
  congr 1; ext y; simp only [mem_image]
  exact exists_congr fun s ↦ and_congr_right fun _ ↦ by
    rw [← neg_sub (g s z) (g s z'), Matrix.matrixFrobNorm_neg]

/-! ### 3. Holomorphic Partial Derivatives, Local Lipschitz Regularity, and $W^{1, 2p}$ Lift -/

/-- Complex partial derivative $\partial_\varepsilon g_s(\varepsilon, \delta)$ along the first
complex coordinate of `WithLp 2 (ℂ × ℂ)`. -/
def partialDerivEps {d : ℕ} (g : ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ)
    (s : ℝ≥0) (z : WithLp 2 (ℂ × ℂ)) : Matrix (Fin d) (Fin d) ℂ :=
  deriv (fun ε : ℂ ↦ g s (WithLp.toLp 2 (ε, (WithLp.ofLp z).2))) (WithLp.ofLp z).1

/-- Definitional expansion of `partialDerivEps`. -/
theorem partialDerivEps_def {d : ℕ} (g : ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ)
    (s : ℝ≥0) (z : WithLp 2 (ℂ × ℂ)) :
    partialDerivEps g s z =
      deriv (fun ε : ℂ ↦ g s (WithLp.toLp 2 (ε, (WithLp.ofLp z).2))) (WithLp.ofLp z).1 := by
  unfold partialDerivEps; rfl

@[simp, grind =]
theorem partialDerivEps_toLp {d : ℕ} (g : ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ)
    (s : ℝ≥0) (ε δ : ℂ) :
    partialDerivEps g s (WithLp.toLp 2 (ε, δ)) =
      deriv (fun w : ℂ ↦ g s (WithLp.toLp 2 (w, δ))) ε := by
  unfold partialDerivEps; rfl

/-- Complex partial derivative $\partial_\delta g_s(\varepsilon, \delta)$ along the second
complex coordinate of `WithLp 2 (ℂ × ℂ)`. -/
def partialDerivDel {d : ℕ} (g : ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ)
    (s : ℝ≥0) (z : WithLp 2 (ℂ × ℂ)) : Matrix (Fin d) (Fin d) ℂ :=
  deriv (fun δ : ℂ ↦ g s (WithLp.toLp 2 ((WithLp.ofLp z).1, δ))) (WithLp.ofLp z).2

/-- Definitional expansion of `partialDerivDel`. -/
theorem partialDerivDel_def {d : ℕ} (g : ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ)
    (s : ℝ≥0) (z : WithLp 2 (ℂ × ℂ)) :
    partialDerivDel g s z =
      deriv (fun δ : ℂ ↦ g s (WithLp.toLp 2 ((WithLp.ofLp z).1, δ))) (WithLp.ofLp z).2 := by
  unfold partialDerivDel; rfl

@[simp, grind =]
theorem partialDerivDel_toLp {d : ℕ} (g : ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ)
    (s : ℝ≥0) (ε δ : ℂ) :
    partialDerivDel g s (WithLp.toLp 2 (ε, δ)) =
      deriv (fun w : ℂ ↦ g s (WithLp.toLp 2 (ε, w))) δ := by
  unfold partialDerivDel; rfl

private def evalMatrixCLM {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin d) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm A i j

private def singleMatrixCLM {d : ℕ} (i j : Fin d) : ℂ →L[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (Matrix.single i j (1 : ℂ))

/-- A complex matrix-valued map is `ℂ`-differentiable on a set if and only if each entry is
`ℂ`-differentiable on that set. -/
theorem differentiableOn_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℕ} {F : E → Matrix (Fin d) (Fin d) ℂ} {U : Set E} :
    DifferentiableOn ℂ F U ↔ ∀ i j : Fin d, DifferentiableOn ℂ (fun x ↦ F x i j) U := by
  refine ⟨fun h i j ↦ (evalMatrixCLM i j).differentiable.comp_differentiableOn h, fun h ↦ ?_⟩
  have hsum : F = fun x ↦ ∑ i : Fin d, ∑ j : Fin d, singleMatrixCLM i j (F x i j) := by
    ext x i₀ j₀
    simp [singleMatrixCLM, ContinuousLinearMap.smulRight_apply, Matrix.sum_apply,
      Matrix.single_apply, ite_and]
  rw [hsum]
  exact DifferentiableOn.fun_sum fun i _ ↦ DifferentiableOn.fun_sum fun j _ ↦
    (singleMatrixCLM i j).differentiable.comp_differentiableOn (h i j)

private def inlComplexPair : ℂ →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun ε ↦ WithLp.toLp 2 (ε, 0)
      map_add' := fun _ _ ↦ by rw [WithLp.ext_iff]; exact Prod.ext rfl (add_zero 0).symm
      map_smul' := fun c _ ↦ by rw [WithLp.ext_iff]; exact Prod.ext rfl (smul_zero c).symm }
    1 fun ε ↦ by
      have hsq : ‖(WithLp.toLp 2 (ε, (0 : ℂ)) : WithLp 2 (ℂ × ℂ))‖ ^ 2 = ‖ε‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      rw [one_mul]; exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le

private def inrComplexPair : ℂ →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun δ ↦ WithLp.toLp 2 (0, δ)
      map_add' := fun _ _ ↦ by rw [WithLp.ext_iff]; exact Prod.ext (add_zero 0).symm rfl
      map_smul' := fun c _ ↦ by rw [WithLp.ext_iff]; exact Prod.ext (smul_zero c).symm rfl }
    1 fun δ ↦ by
      have hsq : ‖(WithLp.toLp 2 ((0 : ℂ), δ) : WithLp 2 (ℂ × ℂ))‖ ^ 2 = ‖δ‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      rw [one_mul]; exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le

private lemma inl_add_inr_eq (z : WithLp 2 (ℂ × ℂ)) :
    inlComplexPair (WithLp.ofLp z).1 + inrComplexPair (WithLp.ofLp z).2 = z := by
  rw [WithLp.ext_iff]; exact Prod.ext (add_zero _) (zero_add _)

private lemma hasDerivAt_slice_fst {d : ℕ}
    {F : WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ} {h : ℝ} {z : WithLp 2 (ℂ × ℂ)}
    (hdiff : DifferentiableOn ℂ F (Metric.ball 0 h)) (hz : z ∈ Metric.ball 0 h) :
    HasDerivAt (fun ε : ℂ ↦ F (WithLp.toLp 2 (ε, (WithLp.ofLp z).2)))
      (fderiv ℂ F z (inlComplexPair 1)) (WithLp.ofLp z).1 := by
  have hd : HasFDerivAt F (fderiv ℂ F z)
      (inlComplexPair (WithLp.ofLp z).1 + inrComplexPair (WithLp.ofLp z).2) := by
    rw [inl_add_inr_eq]; exact (hdiff.differentiableAt (isOpen_ball.mem_nhds hz)).hasFDerivAt
  refine (hd.comp_hasDerivAt (WithLp.ofLp z).1
    (inlComplexPair.hasDerivAt.add_const _)).congr_of_eventuallyEq
    (Eventually.of_forall fun ε ↦ congrArg F ?_)
  rw [WithLp.ext_iff]; exact Prod.ext (add_zero _).symm (zero_add _).symm

private lemma hasDerivAt_slice_snd {d : ℕ}
    {F : WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ} {h : ℝ} {z : WithLp 2 (ℂ × ℂ)}
    (hdiff : DifferentiableOn ℂ F (Metric.ball 0 h)) (hz : z ∈ Metric.ball 0 h) :
    HasDerivAt (fun δ : ℂ ↦ F (WithLp.toLp 2 ((WithLp.ofLp z).1, δ)))
      (fderiv ℂ F z (inrComplexPair 1)) (WithLp.ofLp z).2 := by
  have hd : HasFDerivAt F (fderiv ℂ F z)
      (inlComplexPair (WithLp.ofLp z).1 + inrComplexPair (WithLp.ofLp z).2) := by
    rw [inl_add_inr_eq]; exact (hdiff.differentiableAt (isOpen_ball.mem_nhds hz)).hasFDerivAt
  refine (hd.comp_hasDerivAt (WithLp.ofLp z).2
    (inrComplexPair.hasDerivAt.const_add _)).congr_of_eventuallyEq
    (Eventually.of_forall fun δ ↦ congrArg F ?_)
  rw [WithLp.ext_iff]; exact Prod.ext (add_zero _).symm (zero_add _).symm

/-- For `g s` `ℂ`-differentiable on `Metric.ball 0 h` and `z ∈ Metric.ball 0 h`, the first
coordinate slice `ε ↦ g s (WithLp.toLp 2 (ε, (WithLp.ofLp z).2))` has complex derivative
`partialDerivEps g s z` at `(WithLp.ofLp z).1`. -/
theorem hasDerivAt_partialDerivEps {d : ℕ}
    {g : ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ} {s : ℝ≥0} {h : ℝ}
    {z : WithLp 2 (ℂ × ℂ)} (hdiff : DifferentiableOn ℂ (g s) (Metric.ball 0 h))
    (hz : z ∈ Metric.ball 0 h) :
    HasDerivAt (fun ε : ℂ ↦ g s (WithLp.toLp 2 (ε, (WithLp.ofLp z).2)))
      (partialDerivEps g s z) (WithLp.ofLp z).1 := by
  have hd := hasDerivAt_slice_fst hdiff hz
  rwa [partialDerivEps_def, hd.deriv]

/-- For `g s` `ℂ`-differentiable on `Metric.ball 0 h` and `z ∈ Metric.ball 0 h`, the second
coordinate slice `δ ↦ g s (WithLp.toLp 2 ((WithLp.ofLp z).1, δ))` has complex derivative
`partialDerivDel g s z` at `(WithLp.ofLp z).2`. -/
theorem hasDerivAt_partialDerivDel {d : ℕ}
    {g : ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ} {s : ℝ≥0} {h : ℝ}
    {z : WithLp 2 (ℂ × ℂ)} (hdiff : DifferentiableOn ℂ (g s) (Metric.ball 0 h))
    (hz : z ∈ Metric.ball 0 h) :
    HasDerivAt (fun δ : ℂ ↦ g s (WithLp.toLp 2 ((WithLp.ofLp z).1, δ)))
      (partialDerivDel g s z) (WithLp.ofLp z).2 := by
  have hd := hasDerivAt_slice_snd hdiff hz
  rwa [partialDerivDel_def, hd.deriv]

private lemma matrixFrobNorm_fderiv_le {d : ℕ}
    {g : ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ}
    {s : ℝ≥0} {h : ℝ} {z : WithLp 2 (ℂ × ℂ)}
    (hdiff : DifferentiableOn ℂ (g s) (Metric.ball 0 h))
    (hz : z ∈ Metric.ball 0 h) (v : WithLp 2 (ℂ × ℂ)) :
    Matrix.matrixFrobNorm (fderiv ℝ (g s) z v) ≤
      Real.sqrt (Matrix.matrixFrobNorm (partialDerivEps g s z) ^ 2 +
        Matrix.matrixFrobNorm (partialDerivDel g s z) ^ 2) * ‖v‖ := by
  have hd := (hdiff.differentiableAt (isOpen_ball.mem_nhds hz)).hasFDerivAt
  have hv_decomp : v = (WithLp.ofLp v).1 • inlComplexPair 1 +
      (WithLp.ofLp v).2 • inrComplexPair 1 := by
    rw [WithLp.ext_iff]
    exact Prod.ext (by simp [inlComplexPair, inrComplexPair])
      (by simp [inlComplexPair, inrComplexPair])
  have hfR : fderiv ℝ (g s) z v =
      (WithLp.ofLp v).1 • partialDerivEps g s z +
        (WithLp.ofLp v).2 • partialDerivDel g s z := by
    rw [(hd.restrictScalars ℝ).fderiv, ContinuousLinearMap.coe_restrictScalars',
      partialDerivEps_def, partialDerivDel_def,
      (hasDerivAt_slice_fst hdiff hz).deriv, (hasDerivAt_slice_snd hdiff hz).deriv]
    conv_lhs => rw [hv_decomp]
    rw [map_add, map_smul, map_smul]
  rw [hfR]
  have ha0 := Matrix.matrixFrobNorm_nonneg (partialDerivEps g s z)
  have hb0 := Matrix.matrixFrobNorm_nonneg (partialDerivDel g s z)
  calc Matrix.matrixFrobNorm
        ((WithLp.ofLp v).1 • partialDerivEps g s z +
          (WithLp.ofLp v).2 • partialDerivDel g s z)
      ≤ ‖(WithLp.ofLp v).1‖ * Matrix.matrixFrobNorm (partialDerivEps g s z) +
          ‖(WithLp.ofLp v).2‖ * Matrix.matrixFrobNorm (partialDerivDel g s z) := by
        simpa [Matrix.matrixFrobNorm_smul] using Matrix.matrixFrobNorm_add_le
          ((WithLp.ofLp v).1 • partialDerivEps g s z)
          ((WithLp.ofLp v).2 • partialDerivDel g s z)
    _ ≤ Real.sqrt (Matrix.matrixFrobNorm (partialDerivEps g s z) ^ 2 +
          Matrix.matrixFrobNorm (partialDerivDel g s z) ^ 2) * ‖v‖ := by
        refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
        rw [mul_pow, Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2 v]
        dsimp only [WithLp.fst, WithLp.snd]
        nlinarith [sq_nonneg (‖(WithLp.ofLp v).1‖ *
          Matrix.matrixFrobNorm (partialDerivDel g s z) -
          ‖(WithLp.ofLp v).2‖ * Matrix.matrixFrobNorm (partialDerivEps g s z))]

private lemma matrixFrobNorm_sub_le_of_segment_bound {d : ℕ}
    {g : ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ}
    {s : ℝ≥0} {h M : ℝ} {z z' : WithLp 2 (ℂ × ℂ)}
    (hdiff : DifferentiableOn ℂ (g s) (Metric.ball 0 h))
    (hz : z ∈ Metric.ball 0 h) (hz' : z' ∈ Metric.ball 0 h) (hM : 0 ≤ M)
    (hseg : ∀ w ∈ segment ℝ z' z,
      Real.sqrt (Matrix.matrixFrobNorm (partialDerivEps g s w) ^ 2 +
        Matrix.matrixFrobNorm (partialDerivDel g s w) ^ 2) ≤ M) :
    Matrix.matrixFrobNorm (g s z - g s z') ≤ M * ‖z - z'‖ := by
  let Δ := g s z - g s z'
  let ℓ : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ ∑ i : Fin d, ∑ j : Fin d, (star (Δ i j) * A i j).re
        map_add' := fun A B ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c A ↦ by simp [Algebra.smul_def, mul_left_comm, Finset.mul_sum] }
      (∑ i : Fin d, ∑ j : Fin d, ‖Δ i j‖) fun A ↦ by
        change |∑ i : Fin d, ∑ j : Fin d, (star (Δ i j) * A i j).re| ≤ _
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_left (Matrix.norm_apply_le_l2_opNorm A i j) (norm_nonneg _)
  have hℓ_le : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      |ℓ A| ≤ Matrix.matrixFrobNorm Δ * Matrix.matrixFrobNorm A := fun A ↦ by
    change |∑ i : Fin d, ∑ j : Fin d, (star (Δ i j) * A i j).re| ≤ _
    have h1 : |∑ i : Fin d, ∑ j : Fin d, (star (Δ i j) * A i j).re| ≤
        ∑ p : Fin d × Fin d, ‖Δ p.1 p.2‖ * ‖A p.1 p.2‖ := by
      rw [Fintype.sum_prod_type]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
          (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])))
    refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun p : Fin d × Fin d ↦ ‖Δ p.1 p.2‖)
      (fun p : Fin d × Fin d ↦ ‖A p.1 p.2‖)).trans_eq ?_)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    dsimp only; rw [← Matrix.matrixFrobNorm_def, ← Matrix.matrixFrobNorm_def]
  have hseg_ball : segment ℝ z' z ⊆ Metric.ball 0 h :=
    (convex_ball (0 : WithLp 2 (ℂ × ℂ)) h).segment_subset hz' hz
  have hdiff_φ : ∀ w ∈ segment ℝ z' z, DifferentiableAt ℝ (ℓ ∘ g s) w := fun w hw ↦
    ℓ.differentiableAt.comp w
      ((hdiff.differentiableAt (isOpen_ball.mem_nhds (hseg_ball hw))).restrictScalars ℝ)
  have hnorm_φ : ∀ w ∈ segment ℝ z' z,
      ‖fderiv ℝ (ℓ ∘ g s) w‖ ≤ Matrix.matrixFrobNorm Δ * M := fun w hw ↦ by
    have hgw := (hdiff.differentiableAt (isOpen_ball.mem_nhds (hseg_ball hw))).restrictScalars ℝ
    rw [(ℓ.hasFDerivAt.comp w hgw.hasFDerivAt).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (Matrix.matrixFrobNorm_nonneg Δ) hM) fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, Real.norm_eq_abs, mul_assoc]
    exact (hℓ_le _).trans (mul_le_mul_of_nonneg_left
      ((matrixFrobNorm_fderiv_le hdiff (hseg_ball hw) v).trans
        (mul_le_mul_of_nonneg_right (hseg w hw) (norm_nonneg v)))
      (Matrix.matrixFrobNorm_nonneg Δ))
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff_φ hnorm_φ
    (convex_segment z' z) (left_mem_segment ℝ z' z) (right_mem_segment ℝ z' z)
  have hℓΔ : (ℓ ∘ g s) z - (ℓ ∘ g s) z' = Matrix.matrixFrobNorm Δ ^ 2 := by
    have hre_sq : ∀ c : ℂ, (star c * c).re = ‖c‖ ^ 2 := fun c ↦ by
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
        Complex.normSq_apply]; ring
    rw [Function.comp_apply, Function.comp_apply, ← map_sub, Matrix.matrixFrobNorm_sq]
    change ∑ i : Fin d, ∑ j : Fin d, (star (Δ i j) * Δ i j).re = _
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hre_sq (Δ i j)
  rw [hℓΔ, Real.norm_of_nonneg (sq_nonneg _), mul_assoc] at hmvt
  rcases (Matrix.matrixFrobNorm_nonneg Δ).eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hM (norm_nonneg _)
  · rw [sq] at hmvt; exact le_of_mul_le_mul_left hmvt hpos

section DeterministicSobolev

variable {d : ℕ} {g : ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ} {t : ℝ≥0} {h : ℝ}

private lemma bddAbove_gradBound_Icc {z : WithLp 2 (ℂ × ℂ)}
    (hgEps : ContinuousOn (Function.uncurry (partialDerivEps g)) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
    (hgDel : ContinuousOn (Function.uncurry (partialDerivDel g)) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
    (hz : z ∈ Metric.ball 0 h) :
    BddAbove ((fun s ↦ Real.sqrt (Matrix.matrixFrobNorm (partialDerivEps g s z) ^ 2 +
      Matrix.matrixFrobNorm (partialDerivDel g s z) ^ 2)) '' Set.Icc 0 t) :=
  (isCompact_Icc.image_of_continuousOn (Real.continuous_sqrt.comp_continuousOn
    (((Matrix.continuous_matrixFrobNorm.comp_continuousOn (continuousOn_slice hgEps hz)).pow 2).add
      ((Matrix.continuous_matrixFrobNorm.comp_continuousOn
        (continuousOn_slice hgDel hz)).pow 2)))).bddAbove

private lemma continuousOn_gradSup
    (hgEps : ContinuousOn (Function.uncurry (partialDerivEps g)) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
    (hgDel : ContinuousOn (Function.uncurry (partialDerivDel g)) (Set.Icc 0 t ×ˢ Metric.ball 0 h)) :
    ContinuousOn
      (fun z ↦ sSup ((fun s ↦ Real.sqrt (Matrix.matrixFrobNorm (partialDerivEps g s z) ^ 2 +
        Matrix.matrixFrobNorm (partialDerivDel g s z) ^ 2)) '' Set.Icc 0 t))
      (Metric.ball 0 h) :=
  continuousOn_sSup_Icc
    (Φ := fun s z ↦ Real.sqrt (Matrix.matrixFrobNorm (partialDerivEps g s z) ^ 2 +
      Matrix.matrixFrobNorm (partialDerivDel g s z) ^ 2))
    (Real.continuous_sqrt.comp_continuousOn
      (((Matrix.continuous_matrixFrobNorm.comp_continuousOn hgEps).pow 2).add
        ((Matrix.continuous_matrixFrobNorm.comp_continuousOn hgDel).pow 2)))

private lemma lipschitzOnWith_runningMaxFrob_subball {M r : ℝ} {z₀ : WithLp 2 (ℂ × ℂ)}
    (hg : ContinuousOn (Function.uncurry g) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
    (hdiff : ∀ s ∈ Set.Icc 0 t, DifferentiableOn ℂ (g s) (Metric.ball 0 h))
    (hsub : Metric.ball z₀ r ⊆ Metric.ball 0 h) (hM : 0 ≤ M)
    (hbound : ∀ w ∈ Metric.ball z₀ r, ∀ s ∈ Set.Icc 0 t,
      Real.sqrt (Matrix.matrixFrobNorm (partialDerivEps g s w) ^ 2 +
        Matrix.matrixFrobNorm (partialDerivDel g s w) ^ 2) ≤ M) :
    LipschitzOnWith M.toNNReal (runningMaxFrob g t) (Metric.ball z₀ r) := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' ↦ ?_
  rw [Real.coe_toNNReal M hM, Real.dist_eq, dist_eq_norm]
  refine (abs_runningMaxFrob_sub_le (continuousOn_slice hg (hsub hz))
    (continuousOn_slice hg (hsub hz'))).trans (csSup_le (nonempty_Icc.mpr zero_le |>.image _) ?_)
  rintro _ ⟨s, hs, rfl⟩
  exact matrixFrobNorm_sub_le_of_segment_bound (hdiff s hs) (hsub hz) (hsub hz') hM
    fun w hw ↦ hbound w ((convex_ball z₀ r).segment_subset hz' hz hw) s hs

private lemma exists_subball_lipschitzOnWith_runningMaxFrob {z : WithLp 2 (ℂ × ℂ)} {ε : ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
    (hdiff : ∀ s ∈ Set.Icc 0 t, DifferentiableOn ℂ (g s) (Metric.ball 0 h))
    (hgEps : ContinuousOn (Function.uncurry (partialDerivEps g)) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
    (hgDel : ContinuousOn (Function.uncurry (partialDerivDel g)) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
    (hz : z ∈ Metric.ball 0 h) (hε : 0 < ε) :
    ∃ r > 0, Metric.ball z r ⊆ Metric.ball 0 h ∧
      0 ≤ sSup ((fun s ↦ Real.sqrt (Matrix.matrixFrobNorm (partialDerivEps g s z) ^ 2 +
        Matrix.matrixFrobNorm (partialDerivDel g s z) ^ 2)) '' Set.Icc 0 t) + ε ∧
      LipschitzOnWith
        (sSup ((fun s ↦ Real.sqrt (Matrix.matrixFrobNorm (partialDerivEps g s z) ^ 2 +
          Matrix.matrixFrobNorm (partialDerivDel g s z) ^ 2)) '' Set.Icc 0 t) + ε).toNNReal
        (runningMaxFrob g t) (Metric.ball z r) := by
  set G : WithLp 2 (ℂ × ℂ) → ℝ := fun w ↦
    sSup ((fun s ↦ Real.sqrt (Matrix.matrixFrobNorm (partialDerivEps g s w) ^ 2 +
      Matrix.matrixFrobNorm (partialDerivDel g s w) ^ 2)) '' Set.Icc 0 t)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
  obtain ⟨r₂, hr₂, hG_lt⟩ := Metric.continuousAt_iff.mp
    ((continuousOn_gradSup hgEps hgDel).continuousAt (isOpen_ball.mem_nhds hz)) ε hε
  have hsub : Metric.ball z (min r₁ r₂) ⊆ Metric.ball 0 h :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  have hGz0 : 0 ≤ G z := (Real.sqrt_nonneg _).trans
    (le_csSup (bddAbove_gradBound_Icc hgEps hgDel hz)
      (mem_image_of_mem _ (left_mem_Icc.mpr zero_le)))
  have hM0 : 0 ≤ G z + ε := by linarith
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, hsub, hM0,
    lipschitzOnWith_runningMaxFrob_subball hg hdiff hsub hM0 fun w hw s hs ↦ ?_⟩
  have hleG := le_csSup (bddAbove_gradBound_Icc hgEps hgDel (hsub hw)) (mem_image_of_mem _ hs)
  have hdist := hG_lt (Metric.ball_subset_ball (min_le_right r₁ r₂) hw)
  rw [Real.dist_eq] at hdist; linarith [(abs_lt.mp hdist).2]

/-- Under joint continuity of `g`, `partialDerivEps g`, and `partialDerivDel g` on
`[0, t] × B_h(0)` and `ℂ`-differentiability of `g s` on `B_h(0)`, `runningMaxFrob g t` is
locally Lipschitz on `Metric.ball 0 h`. -/
theorem locallyLipschitzOn_runningMaxFrob
    (hg : ContinuousOn (Function.uncurry g) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
    (hdiff : ∀ s ∈ Set.Icc 0 t, DifferentiableOn ℂ (g s) (Metric.ball 0 h))
    (hgEps : ContinuousOn (Function.uncurry (partialDerivEps g)) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
    (hgDel : ContinuousOn (Function.uncurry (partialDerivDel g)) (Set.Icc 0 t ×ˢ Metric.ball 0 h)) :
    LocallyLipschitzOn (Metric.ball 0 h) (runningMaxFrob g t) := fun z₀ hz₀ ↦ by
  obtain ⟨r, hr, _, _, hlip⟩ :=
    exists_subball_lipschitzOnWith_runningMaxFrob hg hdiff hgEps hgDel hz₀ zero_lt_one
  exact ⟨_, Metric.ball z₀ r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z₀ hr), hlip⟩

/-- Pointwise Fréchet derivative norm bound on `Metric.ball 0 h`:
`‖fderiv ℝ (runningMaxFrob g t) z‖ ≤ sup_{s ∈ [0, t]} √(‖gEps s z‖_F^2 + ‖gDel s z‖_F^2)`. -/
theorem norm_fderiv_runningMaxFrob_le {z : WithLp 2 (ℂ × ℂ)}
    (hg : ContinuousOn (Function.uncurry g) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
    (hdiff : ∀ s ∈ Set.Icc 0 t, DifferentiableOn ℂ (g s) (Metric.ball 0 h))
    (hgEps : ContinuousOn (Function.uncurry (partialDerivEps g)) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
    (hgDel : ContinuousOn (Function.uncurry (partialDerivDel g)) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
    (hz : z ∈ Metric.ball 0 h) :
    ‖fderiv ℝ (runningMaxFrob g t) z‖ ≤
      sSup ((fun s ↦ Real.sqrt (Matrix.matrixFrobNorm (partialDerivEps g s z) ^ 2 +
        Matrix.matrixFrobNorm (partialDerivDel g s z) ^ 2)) '' Set.Icc 0 t) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r, hr, _, hM0, hlip⟩ :=
    exists_subball_lipschitzOnWith_runningMaxFrob hg hdiff hgEps hgDel hz hε
  simpa [Real.coe_toNNReal _ hM0] using norm_fderiv_le_of_lipschitzOn ℝ (ball_mem_nhds z hr) hlip

private lemma gradSup_le_sqrt_sq_add_sq {z : WithLp 2 (ℂ × ℂ)}
    (hgEps : ContinuousOn (Function.uncurry (partialDerivEps g)) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
    (hgDel : ContinuousOn (Function.uncurry (partialDerivDel g)) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
    (hz : z ∈ Metric.ball 0 h) :
    sSup ((fun s ↦ Real.sqrt (Matrix.matrixFrobNorm (partialDerivEps g s z) ^ 2 +
        Matrix.matrixFrobNorm (partialDerivDel g s z) ^ 2)) '' Set.Icc 0 t) ≤
      Real.sqrt (runningMaxFrob (partialDerivEps g) t z ^ 2 +
        runningMaxFrob (partialDerivDel g) t z ^ 2) := by
  rw [csSup_le_iff (bddAbove_gradBound_Icc hgEps hgDel hz)
    (nonempty_Icc.mpr zero_le |>.image _), forall_mem_image]
  exact fun s hs ↦ Real.sqrt_le_sqrt (add_le_add
    (pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _)
      (le_runningMaxFrob (continuousOn_slice hgEps hz) hs) 2)
    (pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _)
      (le_runningMaxFrob (continuousOn_slice hgDel hz) hs) 2))

end DeterministicSobolev

/-- Open ball of radius `h` around `0` in `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))` as a
`TopologicalSpace.Opens` domain for `TauCeti.W1p`. -/
abbrev real4BallOpens (h : ℝ) :
    TopologicalSpace.Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))) :=
  ⟨Metric.ball 0 h, Metric.isOpen_ball⟩

private lemma measurePreserving_symm_restrict_ball (h : ℝ) :
    MeasurePreserving complexPairEquivReal4.symm
      (volume.restrict (real4BallOpens h))
      (volume.restrict (Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h)) := by
  have hmp := measurePreserving_complexPairEquivReal4_symm.restrict_preimage
    (s := Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h) isOpen_ball.measurableSet
  simpa [real4BallOpens, preimage_complexPairEquivReal4_symm_ball] using hmp

private lemma norm_fderiv_comp_symm_le (f : WithLp 2 (ℂ × ℂ) → ℝ)
    (x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))) :
    ‖fderiv ℝ (f ∘ complexPairEquivReal4.symm) x‖ ≤
      ‖fderiv ℝ f (complexPairEquivReal4.symm x)‖ := by
  by_cases hd : DifferentiableAt ℝ f (complexPairEquivReal4.symm x)
  · rw [(hd.hasFDerivAt.comp x
      complexPairEquivReal4.symm.toContinuousLinearEquiv.hasFDerivAt).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    calc ‖(fderiv ℝ f (complexPairEquivReal4.symm x)) (complexPairEquivReal4.symm v)‖
        ≤ ‖fderiv ℝ f (complexPairEquivReal4.symm x)‖ * ‖complexPairEquivReal4.symm v‖ :=
          (fderiv ℝ f (complexPairEquivReal4.symm x)).le_opNorm _
      _ = ‖fderiv ℝ f (complexPairEquivReal4.symm x)‖ * ‖v‖ := by
          rw [LinearIsometryEquiv.norm_map]
  · have hnot : ¬ DifferentiableAt ℝ (f ∘ complexPairEquivReal4.symm) x := fun hc ↦ hd <| by
      have hx_eq := complexPairEquivReal4.apply_symm_apply x
      exact ((hx_eq ▸ hc).comp (complexPairEquivReal4.symm x)
        complexPairEquivReal4.toContinuousLinearEquiv.differentiableAt).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by simp)
    rw [fderiv_zero_of_not_differentiableAt hnot, norm_zero]
    exact norm_nonneg _

private lemma three_add_rpow_le {a b c q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hq : 1 ≤ q) :
    (a + b + c) ^ q ≤ (3 : ℝ) ^ (q - 1) * (a ^ q + b ^ q + c ^ q) := by
  have hconv := convexOn_rpow hq
  have h1 := hconv.2 ha (by positivity : 0 ≤ (b + c) / 2)
    (by positivity : (0 : ℝ) ≤ 1 / 3) (by positivity : (0 : ℝ) ≤ 2 / 3) (by norm_num)
  have h2 := hconv.2 hb hc
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h1 h2
  rw [show (1 / 3 : ℝ) * a + (2 / 3 : ℝ) * ((b + c) / 2) = (a + b + c) / 3 by ring] at h1
  rw [show (1 / 2 : ℝ) * b + (1 / 2 : ℝ) * c = (b + c) / 2 by ring] at h2
  have h3 : ((a + b + c) / 3) ^ q ≤ (a ^ q + b ^ q + c ^ q) / 3 := by linarith
  rw [Real.div_rpow (by positivity) (by positivity)] at h3
  have h4 := (div_le_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ q)).mp h3
  have hpow : (3 : ℝ) ^ q / 3 = (3 : ℝ) ^ (q - 1) := by
    rw [Real.rpow_sub zero_lt_three, Real.rpow_one]
  calc (a + b + c) ^ q ≤ (3 : ℝ) ^ q / 3 * (a ^ q + b ^ q + c ^ q) := by linarith
    _ = (3 : ℝ) ^ (q - 1) * (a ^ q + b ^ q + c ^ q) := by rw [hpow]

section SobolevLift

variable {d : ℕ} {g : ℝ≥0 → WithLp 2 (ℂ × ℂ) → Matrix (Fin d) (Fin d) ℂ} {t p : ℝ≥0} {h : ℝ}
  (hg : ContinuousOn (Function.uncurry g) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
  (hdiff : ∀ s ∈ Set.Icc 0 t, DifferentiableOn ℂ (g s) (Metric.ball 0 h))
  (hgEps : ContinuousOn (Function.uncurry (partialDerivEps g)) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
  (hgDel : ContinuousOn (Function.uncurry (partialDerivDel g)) (Set.Icc 0 t ×ˢ Metric.ball 0 h))
  (hMemF : MemLp (runningMaxFrob g t) ((2 * p : ℝ≥0) : ℝ≥0∞) (volume.restrict (Metric.ball 0 h)))
  (hMemEps : MemLp (runningMaxFrob (partialDerivEps g) t) ((2 * p : ℝ≥0) : ℝ≥0∞)
    (volume.restrict (Metric.ball 0 h)))
  (hMemDel : MemLp (runningMaxFrob (partialDerivDel g) t) ((2 * p : ℝ≥0) : ℝ≥0∞)
    (volume.restrict (Metric.ball 0 h)))

include hg hdiff hgEps hgDel hMemEps hMemDel in
private lemma memLp_dual_fderiv_transported :
    MemLp
      (fun x ↦ (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)))).symm
        (fderiv ℝ (runningMaxFrob g t ∘ complexPairEquivReal4.symm) x))
      ((2 * p : ℝ≥0) : ℝ≥0∞) (volume.restrict (real4BallOpens h)) := by
  have hmp := measurePreserving_symm_restrict_ball h
  have hdom := (hMemEps.comp_measurePreserving hmp).add (hMemDel.comp_measurePreserving hmp)
  have hmeas : Measurable
      (fun x ↦ (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)))).symm
        (fderiv ℝ (runningMaxFrob g t ∘ complexPairEquivReal4.symm) x)) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.measurable.comp (measurable_fderiv ℝ _)
  refine hdom.of_le hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' (real4BallOpens h).isOpen.measurableSet]
  refine Eventually.of_forall fun x hx ↦ ?_
  rw [LinearIsometryEquiv.norm_map]
  have hx' : complexPairEquivReal4.symm x ∈ Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h := by
    change x ∈ Metric.ball 0 h at hx
    rwa [← mem_preimage, preimage_complexPairEquivReal4_symm_ball]
  have h2 := ((norm_fderiv_comp_symm_le (runningMaxFrob g t) x).trans
    (norm_fderiv_runningMaxFrob_le hg hdiff hgEps hgDel hx')).trans
    (gradSup_le_sqrt_sq_add_sq hgEps hgDel hx')
  have ha := runningMaxFrob_nonneg (partialDerivEps g) t (complexPairEquivReal4.symm x)
  have hb := runningMaxFrob_nonneg (partialDerivDel g) t (complexPairEquivReal4.symm x)
  refine h2.trans ?_
  rw [Pi.add_apply, Function.comp_apply, Function.comp_apply,
    Real.norm_of_nonneg (add_nonneg ha hb), ← Real.sqrt_sq (add_nonneg ha hb)]
  exact Real.sqrt_le_sqrt (by nlinarith)

variable [Fact (1 ≤ ((2 * p : ℝ≥0) : ℝ≥0∞))]
include hg hdiff hgEps hgDel hMemF hMemEps hMemDel

/-- The canonical Sobolev lift in `TauCeti.W1p volume (real4BallOpens h) (2 * p)` of the
transported running-maximum Frobenius functional
`runningMaxFrob g t ∘ complexPairEquivReal4.symm`. -/
def runningMaxFrobW1p :
    TauCeti.W1p volume (real4BallOpens h) ((2 * p : ℝ≥0) : ℝ≥0∞) := by
  let uFun := runningMaxFrob g t ∘ complexPairEquivReal4.symm
  have huMem := hMemF.comp_measurePreserving (measurePreserving_symm_restrict_ball h)
  have hgMem := memLp_dual_fderiv_transported hg hdiff hgEps hgDel hMemEps hMemDel
  have hlip : LocallyLipschitzOn (real4BallOpens h) uFun := fun x hx ↦ by
    have hx' : complexPairEquivReal4.symm x ∈ Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h := by
      change x ∈ Metric.ball 0 h at hx
      rwa [← mem_preimage, preimage_complexPairEquivReal4_symm_ball]
    obtain ⟨K, s, hs, hK⟩ := locallyLipschitzOn_runningMaxFrob hg hdiff hgEps hgDel hx'
    refine ⟨K * 1, complexPairEquivReal4.symm ⁻¹' s, ?_,
      hK.comp complexPairEquivReal4.symm.lipschitzWith.lipschitzOnWith (mapsTo_preimage _ _)⟩
    change complexPairEquivReal4.symm ⁻¹' s ∈ 𝓝[Metric.ball 0 h] x
    rw [← preimage_complexPairEquivReal4_symm_ball]
    exact complexPairEquivReal4.symm.continuous.continuousWithinAt.preimage_mem_nhdsWithin'' hs rfl
  exact TauCeti.W1p.mk (huMem.toLp uFun) (hgMem.toLp _)
    (((hlip.hasWeakFDerivOn_fderiv (μ := volume)).congr_ae
      huMem.coeFn_toLp.symm).congr_ae_deriv (by
        filter_upwards [hgMem.coeFn_toLp] with x hx
        ext w; rw [hx, innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]))

/-- Almost-everywhere identification of the value of `runningMaxFrobW1p` with
`runningMaxFrob g t ∘ complexPairEquivReal4.symm`. -/
theorem value_runningMaxFrobW1p_ae :
    TauCeti.W1p.value (runningMaxFrobW1p hg hdiff hgEps hgDel hMemF hMemEps hMemDel)
      =ᵐ[volume.restrict (real4BallOpens h)]
      (runningMaxFrob g t ∘ complexPairEquivReal4.symm) := by
  rw [runningMaxFrobW1p, TauCeti.W1p.value_mk]; exact MemLp.coeFn_toLp _

private lemma gradient_runningMaxFrobW1p_ae :
    TauCeti.W1p.gradient (runningMaxFrobW1p hg hdiff hgEps hgDel hMemF hMemEps hMemDel)
      =ᵐ[volume.restrict (real4BallOpens h)]
      fun x ↦ (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)))).symm
        (fderiv ℝ (runningMaxFrob g t ∘ complexPairEquivReal4.symm) x) := by
  rw [runningMaxFrobW1p, TauCeti.W1p.gradient_mk]; exact MemLp.coeFn_toLp _

/-- Explicit $2p$-power Sobolev norm bound on `Metric.ball 0 h` (`\label{eq:sobolev}`). -/
theorem norm_runningMaxFrobW1p_rpow_le (hp : 1 ≤ p) :
    ‖runningMaxFrobW1p hg hdiff hgEps hgDel hMemF hMemEps hMemDel‖ ^ (2 * (p : ℝ)) ≤
      (3 : ℝ) ^ ((p : ℝ) - 1) *
        ∫ z in Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h,
          (runningMaxFrob g t z ^ (2 * (p : ℝ)) +
            runningMaxFrob (partialDerivEps g) t z ^ (2 * (p : ℝ)) +
            runningMaxFrob (partialDerivDel g) t z ^ (2 * (p : ℝ))) ∂volume := by
  let u := runningMaxFrobW1p hg hdiff hgEps hgDel hMemF hMemEps hMemDel
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h2p0 : ((2 * p : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (by positivity)
  have htoReal : (((2 * p : ℝ≥0) : ℝ≥0∞)).toReal = 2 * (p : ℝ) := by simp
  rw [← Submodule.norm_coe, ← htoReal,
    ← Lp.integral_norm_rpow_eq_norm_rpow h2p0 ENNReal.coe_ne_top
      (u : TauCeti.Sobolev1JetLp volume (real4BallOpens h) ((2 * p : ℝ≥0) : ℝ≥0∞)), htoReal]
  have hmp := measurePreserving_symm_restrict_ball h
  let Φ : WithLp 2 (ℂ × ℂ) → ℝ := fun z ↦
    runningMaxFrob g t z ^ (2 * (p : ℝ)) +
      runningMaxFrob (partialDerivEps g) t z ^ (2 * (p : ℝ)) +
      runningMaxFrob (partialDerivDel g) t z ^ (2 * (p : ℝ))
  have hintΦ : Integrable Φ (volume.restrict (Metric.ball 0 h)) := by
    have hi : ∀ {f : WithLp 2 (ℂ × ℂ) → ℝ}, (∀ z, 0 ≤ f z) →
        MemLp f ((2 * p : ℝ≥0) : ℝ≥0∞) (volume.restrict (Metric.ball 0 h)) →
        Integrable (fun z ↦ f z ^ (2 * (p : ℝ))) (volume.restrict (Metric.ball 0 h)) := fun hf hm ↦
      by simpa [htoReal, Real.norm_of_nonneg (hf _)] using
        hm.integrable_norm_rpow h2p0 ENNReal.coe_ne_top
    exact ((hi (runningMaxFrob_nonneg _ _) hMemF).add
      (hi (runningMaxFrob_nonneg _ _) hMemEps)).add (hi (runningMaxFrob_nonneg _ _) hMemDel)
  have hae : ∀ᵐ x ∂volume.restrict (real4BallOpens h),
      ‖(u : TauCeti.Sobolev1JetLp volume (real4BallOpens h) ((2 * p : ℝ≥0) : ℝ≥0∞)) x‖ ^
        (2 * (p : ℝ)) ≤ (3 : ℝ) ^ ((p : ℝ) - 1) * Φ (complexPairEquivReal4.symm x) := by
    filter_upwards [TauCeti.W1p.norm_apply_sq_ae u,
      value_runningMaxFrobW1p_ae hg hdiff hgEps hgDel hMemF hMemEps hMemDel,
      gradient_runningMaxFrobW1p_ae hg hdiff hgEps hgDel hMemF hMemEps hMemDel,
      ae_restrict_mem (real4BallOpens h).isOpen.measurableSet] with x hsq hval hgrad hx
    have hx' : complexPairEquivReal4.symm x ∈ Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h := by
      change x ∈ Metric.ball 0 h at hx
      rwa [← mem_preimage, preimage_complexPairEquivReal4_symm_ball]
    have hg_le : ‖TauCeti.W1p.gradient u x‖ ^ 2 ≤
        runningMaxFrob (partialDerivEps g) t (complexPairEquivReal4.symm x) ^ 2 +
          runningMaxFrob (partialDerivDel g) t (complexPairEquivReal4.symm x) ^ 2 := by
      rw [hgrad, LinearIsometryEquiv.norm_map]
      have hle_sqrt := ((norm_fderiv_comp_symm_le (runningMaxFrob g t) x).trans
        (norm_fderiv_runningMaxFrob_le hg hdiff hgEps hgDel hx')).trans
        (gradSup_le_sqrt_sq_add_sq hgEps hgDel hx')
      exact (pow_le_pow_left₀ (norm_nonneg _) hle_sqrt 2).trans_eq (Real.sq_sqrt (by positivity))
    have hjet_sq :
        ‖(u : TauCeti.Sobolev1JetLp volume (real4BallOpens h) ((2 * p : ℝ≥0) : ℝ≥0∞)) x‖ ^ 2 ≤
          runningMaxFrob g t (complexPairEquivReal4.symm x) ^ 2 +
            runningMaxFrob (partialDerivEps g) t (complexPairEquivReal4.symm x) ^ 2 +
            runningMaxFrob (partialDerivDel g) t (complexPairEquivReal4.symm x) ^ 2 := by
      rw [hsq, hval, Function.comp_apply, Real.norm_eq_abs, sq_abs]; linarith
    have hrpow_eq : ∀ y : ℝ, 0 ≤ y → (y ^ 2) ^ (p : ℝ) = y ^ (2 * (p : ℝ)) := fun y hy ↦ by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy]; norm_num
    rw [← hrpow_eq _ (norm_nonneg _)]
    refine (Real.rpow_le_rpow (sq_nonneg _) hjet_sq (by positivity)).trans
      ((three_add_rpow_le (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) hpR).trans_eq ?_)
    rw [hrpow_eq _ (runningMaxFrob_nonneg _ _ _),
      hrpow_eq _ (runningMaxFrob_nonneg _ _ _), hrpow_eq _ (runningMaxFrob_nonneg _ _ _)]
  have hint_jet : Integrable
      (fun x ↦ ‖(u : TauCeti.Sobolev1JetLp volume (real4BallOpens h)
        ((2 * p : ℝ≥0) : ℝ≥0∞)) x‖ ^ (2 * (p : ℝ))) (volume.restrict (real4BallOpens h)) := by
    simpa [htoReal] using (Lp.memLp (u : TauCeti.Sobolev1JetLp volume (real4BallOpens h)
      ((2 * p : ℝ≥0) : ℝ≥0∞))).integrable_norm_rpow h2p0 ENNReal.coe_ne_top
  calc ∫ x, ‖(u : TauCeti.Sobolev1JetLp volume (real4BallOpens h)
          ((2 * p : ℝ≥0) : ℝ≥0∞)) x‖ ^ (2 * (p : ℝ)) ∂volume.restrict (real4BallOpens h)
      ≤ ∫ x, (3 : ℝ) ^ ((p : ℝ) - 1) * Φ (complexPairEquivReal4.symm x)
          ∂volume.restrict (real4BallOpens h) :=
        integral_mono_ae hint_jet ((hmp.integrable_comp_of_integrable hintΦ).const_mul _) hae
    _ = (3 : ℝ) ^ ((p : ℝ) - 1) *
          ∫ z in Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h, Φ z ∂volume := by
        rw [integral_const_mul]; congr 1
        exact hmp.integral_comp complexPairEquivReal4.symm.toMeasurableEquiv.measurableEmbedding Φ

end SobolevLift

end Papers.arxiv_2001_01098
