module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salihah Alwadani, Heinz H. Bauschke, Julian
   P. Revalski, Xianfu Wang, "The difference vectors for convex sets and a resolution of the
   geometry conjecture", arXiv:2012.04784, https://arxiv.org/abs/2012.04784. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04784.BanachSpectral
public import PaperLib.Optimization.MonotoneOperator.SeegerProjection
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Banach Contraction Method and Seeger's Algorithm for Difference Vectors

Formalization of Section 6 of Alwadani, Bauschke, Revalski, and Wang, *The difference vectors for
convex sets and a resolution of the geometry conjecture* (`arXiv:2012.04784`), under standard
Lean axioms. Matrix representations and spectral decompositions for `m ∈ {2, 3, 4, 5, 6}` live in
`Papers.arxiv_2012_04784.BanachSpectral` (re-exported here).

## Main declarations

Unless prefixed, all declarations live in `namespace Papers.arxiv_2012_04784`:
- `projAddClosure`, `isFirmlyNonexpansive_projAddClosure`,
  `isFirmlyNonexpansive_id_sub_projAddClosure`, `lipschitzWith_one_id_sub_projAddClosure`,
  `eq_diffDualY_iff_fixedPt_banach`, `id_sub_projAddClosure_half_sub_bT_eq`: fixed-point
  reformulation `(Id - bP)((1/2) • y - bT y) = y`.
- `bT_one_eq_zero`, `norm_half_id_sub_bT_one_le`, `norm_half_id_sub_bT_lt_one_of_le_five`,
  `banachOp`, `contractingWith_banachOp`, `tendsto_banachOp_iterate_diffDualY`,
  `tendsto_neg_bR_adjoint_banachOp_iterate_diffVectV`: Banach contraction convergence for
  `1 ≤ m ≤ 5`.
- `norm_half_id_sub_bT_eq_norm_half_id_add_bT`, `norm_half_id_sub_bT_gt_one_of_seven_le`:
  strict bound `1 < ‖(1/2) • 1 - bT m X‖` for all `m ≥ 7` when `[Nontrivial X]`.
- `seegerSeqC`, `seegerSeqD`, `tendsto_seegerSeqC_add_seegerSeqD`: Seeger's alternating
  projection algorithm.

## Source correspondence

- `finalandarxiv.tex`: Section 6 (, lines
  1974–2084), including , , , and
  .

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2012_04784

open Filter Set Topology
open scoped Fin.NatCast InnerProductSpace Matrix MonotoneOperator NNReal Pointwise

section FixedPointEquation

variable {m : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma isFirmlyNonexpansive_nearestPointProj_of_isClosed_convex {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) :
    IsFirmlyNonexpansive (Metric.nearestPointProj S) := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  intro x y; set p := Metric.nearestPointProj S
  have hx := VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hS_ne hS_closed
    hS_conv x
  have hy := VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hS_ne hS_closed
    hS_conv y
  have hxy := hx.2 _ hy.1; have hyx := hy.2 _ hx.1
  rw [← neg_sub (p x) (p y), inner_neg_right] at hxy
  have hsum : ⟪(y - p y) - (x - p x), p x - p y⟫_ℝ ≤ 0 := by rw [inner_sub_left]; linarith
  rw [show (y - p y) - (x - p x) = (y - x) + (p x - p y) by abel, inner_add_left,
    real_inner_self_eq_norm_sq, ← neg_sub x y, inner_neg_left, real_inner_comm] at hsum
  linarith

private lemma closure_bC_add_bD_props {C : Fin m → Set X} (hC : IsConvexSetFamily C) :
    (closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))))).Nonempty ∧
      IsClosed (closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))))) ∧
      Convex ℝ (closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))))) :=
  ⟨(hC.bC_props.1.add ⟨0, (bD m X).zero_mem⟩).closure, isClosed_closure,
    ((convex_bC fun i ↦ hC.convex i).add (bD m X).convex).closure⟩

/-- The projector `bP := P_{closure(bC C + bD m X)}` (`e:defofbP`). -/
noncomputable def projAddClosure (C : Fin m → Set X) (x : PiLp 2 (fun _ : Fin m ↦ X)) :
    PiLp 2 (fun _ : Fin m ↦ X) :=
  Metric.nearestPointProj (closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))))) x

/-- Definitional unfolding of `projAddClosure`. -/
theorem projAddClosure_def (C : Fin m → Set X) :
    projAddClosure C = fun x ↦ Metric.nearestPointProj
      (closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))))) x := by rfl

/-- Evaluation of `projAddClosure`. -/
@[simp, grind =]
theorem projAddClosure_apply (C : Fin m → Set X) (x : PiLp 2 (fun _ : Fin m ↦ X)) :
    projAddClosure C x = Metric.nearestPointProj
      (closure (bC C + (bD m X : Set (PiLp 2 (fun _ : Fin m ↦ X))))) x := by rfl

/-- `projAddClosure C` is firmly nonexpansive when `IsConvexSetFamily C`. -/
theorem isFirmlyNonexpansive_projAddClosure [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) : IsFirmlyNonexpansive (projAddClosure C) := by
  obtain ⟨hne, hcl, hcv⟩ := closure_bC_add_bD_props hC
  rw [projAddClosure_def]
  exact isFirmlyNonexpansive_nearestPointProj_of_isClosed_convex hne hcl hcv

/-- `Id - projAddClosure C` is firmly nonexpansive when `IsConvexSetFamily C`. -/
theorem isFirmlyNonexpansive_id_sub_projAddClosure [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) : IsFirmlyNonexpansive (fun x ↦ x - projAddClosure C x) :=
  isFirmlyNonexpansive_sub_id_iff.mpr (isFirmlyNonexpansive_projAddClosure hC)

/-- `projAddClosure C` is nonexpansive (`1`-Lipschitz) when `IsConvexSetFamily C`. -/
theorem lipschitzWith_one_projAddClosure [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) : LipschitzWith 1 (projAddClosure C) :=
  (isFirmlyNonexpansive_projAddClosure hC).lipschitzWith_one

/-- `Id - projAddClosure C` is nonexpansive (`1`-Lipschitz) when `IsConvexSetFamily C`. -/
theorem lipschitzWith_one_id_sub_projAddClosure [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) : LipschitzWith 1 (fun x ↦ x - projAddClosure C x) :=
  (isFirmlyNonexpansive_id_sub_projAddClosure hC).lipschitzWith_one

/-- Equivalence between `0 ∈ enlargedDualOp C y` and the fixed-point equation
`(Id - bP)((1/2) • y - bT y) = y` (`e:200805g`). -/
theorem zero_mem_enlargedDualOp_iff_fixedPt_banach [NeZero m] [CompleteSpace X]
    {C : Fin m → Set X} (hC : IsConvexSetFamily C) {y : PiLp 2 (fun _ : Fin m ↦ X)} :
    (0 : PiLp 2 (fun _ : Fin m ↦ X)) ∈ enlargedDualOp C y ↔
      (fun x ↦ x - projAddClosure C x) ((1 / 2 : ℝ) • y - bT m X y) = y := by
  obtain ⟨hne, hcl, hcv⟩ := closure_bC_add_bD_props hC
  rw [zero_mem_enlargedDualOp_iff_mem_convexNormalCone hC]
  set S : Set (PiLp 2 (fun _ : Fin m ↦ X)) := closure (bC C + (bD m X : Set _))
  set e : PiLp 2 (fun _ : Fin m ↦ X) := -((1 / 2 : ℝ) • y) - bT m X y
  have hsum : e + y = (1 / 2 : ℝ) • y - bT m X y := by dsimp only [e]; module
  refine ⟨fun hy ↦ ?_, fun hfix ↦ ?_⟩
  · have hproj := (VariationalAnalysis.mem_convexNormalCone_iff_proj_eq hne hcl hcv
      (VariationalAnalysis.mem_convexNormalCone_iff.mp hy).1).mp hy
    rw [hsum] at hproj; dsimp only; rw [projAddClosure_apply, hproj]; dsimp only [e]; module
  · dsimp only at hfix
    have hproj : Metric.nearestPointProj S (e + y) = e := by
      rw [hsum, ← projAddClosure_apply C ((1 / 2 : ℝ) • y - bT m X y),
        show projAddClosure C ((1 / 2 : ℝ) • y - bT m X y) = ((1 / 2 : ℝ) • y - bT m X y) - y
          from by rw [eq_sub_iff_add_eq, add_comm, eq_comm, ← sub_eq_iff_eq_add]; exact hfix]
      dsimp only [e]; module
    exact (VariationalAnalysis.mem_convexNormalCone_iff_proj_eq hne hcl hcv (by
      rw [← hproj]; exact Metric.nearestPointProj_mem_of_mem_unpSet
        (by rw [Metric.unpSet_eq_univ_of_isClosed_convex hne hcl hcv]; trivial))).mpr hproj

/-- Characterization of `diffDualY hC` via the Banach fixed-point equation (`e:200805g`). -/
theorem eq_diffDualY_iff_fixedPt_banach [NeZero m] [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) {y : PiLp 2 (fun _ : Fin m ↦ X)} :
    y = diffDualY hC ↔
      (fun x ↦ x - projAddClosure C x) ((1 / 2 : ℝ) • y - bT m X y) = y := by
  rw [← zero_mem_enlargedDualOp_iff_fixedPt_banach hC]
  exact ⟨fun h ↦ h ▸ diffDualY_spec hC, diffDualY_unique hC⟩

/-- `diffDualY hC` solves `(Id - bP)((1/2) • y - bT y) = y` (`e:200805g`). -/
theorem id_sub_projAddClosure_half_sub_bT_eq [NeZero m] [CompleteSpace X]
    {C : Fin m → Set X} (hC : IsConvexSetFamily C) :
    diffDualY hC =
      (fun x ↦ x - projAddClosure C x) ((1 / 2 : ℝ) • diffDualY hC - bT m X (diffDualY hC)) :=
  ((eq_diffDualY_iff_fixedPt_banach hC).mp rfl).symm

end FixedPointEquation

section BanachConvergence

/-- For `m = 1`, `bT 1 X = 0`. -/
theorem bT_one_eq_zero (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    bT 1 X = 0 := by
  have hM : skewDispMat 1 = 0 := by rw [skewDispMat_def]; simp
  rw [bT_eq_kroneckerActCLM, hM]; ext x i; simp

/-- Upper bound `‖(1/2) • 1 - bT 1 X‖ ≤ 1 / 2` for `m = 1`. -/
theorem norm_half_id_sub_bT_one_le (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] :
    ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin 1 ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin 1 ↦ X)) -
        bT 1 X‖ ≤ 1 / 2 := by
  rw [bT_one_eq_zero, sub_zero]
  exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ by simp [norm_smul]

/-- For every `1 ≤ m ≤ 5`, `(1/2) • 1 - bT m X` is a strict contraction (`opNorm < 1`). -/
theorem norm_half_id_sub_bT_lt_one_of_le_five {m : ℕ} [NeZero m] (hm : m ≤ 5) (X : Type*)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
        bT m X‖ < 1 := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h1_lt : ∀ n : ℕ, 1 < n → (1 : ℝ) < Real.sqrt n := fun n hn ↦ by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hn)
  interval_cases m
  · exact lt_of_le_of_lt (norm_half_id_sub_bT_one_le X) (by norm_num)
  · exact lt_of_le_of_lt (norm_half_id_sub_bT_two_le X) (by norm_num)
  · exact lt_of_le_of_lt (norm_half_id_sub_bT_three_le X)
      ((div_lt_one (by positivity)).mpr (h1_lt 3 (by decide)))
  · exact lt_of_le_of_lt (norm_half_id_sub_bT_four_le X)
      ((div_lt_one (by positivity)).mpr (h1_lt 2 (by decide)))
  · refine lt_of_le_of_lt (norm_half_id_sub_bT_five_le X) ((Real.sqrt_lt' one_pos).mpr ?_)
    have : (1 : ℝ) < Real.sqrt 5 := h1_lt 5 (by decide)
    have : 1 / (2 * Real.sqrt 5) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith

variable {m : ℕ} [NeZero m] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Fixed-point operator `x ↦ (Id - bP)((1/2) • x - bT x)` used to solve `e:200805g`. -/
noncomputable def banachOp (C : Fin m → Set X) (x : PiLp 2 (fun _ : Fin m ↦ X)) :
    PiLp 2 (fun _ : Fin m ↦ X) :=
  (fun y ↦ y - projAddClosure C y) ((1 / 2 : ℝ) • x - bT m X x)

/-- Definitional unfolding of `banachOp`. -/
theorem banachOp_def (C : Fin m → Set X) :
    banachOp C = fun x ↦ (fun y ↦ y - projAddClosure C y) ((1 / 2 : ℝ) • x - bT m X x) := by rfl

/-- Evaluation of `banachOp`. -/
@[simp, grind =]
theorem banachOp_apply (C : Fin m → Set X) (x : PiLp 2 (fun _ : Fin m ↦ X)) :
    banachOp C x =
      ((1 / 2 : ℝ) • x - bT m X x) - projAddClosure C ((1 / 2 : ℝ) • x - bT m X x) := by rfl

/-- `banachOp C` is `‖(1/2) • 1 - bT m X‖₊`-Lipschitz. -/
theorem lipschitzWith_banachOp [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    LipschitzWith
      ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
          bT m X‖₊ (banachOp C) := by
  simpa [banachOp_def, Function.comp_def, one_mul] using
    (lipschitzWith_one_id_sub_projAddClosure hC).comp ((1 / 2 : ℝ) •
      (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bT m X).lipschitzWith

/-- When `m ≤ 5`, `banachOp C` is a Banach contraction (`ContractingWith`). -/
theorem contractingWith_banachOp (hm : m ≤ 5) [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) :
    ContractingWith
      ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
          bT m X‖₊ (banachOp C) :=
  ⟨by simpa [← NNReal.coe_lt_coe] using norm_half_id_sub_bT_lt_one_of_le_five hm X,
    lipschitzWith_banachOp hC⟩

/-- Fixed points of `banachOp C` are characterized by equality with `diffDualY hC`. -/
theorem isFixedPt_banachOp_iff_eq_diffDualY [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) {y : PiLp 2 (fun _ : Fin m ↦ X)} :
    Function.IsFixedPt (banachOp C) y ↔ y = diffDualY hC :=
  (eq_diffDualY_iff_fixedPt_banach hC).symm

/-- For `1 ≤ m ≤ 5`, Banach iteration of `banachOp C` converges strongly to `diffDualY hC`. -/
theorem tendsto_banachOp_iterate_diffDualY (hm : m ≤ 5) [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) (x₀ : PiLp 2 (fun _ : Fin m ↦ X)) :
    Tendsto (fun n ↦ (banachOp C)^[n] x₀) atTop (𝓝 (diffDualY hC)) := by
  have hc := contractingWith_banachOp hm hC
  rw [hc.fixedPoint_unique ((isFixedPt_banachOp_iff_eq_diffDualY hC).mpr rfl)]
  exact hc.tendsto_iterate_fixedPoint x₀

/-- For `1 ≤ m ≤ 5`, `-bR*` applied to Banach iterates converges strongly to `diffVectV hC`. -/
theorem tendsto_neg_bR_adjoint_banachOp_iterate_diffVectV (hm : m ≤ 5) [CompleteSpace X]
    {C : Fin m → Set X} (hC : IsConvexSetFamily C) (x₀ : PiLp 2 (fun _ : Fin m ↦ X)) :
    Tendsto (fun n ↦ -(bR m X).adjoint ((banachOp C)^[n] x₀)) atTop (𝓝 (diffVectV hC)) := by
  rw [diffVectV_eq_neg_bR_adjoint_diffDualY hC]
  exact ((bR m X).adjoint.continuous.neg.tendsto (diffDualY hC)).comp
    (tendsto_banachOp_iterate_diffDualY hm hC x₀)

end BanachConvergence

section NonContractionSevenLe

private lemma opNorm_eq_of_norm_apply_eq {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F] {A B : E →L[ℝ] F}
    (h : ∀ x, ‖A x‖ = ‖B x‖) : ‖A‖ = ‖B‖ :=
  le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ by
      rw [h x]; exact ContinuousLinearMap.le_opNorm B x)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ by
      rw [← h x]; exact ContinuousLinearMap.le_opNorm A x)

/-- Norm symmetry `‖(1/2) • 1 - bT m X‖ = ‖(1/2) • 1 + bT m X‖` via skew-symmetry of `bT`. -/
theorem norm_half_id_sub_bT_eq_norm_half_id_add_bT (m : ℕ) [NeZero m] (X : Type*)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
        bT m X‖ =
      ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
        bT m X‖ := by
  refine opNorm_eq_of_norm_apply_eq fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  change ‖(1 / 2 : ℝ) • x - bT m X x‖ ^ 2 = ‖(1 / 2 : ℝ) • x + bT m X x‖ ^ 2
  rw [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_left, inner_bT_self, mul_zero]; ring

private lemma exp_two_pi_mul_div_ne_one {m n : ℕ} (hn0 : 0 < n) (hnm : n < m) :
    Complex.exp (((2 * Real.pi * (n : ℝ) / m : ℝ) : ℂ) * Complex.I) ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
  set θ : ℝ := 2 * Real.pi * (n : ℝ) / m
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_trans hn0 hnm)
  have hθ0 : 0 < θ := by positivity
  have hθ2π : θ < 2 * Real.pi := by
    dsimp only [θ]; rw [div_lt_iff₀ hm0]
    nlinarith [Real.pi_pos, show (n : ℝ) < m from Nat.cast_lt.mpr hnm]
  have hcos_lt : Real.cos θ < 1 := by
    rcases le_or_gt θ Real.pi with hle | hgt
    · simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, hle⟩ hθ0
    · simpa [Real.cos_zero, Real.cos_two_pi_sub] using Real.strictAntiOn_cos
        ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith, by linarith⟩ (by linarith : 0 < 2 * Real.pi - θ)
  linarith

private lemma sum_cos_sin_two_pi_mul {m n : ℕ} (hn0 : 0 < n) (hnm : n < m) :
    (∑ k : Fin m, Real.cos (n * (2 * Real.pi * (k : ℝ) / m))) = 0 ∧
      (∑ k : Fin m, Real.sin (n * (2 * Real.pi * (k : ℝ) / m))) = 0 := by
  let ω : ℂ := Complex.exp (((2 * Real.pi * (n : ℝ) / m : ℝ) : ℂ) * Complex.I)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hωm : ω ^ m = 1 := by
    dsimp only [ω]; rw [← Complex.exp_nat_mul, show (m : ℂ) * (((2 * Real.pi * (n : ℝ) / m : ℝ) :
        ℂ) * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hm0],
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hsum0 : ∑ k : Fin m, ω ^ (k : ℕ) = 0 := by
    rw [← Finset.sum_range, geom_sum_eq (exp_two_pi_mul_div_ne_one hn0 hnm), hωm, sub_self,
      zero_div]
  have hpow : ∀ k : Fin m, ω ^ (k : ℕ) =
      Complex.exp (((n * (2 * Real.pi * (k : ℝ) / m) : ℝ) : ℂ) * Complex.I) := fun k ↦ by
    dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hre := congrArg Complex.re hsum0; have him := congrArg Complex.im hsum0
  rw [Complex.re_sum, Complex.zero_re] at hre; rw [Complex.im_sum, Complex.zero_im] at him
  simp_rw [hpow, Complex.exp_ofReal_mul_I_re] at hre
  simp_rw [hpow, Complex.exp_ofReal_mul_I_im] at him
  exact ⟨hre, him⟩

/-- For every `m ≥ 7` and nontrivial `X`, the operator norm satisfies
`1 < ‖(1/2) • 1 - bT m X‖`, so `(1/2) • 1 - bT m X` is never a Banach contraction. -/
theorem norm_half_id_sub_bT_gt_one_of_seven_le {m : ℕ} [NeZero m] (hm : 7 ≤ m) (X : Type*)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [Nontrivial X] :
    1 < ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
      bT m X‖ := by
  obtain ⟨a, ha⟩ := exists_ne (0 : X)
  let x₀ : X := ‖a‖⁻¹ • a
  have hx₀ : ‖x₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  let c : Fin m → ℝ := fun k ↦ Real.cos (2 * Real.pi * (k : ℝ) / m)
  let w : PiLp 2 (fun _ : Fin m ↦ X) := WithLp.toLp 2 (fun k : Fin m ↦ c k • x₀)
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsum1 := (sum_cos_sin_two_pi_mul (m := m) (n := 1) (by omega) (by omega)).1
  have hsum2 := sum_cos_sin_two_pi_mul (m := m) (n := 2) (by omega) (by omega)
  have hw_mem : w ∈ (bD m X)ᗮ := by
    rw [mem_bD_orthogonal_iff]; change (∑ k : Fin m, c k • x₀) = 0
    rw [← Finset.sum_smul, show ∑ k : Fin m, c k = 0 from by simpa [c] using hsum1, zero_smul]
  have hw_norm_sq : ‖w‖ ^ 2 = (m : ℝ) / 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ k : Fin m, ‖w k‖ ^ 2 =
        1 / 2 + Real.cos ((2 : ℕ) * (2 * Real.pi * (k : ℝ) / m)) / 2 := fun k ↦ by
      change ‖c k • x₀‖ ^ 2 = _
      rw [norm_smul, Real.norm_eq_abs, hx₀, mul_one, sq_abs]
      dsimp only [c]; rw [Real.cos_sq]; simp [mul_assoc]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div, hsum2.1, zero_div, add_zero]; ring
  have hcos_sub : ∀ k : Fin m,
      c (k - 1) = Real.cos (2 * Real.pi * (k : ℝ) / m - 2 * Real.pi / m) := fun k ↦ by
    dsimp only [c]; by_cases hk0 : k = 0
    · subst hk0
      have hval : ((0 - 1 : Fin m) : ℕ) = m - 1 := by
        rw [zero_sub, Fin.val_neg', Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m),
          Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      rw [hval, Fin.val_zero, Nat.cast_zero, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one,
        mul_zero, zero_div, zero_sub, Real.cos_neg, ← Real.cos_two_pi_sub]
      congr 1; field_simp [hm0.ne']; ring
    · have hk1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr fun h ↦ hk0 (Fin.ext h)
      rw [Fin.val_sub_one_of_ne_zero hk0, Nat.cast_sub hk1, Nat.cast_one]; congr 1; ring
  have hinner : 2 * ⟪w, bR m X w⟫_ℝ = (m : ℝ) * Real.cos (2 * Real.pi / m) := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    have hterm : ∀ k : Fin m, 2 * ⟪w k, bR m X w k⟫_ℝ = Real.cos (2 * Real.pi / m) +
        Real.cos (2 * (2 * Real.pi * (k : ℝ) / m)) * Real.cos (2 * Real.pi / m) +
        Real.sin (2 * (2 * Real.pi * (k : ℝ) / m)) * Real.sin (2 * Real.pi / m) := fun k ↦ by
      rw [bR_apply]; change 2 * ⟪c k • x₀, c (k - 1) • x₀⟫_ℝ = _
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hx₀, one_pow,
        mul_one, hcos_sub k]
      set α := 2 * Real.pi * (k : ℝ) / m; set δ := 2 * Real.pi / m
      change 2 * (Real.cos α * Real.cos (α - δ)) = _
      rw [← mul_assoc, Real.two_mul_cos_mul_cos, show α - (α - δ) = δ by ring,
        show α + (α - δ) = 2 * α - δ by ring, Real.cos_sub]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, show (∑ k : Fin m, Real.cos (2 * (2 * Real.pi * (k : ℝ) /
        m))) = 0 from by simpa [Nat.cast_ofNat] using hsum2.1,
      show (∑ k : Fin m, Real.sin (2 * (2 * Real.pi * (k : ℝ) / m))) = 0 from by
        simpa [Nat.cast_ofNat] using hsum2.2, zero_mul, add_zero]
  let u := ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X) w
  have hu_norm_sq : ‖u‖ ^ 2 = (m : ℝ) * (1 - Real.cos (2 * Real.pi / m)) := by
    have hbRw : ‖bR m X w‖ = ‖w‖ := by
      simpa [dist_zero_right] using (isometry_bR m X).dist_eq w 0
    change ‖w - bR m X w‖ ^ 2 = _; rw [norm_sub_sq_real, hbRw, hw_norm_sq, hinner]; ring
  have hcos_gt : 1 / 2 < Real.cos (2 * Real.pi / m) := by
    rw [← Real.cos_pi_div_three]
    refine Real.strictAntiOn_cos ⟨by positivity, ?_⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
    · rw [div_le_iff₀ hm0]
      nlinarith [Real.pi_pos, show (2 : ℝ) ≤ m from by exact_mod_cast (by omega : 2 ≤ m)]
    · rw [div_lt_div_iff₀ hm0 (by norm_num)]
      nlinarith [Real.pi_pos, show (6 : ℝ) < m from by exact_mod_cast (by omega : 6 < m)]
  have hu_lt_w : ‖u‖ < ‖w‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg w)
    (by rw [hu_norm_sq, hw_norm_sq]; nlinarith [hm0, hcos_gt])
  have hact : ((1 / 2 : ℝ) •
      (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) + bT m X) u = w :=
    half_id_add_bT_one_sub_of_mem_bD_orthogonal m X hw_mem
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun hu0 ↦ by
    have hw0 : w = 0 := by rw [← hact, hu0, map_zero]
    rw [hw0, norm_zero, zero_pow two_ne_zero] at hw_norm_sq; linarith [hm0]
  have h1 : ‖u‖ <
      ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
          bT m X‖ * ‖u‖ := by
    calc ‖u‖ < ‖w‖ := hu_lt_w
      _ = ‖((1 / 2 : ℝ) •
            (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
            bT m X) u‖ := by rw [hact]
      _ ≤ _ := ContinuousLinearMap.le_opNorm _ u
  rw [norm_half_id_sub_bT_eq_norm_half_id_add_bT]
  exact lt_of_mul_lt_mul_right (by simpa only [one_mul] using h1) hu_pos.le

end NonContractionSevenLe

section SeegerAlgorithm

variable {m : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Left sequence `c_n := P_{bC}(x - d_{n-1})` of Seeger's algorithm (`f:Seeger`). -/
noncomputable def seegerSeqC (C : Fin m → Set X) (x d₀ : PiLp 2 (fun _ : Fin m ↦ X))
    (n : ℕ) : PiLp 2 (fun _ : Fin m ↦ X) :=
  MonotoneOperator.seegerLeft (bC C) (bD m X : Set _) x d₀ n

/-- Definitional unfolding of `seegerSeqC`. -/
theorem seegerSeqC_def (C : Fin m → Set X) (x d₀ : PiLp 2 (fun _ : Fin m ↦ X)) :
    seegerSeqC C x d₀ = MonotoneOperator.seegerLeft (bC C) (bD m X : Set _) x d₀ := by rfl

/-- Evaluation of `seegerSeqC`. -/
@[simp, grind =]
theorem seegerSeqC_apply (C : Fin m → Set X) (x d₀ : PiLp 2 (fun _ : Fin m ↦ X)) (n : ℕ) :
    seegerSeqC C x d₀ n = MonotoneOperator.seegerLeft (bC C) (bD m X : Set _) x d₀ n := by rfl

/-- Right sequence `d_n := P_{bD}(x - c_n)` of Seeger's algorithm (`f:Seeger`). -/
noncomputable def seegerSeqD (C : Fin m → Set X) (x d₀ : PiLp 2 (fun _ : Fin m ↦ X))
    (n : ℕ) : PiLp 2 (fun _ : Fin m ↦ X) :=
  MonotoneOperator.seegerRight (bC C) (bD m X : Set _) x d₀ n

/-- Definitional unfolding of `seegerSeqD`. -/
theorem seegerSeqD_def (C : Fin m → Set X) (x d₀ : PiLp 2 (fun _ : Fin m ↦ X)) :
    seegerSeqD C x d₀ = MonotoneOperator.seegerRight (bC C) (bD m X : Set _) x d₀ := by rfl

/-- Evaluation of `seegerSeqD`. -/
@[simp, grind =]
theorem seegerSeqD_apply (C : Fin m → Set X) (x d₀ : PiLp 2 (fun _ : Fin m ↦ X)) (n : ℕ) :
    seegerSeqD C x d₀ n = MonotoneOperator.seegerRight (bC C) (bD m X : Set _) x d₀ n := by rfl

/-- Initial right iterate `seegerSeqD C x d₀ 0 = d₀`. -/
theorem seegerSeqD_zero (C : Fin m → Set X) (x d₀ : PiLp 2 (fun _ : Fin m ↦ X)) :
    seegerSeqD C x d₀ 0 = d₀ := by rw [seegerSeqD_def, MonotoneOperator.seegerRight_zero]

/-- Recursive equation `c_{n+1} = P_{bC}(x - d_n)` (`f:Seeger`). -/
theorem seegerSeqC_succ (C : Fin m → Set X) (x d₀ : PiLp 2 (fun _ : Fin m ↦ X)) (n : ℕ) :
    seegerSeqC C x d₀ (n + 1) = Metric.nearestPointProj (bC C) (x - seegerSeqD C x d₀ n) := by
  rw [seegerSeqC_def, seegerSeqD_def, MonotoneOperator.seegerLeft_succ]

/-- Recursive equation `c_n = P_{bC}(x - d_{n-1})` for `n ≥ 1` (`f:Seeger`). -/
theorem seegerSeqC_eq_of_one_le (C : Fin m → Set X) (x d₀ : PiLp 2 (fun _ : Fin m ↦ X))
    {n : ℕ} (hn : 1 ≤ n) :
    seegerSeqC C x d₀ n = Metric.nearestPointProj (bC C) (x - seegerSeqD C x d₀ (n - 1)) := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ k => exact seegerSeqC_succ C x d₀ k

/-- Recursive equation `d_{n+1} = P_{bD}(x - c_{n+1})` (`f:Seeger`). -/
theorem seegerSeqD_succ (C : Fin m → Set X) (x d₀ : PiLp 2 (fun _ : Fin m ↦ X)) (n : ℕ) :
    seegerSeqD C x d₀ (n + 1) =
      Metric.nearestPointProj (bD m X : Set _) (x - seegerSeqC C x d₀ (n + 1)) := by
  rw [seegerSeqD_def, seegerSeqC_def, MonotoneOperator.seegerRight_succ_eq_proj_sub_seegerLeft]

/-- Recursive equation `d_{n+1} = bP_D(x - c_{n+1})` (`f:Seeger`). -/
theorem seegerSeqD_succ_eq_bP_D [NeZero m] [CompleteSpace X] (C : Fin m → Set X)
    (x d₀ : PiLp 2 (fun _ : Fin m ↦ X)) (n : ℕ) :
    seegerSeqD C x d₀ (n + 1) = bP_D m X (x - seegerSeqC C x d₀ (n + 1)) := by
  rw [seegerSeqD_succ, nearestPointProj_bD_eq_bP_D]

/-- Recursive equation `d_n = P_{bD}(x - c_n)` for `n ≥ 1` (`f:Seeger`). -/
theorem seegerSeqD_eq_of_one_le (C : Fin m → Set X) (x d₀ : PiLp 2 (fun _ : Fin m ↦ X))
    {n : ℕ} (hn : 1 ≤ n) :
    seegerSeqD C x d₀ n = Metric.nearestPointProj (bD m X : Set _) (x - seegerSeqC C x d₀ n) := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ k => exact seegerSeqD_succ C x d₀ k

/-- Recursive equation `d_n = bP_D(x - c_n)` for `n ≥ 1` (`f:Seeger`). -/
theorem seegerSeqD_eq_bP_D_of_one_le [NeZero m] [CompleteSpace X] (C : Fin m → Set X)
    (x d₀ : PiLp 2 (fun _ : Fin m ↦ X)) {n : ℕ} (hn : 1 ≤ n) :
    seegerSeqD C x d₀ n = bP_D m X (x - seegerSeqC C x d₀ n) := by
  rw [seegerSeqD_eq_of_one_le C x d₀ hn, nearestPointProj_bD_eq_bP_D]

/-- Convergence of Seeger's algorithm: `c_n + d_n → projAddClosure C x` (`f:Seeger`). -/
theorem tendsto_seegerSeqC_add_seegerSeqD [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) (x d₀ : PiLp 2 (fun _ : Fin m ↦ X)) :
    Tendsto (fun n ↦ seegerSeqC C x d₀ n + seegerSeqD C x d₀ n) atTop
      (𝓝 (projAddClosure C x)) := by
  obtain ⟨hCb_ne, hCb_cl, hCb_cv⟩ := hC.bC_props
  simpa only [seegerSeqC_def, seegerSeqD_def, ← MonotoneOperator.seegerSum_apply,
    projAddClosure_def] using MonotoneOperator.tendsto_seegerSum_nearestPointProj_closure_add
    hCb_ne hCb_cl hCb_cv ⟨0, (bD m X).zero_mem⟩
    (by rw [bD_def]; exact MonotoneOperator.isClosed_diagonalSubmodule m X) (bD m X).convex x d₀

end SeegerAlgorithm

end Papers.arxiv_2012_04784
