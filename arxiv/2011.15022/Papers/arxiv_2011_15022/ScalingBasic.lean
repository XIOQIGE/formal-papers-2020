module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Deep Sarkar, "Boundary behaviour of
   the Span metric and its higher-order curvatures", arXiv:2011.15022 (v1),
   https://arxiv.org/abs/2011.15022v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Calculus.FDeriv.OfReal

/-!
# $C^2$ Boundary Geometry, Affine Scaling Maps, and Limit Half-Space

This module formalizes local $C^2$ defining functions, $C^2$-smooth boundary points and domains
(with concrete instantiations on disks and annuli), the affine scaling maps $T_w$ and rescaled
defining functions $\psi_w$, the limiting normal vector $\omega$ and half-space $\mathcal{H}$,
and locally uniform convergence $\psi_{p_n} \to \psi_\infty$, under standard Lean axioms, for
Amar Deep Sarkar, *Boundary behaviour of the Span metric and its higher-order curvatures*
(`arXiv:2011.15022v1`).

## Main declarations

* `Papers.arxiv_2011_15022.IsLocalC2DefiningFunction`,
  `Papers.arxiv_2011_15022.IsC2BoundaryPoint`, `Papers.arxiv_2011_15022.IsC2SmoothDomain`:
  local $C^2$ defining functions, $C^2$-smooth boundary points, and bounded $C^2$-smooth domains,
  instantiated on disks (`isC2BoundaryPoint_ball`, `isC2SmoothDomain_ball`) and annuli
  (`isC2BoundaryPoint_annulus_outer`, `isC2BoundaryPoint_annulus_inner`,
  `isC2SmoothDomain_annulus`).
* `Papers.arxiv_2011_15022.scalingMap`, `Papers.arxiv_2011_15022.scalingMapInv`,
  `Papers.arxiv_2011_15022.scaledDomain`, `Papers.arxiv_2011_15022.scaledLocalDomain`,
  `Papers.arxiv_2011_15022.scaledDefiningFun`, `Papers.arxiv_2011_15022.limitNormalVec`,
  `Papers.arxiv_2011_15022.limitDefiningFun`, `Papers.arxiv_2011_15022.limitHalfSpace`:
  affine scaling maps $T_w(z) = (z - w) / (-\psi(w))$, rescaled defining functions $\psi_w$,
  limiting half-space $\mathcal{H}$, and locally uniform convergence $\psi_{p_n} \to \psi_\infty$.

## Source correspondence

* `main.tex`, Section 2 (,
  lines 359–374, 394–397):
  `IsLocalC2DefiningFunction`, `IsC2BoundaryPoint`, `IsC2SmoothDomain`, `scalingMap`,
  `scalingMapInv`, `scaledDomain`, `scaledLocalDomain`, `scaledDefiningFun`, `limitNormalVec`,
  `limitDefiningFun`, `limitHalfSpace`,
  `IsLocalC2DefiningFunction.tendstoLocallyUniformly_scaledDefiningFun`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2011_15022

/-! ### $C^2$-smooth boundary points, local defining functions, and concrete witnesses -/

/-- `ψ : ℂ → ℝ` is a local $C^2$ defining function for `D ⊆ ℂ` on an open neighborhood `U` of a
boundary point `p ∈ frontier D` if `ψ` is $C^2$ on `U`, `U ∩ D = {z ∈ U | ψ z < 0}`,
`U ∩ frontier D = {z ∈ U | ψ z = 0}`, and `fderiv ℝ ψ` is nonvanishing along `U ∩ frontier D`. -/
def IsLocalC2DefiningFunction (D U : Set ℂ) (p : ℂ) (ψ : ℂ → ℝ) : Prop :=
  IsOpen U ∧ p ∈ U ∧ p ∈ frontier D ∧ ContDiffOn ℝ 2 ψ U ∧
    U ∩ D = {z ∈ U | ψ z < 0} ∧ U ∩ frontier D = {z ∈ U | ψ z = 0} ∧
    ∀ q ∈ U ∩ frontier D, fderiv ℝ ψ q ≠ 0

/-- Definitional characterization of `IsLocalC2DefiningFunction`. -/
theorem isLocalC2DefiningFunction_def (D U : Set ℂ) (p : ℂ) (ψ : ℂ → ℝ) :
    IsLocalC2DefiningFunction D U p ψ ↔
      IsOpen U ∧ p ∈ U ∧ p ∈ frontier D ∧ ContDiffOn ℝ 2 ψ U ∧
        U ∩ D = {z ∈ U | ψ z < 0} ∧ U ∩ frontier D = {z ∈ U | ψ z = 0} ∧
        ∀ q ∈ U ∩ frontier D, fderiv ℝ ψ q ≠ 0 := Iff.rfl

/-- Simp characterization of `IsLocalC2DefiningFunction`. -/
@[simp, grind =]
theorem isLocalC2DefiningFunction_iff {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ} :
    IsLocalC2DefiningFunction D U p ψ ↔
      IsOpen U ∧ p ∈ U ∧ p ∈ frontier D ∧ ContDiffOn ℝ 2 ψ U ∧
        U ∩ D = {z ∈ U | ψ z < 0} ∧ U ∩ frontier D = {z ∈ U | ψ z = 0} ∧
        ∀ q ∈ U ∩ frontier D, fderiv ℝ ψ q ≠ 0 := Iff.rfl

/-- Restricting a local $C^2$ defining function to an open neighborhood `V ⊆ U` of `p` preserves
`IsLocalC2DefiningFunction`. -/
theorem IsLocalC2DefiningFunction.mono {D U V : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (h : IsLocalC2DefiningFunction D U p ψ) (hV : IsOpen V) (hpV : p ∈ V) (hVU : V ⊆ U) :
    IsLocalC2DefiningFunction D V p ψ := by
  rcases h with ⟨_, _, hpF, hC2, hUD, hUF, hgrad⟩
  refine ⟨hV, hpV, hpF, hC2.mono hVU, ?_, ?_, fun q ⟨hqV, hqF⟩ ↦ hgrad q ⟨hVU hqV, hqF⟩⟩ <;>
    ext z <;> simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  · exact ⟨fun ⟨hzV, hzD⟩ ↦ ⟨hzV, ((Set.ext_iff.mp hUD z).mp ⟨hVU hzV, hzD⟩).2⟩,
      fun ⟨hzV, hψ⟩ ↦ ⟨hzV, ((Set.ext_iff.mp hUD z).mpr ⟨hVU hzV, hψ⟩).2⟩⟩
  · exact ⟨fun ⟨hzV, hzF⟩ ↦ ⟨hzV, ((Set.ext_iff.mp hUF z).mp ⟨hVU hzV, hzF⟩).2⟩,
      fun ⟨hzV, hψ⟩ ↦ ⟨hzV, ((Set.ext_iff.mp hUF z).mpr ⟨hVU hzV, hψ⟩).2⟩⟩

/-- Membership in `U ∩ D` is equivalent to `z ∈ U ∧ ψ z < 0`. -/
theorem IsLocalC2DefiningFunction.mem_inter_iff {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (h : IsLocalC2DefiningFunction D U p ψ) {z : ℂ} :
    z ∈ U ∩ D ↔ z ∈ U ∧ ψ z < 0 := by rw [h.2.2.2.2.1]; rfl

/-- Membership in `U ∩ frontier D` is equivalent to `z ∈ U ∧ ψ z = 0`. -/
theorem IsLocalC2DefiningFunction.mem_inter_frontier_iff {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (h : IsLocalC2DefiningFunction D U p ψ) {z : ℂ} :
    z ∈ U ∩ frontier D ↔ z ∈ U ∧ ψ z = 0 := by rw [h.2.2.2.2.2.1]; rfl

/-- A local defining function vanishes at its basepoint `p`. -/
theorem IsLocalC2DefiningFunction.apply_self {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (h : IsLocalC2DefiningFunction D U p ψ) : ψ p = 0 :=
  (h.mem_inter_frontier_iff.mp ⟨h.2.1, h.2.2.1⟩).2

/-- A local $C^2$ defining function is $C^2$ at every point of `U`. -/
lemma IsLocalC2DefiningFunction.contDiffAt {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (h : IsLocalC2DefiningFunction D U p ψ) {z : ℂ} (hz : z ∈ U) :
    ContDiffAt ℝ 2 ψ z := h.2.2.2.1.contDiffAt (h.1.mem_nhds hz)

/-- A local $C^2$ defining function is real-differentiable at every point of `U`. -/
lemma IsLocalC2DefiningFunction.differentiableAt {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (h : IsLocalC2DefiningFunction D U p ψ) {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℝ ψ z := (h.contDiffAt hz).differentiableAt (by decide)

/-- A point `p ∈ ℂ` is a $C^2$-smooth boundary point of `D ⊆ ℂ` if it admits a local $C^2$ defining
function on some open neighborhood `U`. -/
def IsC2BoundaryPoint (D : Set ℂ) (p : ℂ) : Prop :=
  ∃ U ψ, IsLocalC2DefiningFunction D U p ψ

/-- Definitional characterization of `IsC2BoundaryPoint`. -/
theorem isC2BoundaryPoint_def (D : Set ℂ) (p : ℂ) :
    IsC2BoundaryPoint D p ↔ ∃ U ψ, IsLocalC2DefiningFunction D U p ψ := Iff.rfl

/-- Simp characterization of `IsC2BoundaryPoint`. -/
@[simp, grind =]
theorem isC2BoundaryPoint_iff {D : Set ℂ} {p : ℂ} :
    IsC2BoundaryPoint D p ↔ ∃ U ψ, IsLocalC2DefiningFunction D U p ψ := Iff.rfl

/-- Every $C^2$-smooth boundary point of `D` belongs to `frontier D`. -/
theorem IsC2BoundaryPoint.mem_frontier {D : Set ℂ} {p : ℂ} (h : IsC2BoundaryPoint D p) :
    p ∈ frontier D := by obtain ⟨_, _, hψ⟩ := h; exact hψ.2.2.1

/-- A planar set `D ⊆ ℂ` is a bounded $C^2$-smooth domain if it is open, connected, bounded, and
every point of `frontier D` is a $C^2$-smooth boundary point. -/
def IsC2SmoothDomain (D : Set ℂ) : Prop :=
  IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧ ∀ p ∈ frontier D, IsC2BoundaryPoint D p

/-- Definitional characterization of `IsC2SmoothDomain`. -/
theorem isC2SmoothDomain_def (D : Set ℂ) :
    IsC2SmoothDomain D ↔
      IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
        ∀ p ∈ frontier D, IsC2BoundaryPoint D p := Iff.rfl

/-- Simp characterization of `IsC2SmoothDomain`. -/
@[simp, grind =]
theorem isC2SmoothDomain_iff {D : Set ℂ} :
    IsC2SmoothDomain D ↔
      IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
        ∀ p ∈ frontier D, IsC2BoundaryPoint D p := Iff.rfl

private lemma fderiv_norm_sq_sub_const_ne_zero {c q : ℂ} {r : ℝ} (hr : 0 < r)
    (hq : q ∈ Metric.sphere c r) :
    fderiv ℝ (fun z : ℂ ↦ ‖z - c‖ ^ 2 - r ^ 2) q ≠ 0 := by
  have hd : HasFDerivAt (fun z : ℂ ↦ ‖z - c‖ ^ 2 - r ^ 2)
      ((2 • (innerSL ℝ (q - c)).comp (ContinuousLinearMap.id ℝ ℂ)) - 0) q :=
    ((hasFDerivAt_id q).sub_const c).norm_sq.sub (hasFDerivAt_const (r ^ 2) q)
  intro hzero
  have happ := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L (q - c)) (hd.fderiv.symm.trans hzero)
  simp only [zero_apply, sub_zero, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    nsmul_eq_mul, Nat.cast_ofNat] at happ
  rw [mem_sphere_iff_norm.mp hq] at happ
  linarith [pow_pos hr 2]

/-- Every point on `Metric.sphere c r` (`0 < r`) is a $C^2$-smooth boundary point of
`Metric.ball c r`. -/
theorem isC2BoundaryPoint_ball {c p : ℂ} {r : ℝ} (hr : 0 < r) (hp : p ∈ Metric.sphere c r) :
    IsC2BoundaryPoint (Metric.ball c r) p := by
  refine ⟨Set.univ, fun z ↦ ‖z - c‖ ^ 2 - r ^ 2, isOpen_univ, Set.mem_univ p, ?_,
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).contDiffOn, ?_, ?_, ?_⟩
  · rwa [frontier_ball c hr.ne']
  · ext z
    simp only [Set.univ_inter, Metric.mem_ball, dist_eq_norm, Set.mem_ofPred_eq,
      sub_lt_zero]
    exact ⟨fun h ↦ ⟨trivial, (sq_lt_sq₀ (norm_nonneg _) hr.le).mpr h⟩,
      fun ⟨_, h⟩ ↦ (sq_lt_sq₀ (norm_nonneg _) hr.le).mp h⟩
  · rw [frontier_ball c hr.ne']
    ext z
    simp only [Set.univ_inter, Metric.mem_sphere, dist_eq_norm, Set.mem_ofPred_eq, sub_eq_zero]
    exact ⟨fun h ↦ ⟨trivial, by rw [h]⟩, fun ⟨_, h⟩ ↦ by
      have : ‖z - c‖ ^ 2 = r ^ 2 := by linarith
      nlinarith [norm_nonneg (z - c), hr]⟩
  · rw [frontier_ball c hr.ne', Set.univ_inter]
    exact fun _ hq ↦ fderiv_norm_sq_sub_const_ne_zero hr hq

/-- Every open disk `Metric.ball c r` (`0 < r`) is a bounded $C^2$-smooth domain. -/
theorem isC2SmoothDomain_ball (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsC2SmoothDomain (Metric.ball c r) := by
  refine ⟨Metric.isOpen_ball, (convex_ball c r).isConnected ⟨c, Metric.mem_ball_self hr⟩,
    Metric.isBounded_ball, ?_⟩
  rw [frontier_ball c hr.ne']
  exact fun _ hp ↦ isC2BoundaryPoint_ball hr hp

private lemma closure_annulus_eq (c : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    closure (Metric.ball c R \ Metric.closedBall c r) =
      Metric.closedBall c R \ Metric.ball c r := by
  have hR : 0 < R := hr.trans hrR
  ext z
  simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_eq_norm, not_lt]
  constructor
  · intro hz
    have h1 : ‖z - c‖ ≤ R :=
      mem_closedBall_iff_norm.mp
        (Metric.closure_ball_subset_closedBall (closure_mono Set.sdiff_subset hz))
    have hdisj : Disjoint (Metric.ball c r) (Metric.ball c R \ Metric.closedBall c r) :=
      Set.disjoint_left.mpr fun _ hw ⟨_, hnot⟩ ↦ hnot (Metric.ball_subset_closedBall hw)
    have h2 : z ∉ Metric.ball c r := fun hmem ↦
      Set.disjoint_left.mp (hdisj.closure_right Metric.isOpen_ball) hmem hz
    exact ⟨h1, not_lt.mp fun hlt ↦ h2 (mem_ball_iff_norm.mpr hlt)⟩
  · rintro ⟨hR_le, hr_le⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases lt_or_eq_of_le hr_le with hr_lt | hr_eq
    · rcases lt_or_eq_of_le hR_le with hR_lt | hR_eq
      · exact ⟨z, ⟨mem_ball_iff_norm.mpr hR_lt, mem_closedBall_iff_norm.not.mpr (not_le.mpr hr_lt)⟩,
          by simpa using hε⟩
      · set t : ℝ := max ((r + R) / (2 * R)) (1 - ε / (2 * R))
        have ht_gt : (r + R) / (2 * R) ≤ t := le_max_left _ _
        have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_gt
        have ht_lt1 : t < 1 := max_lt (by rw [div_lt_one (by positivity)]; linarith)
          (by linarith [div_pos hε (by positivity : 0 < 2 * R)])
        refine ⟨c + (t : ℂ) * (z - c), ?_, ?_⟩
        · simp only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_eq_norm,
            add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hR_eq,
            not_le]
          have : r + R ≤ t * (2 * R) := (div_le_iff₀ (by positivity)).mp ht_gt
          exact ⟨by nlinarith, by linarith⟩
        · rw [dist_eq_norm, show z - (c + (t : ℂ) * (z - c)) = ((1 - t : ℝ) : ℂ) * (z - c) by
            push_cast; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hR_eq]
          have h1 : 1 - t ≤ ε / (2 * R) := by
            linarith [le_max_right ((r + R) / (2 * R)) (1 - ε / (2 * R))]
          have h2 : (1 - t) * R ≤ ε / 2 := by
            calc (1 - t) * R ≤ ε / (2 * R) * R := mul_le_mul_of_nonneg_right h1 hR.le
              _ = ε / 2 := by field_simp [hR.ne']
          linarith
    · set t : ℝ := min ((r + R) / (2 * r)) (1 + ε / (2 * r))
      have ht_gt1 : 1 < t := lt_min (by rw [one_lt_div (by positivity)]; linarith)
        (by linarith [div_pos hε (by positivity : 0 < 2 * r)])
      have ht_le : t ≤ (r + R) / (2 * r) := min_le_left _ _
      refine ⟨c + (t : ℂ) * (z - c), ?_, ?_⟩
      · simp only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_eq_norm,
          add_sub_cancel_left, norm_mul, Complex.norm_real, ← hr_eq, not_le]
        rw [Real.norm_of_nonneg (by linarith)]
        have : t * (2 * r) ≤ r + R := (le_div_iff₀ (by positivity)).mp ht_le
        exact ⟨by linarith, by nlinarith⟩
      · rw [dist_eq_norm, show z - (c + (t : ℂ) * (z - c)) = -((t - 1 : ℝ) : ℂ) * (z - c) by
          push_cast; ring, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), ← hr_eq]
        have h1 : t - 1 ≤ ε / (2 * r) := by
          linarith [min_le_right ((r + R) / (2 * r)) (1 + ε / (2 * r))]
        have h2 : (t - 1) * r ≤ ε / 2 := by
          calc (t - 1) * r ≤ ε / (2 * r) * r := mul_le_mul_of_nonneg_right h1 hr.le
            _ = ε / 2 := by field_simp [hr.ne']
        linarith

private lemma frontier_annulus_eq (c : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    frontier (Metric.ball c R \ Metric.closedBall c r) =
      Metric.sphere c R ∪ Metric.sphere c r := by
  rw [frontier, closure_annulus_eq c hr hrR,
    (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).interior_eq]
  ext z
  simp only [Set.mem_sdiff, Set.mem_union, Metric.mem_closedBall, Metric.mem_ball,
    Metric.mem_sphere, dist_eq_norm, not_lt, not_le]
  constructor
  · rintro ⟨⟨hR, hr_le⟩, hnot⟩
    rcases eq_or_lt_of_le hR with hR_eq | hR_lt
    · exact Or.inl hR_eq
    · exact Or.inr ((eq_or_lt_of_le hr_le).resolve_right fun hr_lt ↦ hnot ⟨hR_lt, hr_lt⟩).symm
  · rintro (hR_eq | hr_eq)
    · exact ⟨⟨hR_eq.le, by linarith⟩, fun ⟨hlt, _⟩ ↦ hlt.ne hR_eq⟩
    · exact ⟨⟨by linarith, hr_eq.ge⟩, fun ⟨_, hgt⟩ ↦ hgt.ne hr_eq.symm⟩

/-- Every outer boundary point `p ∈ Metric.sphere c R` of the annulus
`Metric.ball c R \ Metric.closedBall c r` (`0 < r < R`) is a $C^2$-smooth boundary point. -/
theorem isC2BoundaryPoint_annulus_outer {c p : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hp : p ∈ Metric.sphere c R) :
    IsC2BoundaryPoint (Metric.ball c R \ Metric.closedBall c r) p := by
  have hR : 0 < R := hr.trans hrR
  let U : Set ℂ := (Metric.closedBall c r)ᶜ
  have hpU : p ∈ U := by
    simp only [U, Set.mem_compl_iff, Metric.mem_closedBall, not_le]
    rwa [Metric.mem_sphere.mp hp]
  refine ⟨U, fun z ↦ ‖z - c‖ ^ 2 - R ^ 2, Metric.isClosed_closedBall.isOpen_compl, hpU, ?_,
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).contDiffOn, ?_, ?_, ?_⟩
  · rw [frontier_annulus_eq c hr hrR]; exact Or.inl hp
  · ext z
    simp only [U, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, Metric.mem_closedBall,
      Metric.mem_ball, dist_eq_norm, Set.mem_ofPred_eq, sub_lt_zero, not_le]
    exact ⟨fun ⟨hzr, hzR, _⟩ ↦ ⟨hzr, by nlinarith⟩,
      fun ⟨hzr, hzR⟩ ↦ ⟨hzr, by nlinarith [norm_nonneg (z - c)], hzr⟩⟩
  · rw [frontier_annulus_eq c hr hrR]
    ext z
    simp only [U, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, Metric.mem_closedBall,
      Metric.mem_sphere, dist_eq_norm, Set.mem_ofPred_eq, sub_eq_zero, not_le]
    refine ⟨?_, fun ⟨hzr, hzR⟩ ↦ ⟨hzr, Or.inl (by nlinarith [norm_nonneg (z - c)])⟩⟩
    rintro ⟨hzr, hR_eq | hr_eq⟩
    · exact ⟨hzr, by rw [hR_eq]⟩
    · linarith
  · rw [frontier_annulus_eq c hr hrR]
    rintro q ⟨hqU, hqR | hqr⟩
    · exact fderiv_norm_sq_sub_const_ne_zero hR hqR
    · simp only [U, Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hqU
      linarith [Metric.mem_sphere.mp hqr]

/-- Every inner boundary point `p ∈ Metric.sphere c r` of the annulus
`Metric.ball c R \ Metric.closedBall c r` (`0 < r < R`) is a $C^2$-smooth boundary point. -/
theorem isC2BoundaryPoint_annulus_inner {c p : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hp : p ∈ Metric.sphere c r) :
    IsC2BoundaryPoint (Metric.ball c R \ Metric.closedBall c r) p := by
  let U : Set ℂ := Metric.ball c R
  have hpU : p ∈ U := by rw [Metric.mem_ball, Metric.mem_sphere.mp hp]; exact hrR
  refine ⟨U, fun z ↦ r ^ 2 - ‖z - c‖ ^ 2, Metric.isOpen_ball, hpU, ?_,
    (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).contDiffOn, ?_, ?_, ?_⟩
  · rw [frontier_annulus_eq c hr hrR]; exact Or.inr hp
  · ext z
    simp only [U, Set.mem_inter_iff, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall,
      dist_eq_norm, Set.mem_ofPred_eq, sub_lt_zero, not_le]
    exact ⟨fun ⟨hzR, _, hzr⟩ ↦ ⟨hzR, by nlinarith⟩,
      fun ⟨hzR, hzr⟩ ↦ ⟨hzR, hzR, by nlinarith [norm_nonneg (z - c)]⟩⟩
  · rw [frontier_annulus_eq c hr hrR]
    ext z
    simp only [U, Set.mem_inter_iff, Set.mem_union, Metric.mem_ball, Metric.mem_sphere,
      dist_eq_norm, Set.mem_ofPred_eq, sub_eq_zero]
    refine ⟨?_, fun ⟨hzR, hzr⟩ ↦ ⟨hzR, Or.inr (by nlinarith [norm_nonneg (z - c)])⟩⟩
    rintro ⟨hzR, hR_eq | hr_eq⟩
    · linarith
    · exact ⟨hzR, by rw [hr_eq]⟩
  · rw [frontier_annulus_eq c hr hrR]
    rintro q ⟨hqU, hqR | hqr⟩
    · linarith [Metric.mem_ball.mp hqU, Metric.mem_sphere.mp hqR]
    · have heq : (fun z : ℂ ↦ r ^ 2 - ‖z - c‖ ^ 2) = -fun z : ℂ ↦ ‖z - c‖ ^ 2 - r ^ 2 := by
        ext z; simp [sub_eq_neg_add, add_comm]
      rw [heq, fderiv_neg]
      exact neg_ne_zero.mpr (fderiv_norm_sq_sub_const_ne_zero hr hqr)

/-- Every planar annulus `Metric.ball c R \ Metric.closedBall c r` (`0 < r < R`) is a bounded
$C^2$-smooth domain. -/
theorem isC2SmoothDomain_annulus (c : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    IsC2SmoothDomain (Metric.ball c R \ Metric.closedBall c r) := by
  refine ⟨Metric.isOpen_ball.sdiff Metric.isClosed_closedBall, ?_,
    Metric.isBounded_ball.subset Set.sdiff_subset, ?_⟩
  · let Φ : ℝ × ℝ → ℂ := fun x ↦ c + (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I)
    have hΦ_cont : Continuous Φ := by fun_prop
    have hconn_dom : IsConnected (Set.Ioo r R ×ˢ (Set.univ : Set ℝ)) :=
      ((convex_Ioo r R).prod convex_univ).isConnected
        ⟨((r + R) / 2, 0), ⟨by linarith, by linarith⟩, trivial⟩
    have himg : Φ '' (Set.Ioo r R ×ˢ Set.univ) = Metric.ball c R \ Metric.closedBall c r := by
      ext z
      simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioo, Set.mem_univ, and_true, Prod.exists,
        Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_eq_norm, not_le]
      constructor
      · rintro ⟨ρ, θ, ⟨hρr, hρR⟩, rfl⟩
        have hρ0 : 0 ≤ ρ := by linarith
        simp [Φ, Complex.norm_real, Real.norm_of_nonneg hρ0, Complex.norm_exp_ofReal_mul_I, hρr,
          hρR]
      · rintro ⟨hzR, hzr⟩
        refine ⟨‖z - c‖, Complex.arg (z - c), ⟨hzr, hzR⟩, ?_⟩
        dsimp only [Φ]
        rw [Complex.norm_mul_exp_arg_mul_I (z - c)]
        ring
    rw [← himg]
    exact hconn_dom.image Φ hΦ_cont.continuousOn
  · rw [frontier_annulus_eq c hr hrR]
    rintro p (hpR | hpr)
    · exact isC2BoundaryPoint_annulus_outer hr hrR hpR
    · exact isC2BoundaryPoint_annulus_inner hr hrR hpr

/-! ### Affine scaling maps, rescaled defining functions, and limit half-space -/

/-- The affine scaling map `T_w(z) = (z - w) / (-ψ(w))` centered at `w ∈ ℂ`. -/
noncomputable def scalingMap (ψ : ℂ → ℝ) (w z : ℂ) : ℂ :=
  (z - w) / (-(ψ w) : ℂ)

/-- Definitional formula for `scalingMap`. -/
@[simp, grind =]
theorem scalingMap_apply (ψ : ℂ → ℝ) (w z : ℂ) :
    scalingMap ψ w z = (z - w) / (-(ψ w) : ℂ) := rfl

/-- `scalingMap ψ w` sends the basepoint `w` to `0`. -/
theorem scalingMap_self (ψ : ℂ → ℝ) (w : ℂ) : scalingMap ψ w w = 0 := by simp [scalingMap]

/-- The inverse affine scaling map `T_w⁻¹(z) = (-ψ(w)) * z + w`. -/
noncomputable def scalingMapInv (ψ : ℂ → ℝ) (w z : ℂ) : ℂ :=
  (-(ψ w) : ℂ) * z + w

/-- Definitional formula for `scalingMapInv`. -/
@[simp, grind =]
theorem scalingMapInv_apply (ψ : ℂ → ℝ) (w z : ℂ) :
    scalingMapInv ψ w z = (-(ψ w) : ℂ) * z + w := rfl

/-- `scalingMapInv ψ w` sends `0` to `w`. -/
theorem scalingMapInv_zero (ψ : ℂ → ℝ) (w : ℂ) : scalingMapInv ψ w 0 = w := by simp [scalingMapInv]

/-- Left-inverse identity `scalingMap ψ w (scalingMapInv ψ w z) = z` when `ψ w ≠ 0`. -/
theorem scalingMap_scalingMapInv {ψ : ℂ → ℝ} {w : ℂ} (hψ : ψ w ≠ 0) (z : ℂ) :
    scalingMap ψ w (scalingMapInv ψ w z) = z := by
  have hne : (-(ψ w) : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hψ)
  rw [scalingMap_apply, scalingMapInv_apply, add_sub_cancel_right, mul_div_cancel_left₀ _ hne]

/-- Right-inverse identity `scalingMapInv ψ w (scalingMap ψ w z) = z` when `ψ w ≠ 0`. -/
theorem scalingMapInv_scalingMap {ψ : ℂ → ℝ} {w : ℂ} (hψ : ψ w ≠ 0) (z : ℂ) :
    scalingMapInv ψ w (scalingMap ψ w z) = z := by
  have hne : (-(ψ w) : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hψ)
  rw [scalingMapInv_apply, scalingMap_apply, mul_div_cancel₀ _ hne, sub_add_cancel]

/-- `scalingMap ψ w` is complex-differentiable everywhere on `ℂ`. -/
theorem differentiable_scalingMap (ψ : ℂ → ℝ) (w : ℂ) :
    Differentiable ℂ (scalingMap ψ w) := fun _ ↦
  (differentiableAt_id.sub (differentiableAt_const w)).div_const _

/-- `scalingMapInv ψ w` is complex-differentiable everywhere on `ℂ`. -/
theorem differentiable_scalingMapInv (ψ : ℂ → ℝ) (w : ℂ) :
    Differentiable ℂ (scalingMapInv ψ w) := fun _ ↦
  ((differentiableAt_const _).mul differentiableAt_id).add (differentiableAt_const w)

/-- Exact `HasDerivAt` for `scalingMap`. -/
theorem hasDerivAt_scalingMap (ψ : ℂ → ℝ) (w z : ℂ) :
    HasDerivAt (scalingMap ψ w) (-(ψ w) : ℂ)⁻¹ z :=
  (((hasDerivAt_id z).sub_const w).div_const (-(ψ w) : ℂ)).congr_deriv (one_div _)

/-- Exact complex derivative of `scalingMap`. -/
@[simp]
theorem deriv_scalingMap (ψ : ℂ → ℝ) (w z : ℂ) :
    deriv (scalingMap ψ w) z = (-(ψ w) : ℂ)⁻¹ := (hasDerivAt_scalingMap ψ w z).deriv

/-- Exact `HasDerivAt` for `scalingMapInv`. -/
theorem hasDerivAt_scalingMapInv (ψ : ℂ → ℝ) (w z : ℂ) :
    HasDerivAt (scalingMapInv ψ w) (-(ψ w) : ℂ) z :=
  (((hasDerivAt_id z).const_mul (-(ψ w) : ℂ)).add_const w).congr_deriv (mul_one _)

/-- Exact complex derivative of `scalingMapInv`. -/
@[simp]
theorem deriv_scalingMapInv (ψ : ℂ → ℝ) (w z : ℂ) :
    deriv (scalingMapInv ψ w) z = (-(ψ w) : ℂ) := (hasDerivAt_scalingMapInv ψ w z).deriv

/-- When `ψ w ≠ 0`, `scalingMap ψ w` restricts to a bijection from any `S ⊆ ℂ` onto its image. -/
theorem bijOn_scalingMap {ψ : ℂ → ℝ} {w : ℂ} (hψ : ψ w ≠ 0) (S : Set ℂ) :
    Set.BijOn (scalingMap ψ w) S (scalingMap ψ w '' S) := by
  refine ⟨Set.mapsTo_image _ _, fun z₁ _ z₂ _ heq ↦ ?_, Set.surjOn_image _ _⟩
  rw [← scalingMapInv_scalingMap hψ z₁, heq, scalingMapInv_scalingMap hψ z₂]

/-- When `ψ w ≠ 0`, `scalingMapInv ψ w` restricts to a bijection from `scalingMap ψ w '' S`
onto `S`. -/
theorem bijOn_scalingMapInv {ψ : ℂ → ℝ} {w : ℂ} (hψ : ψ w ≠ 0) (S : Set ℂ) :
    Set.BijOn (scalingMapInv ψ w) (scalingMap ψ w '' S) S := by
  refine ⟨?_, fun z₁ _ z₂ _ heq ↦ ?_, fun z hz ↦
    ⟨scalingMap ψ w z, Set.mem_image_of_mem _ hz, scalingMapInv_scalingMap hψ z⟩⟩
  · rintro _ ⟨z, hz, rfl⟩; rwa [scalingMapInv_scalingMap hψ]
  · rw [← scalingMap_scalingMapInv hψ z₁, heq, scalingMap_scalingMapInv hψ z₂]

/-- Homeomorphism of `ℂ` induced by `scalingMap ψ w` and `scalingMapInv ψ w` when `ψ w ≠ 0`. -/
noncomputable def scalingHomeomorph {ψ : ℂ → ℝ} {w : ℂ} (hψ : ψ w ≠ 0) : ℂ ≃ₜ ℂ where
  toFun := scalingMap ψ w
  invFun := scalingMapInv ψ w
  left_inv := by exact scalingMapInv_scalingMap hψ
  right_inv := by exact scalingMap_scalingMapInv hψ
  continuous_toFun := by exact (differentiable_scalingMap ψ w).continuous
  continuous_invFun := by exact (differentiable_scalingMapInv ψ w).continuous

/-- The scaled global domain `D_w = T_w(D) = scalingMap ψ w '' D`. -/
noncomputable def scaledDomain (D : Set ℂ) (ψ : ℂ → ℝ) (w : ℂ) : Set ℂ :=
  scalingMap ψ w '' D

/-- Definitional formula for `scaledDomain`. -/
theorem scaledDomain_def (D : Set ℂ) (ψ : ℂ → ℝ) (w : ℂ) :
    scaledDomain D ψ w = scalingMap ψ w '' D := rfl

/-- The scaled local domain `D_w' = T_w(U ∩ D) = scalingMap ψ w '' (U ∩ D)`. -/
noncomputable def scaledLocalDomain (D U : Set ℂ) (ψ : ℂ → ℝ) (w : ℂ) : Set ℂ :=
  scalingMap ψ w '' (U ∩ D)

/-- Definitional formula for `scaledLocalDomain`. -/
theorem scaledLocalDomain_def (D U : Set ℂ) (ψ : ℂ → ℝ) (w : ℂ) :
    scaledLocalDomain D U ψ w = scalingMap ψ w '' (U ∩ D) := rfl

/-- If `D` is open and `ψ w ≠ 0`, then `scaledDomain D ψ w` is open. -/
theorem isOpen_scaledDomain {D : Set ℂ} (hD : IsOpen D) {ψ : ℂ → ℝ} {w : ℂ} (hψ : ψ w ≠ 0) :
    IsOpen (scaledDomain D ψ w) :=
  (scalingHomeomorph hψ).isOpenMap D hD

/-- Under `IsLocalC2DefiningFunction D U p ψ` and `ψ w ≠ 0`, `scaledLocalDomain D U ψ w` is open.
-/
theorem IsLocalC2DefiningFunction.isOpen_scaledLocalDomain {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (h : IsLocalC2DefiningFunction D U p ψ) {w : ℂ} (hψ : ψ w ≠ 0) :
    IsOpen (scaledLocalDomain D U ψ w) := by
  have hUD_open : IsOpen (U ∩ D) := by
    rw [h.2.2.2.2.1]
    exact h.2.2.2.1.continuousOn.isOpen_inter_preimage h.1 isOpen_Iio
  exact (scalingHomeomorph hψ).isOpenMap (U ∩ D) hUD_open

/-- The rescaled defining function `ψ_w(z) = (-ψ(w))⁻¹ * ψ(T_w⁻¹(z))`. -/
noncomputable def scaledDefiningFun (ψ : ℂ → ℝ) (w z : ℂ) : ℝ :=
  (-(ψ w))⁻¹ * ψ (scalingMapInv ψ w z)

/-- Definitional formula for `scaledDefiningFun`. -/
@[simp, grind =]
theorem scaledDefiningFun_apply (ψ : ℂ → ℝ) (w z : ℂ) :
    scaledDefiningFun ψ w z = (-(ψ w))⁻¹ * ψ (scalingMapInv ψ w z) := rfl

/-- The outward normal complex vector `ω = ψ_x(p) + i ψ_y(p)` at `p`. -/
noncomputable def limitNormalVec (ψ : ℂ → ℝ) (p : ℂ) : ℂ :=
  (fderiv ℝ ψ p 1 : ℂ) + Complex.I * (fderiv ℝ ψ p Complex.I)

/-- Definitional formula for `limitNormalVec`. -/
theorem limitNormalVec_def (ψ : ℂ → ℝ) (p : ℂ) :
    limitNormalVec ψ p = (fderiv ℝ ψ p 1 : ℂ) + Complex.I * (fderiv ℝ ψ p Complex.I) := rfl

/-- Relation between `starRingEnd ℂ (limitNormalVec ψ p)` and `TauCeti.wirtingerDeriv`:
`conj ω = 2 * (∂ψ / ∂z)(p)`. -/
theorem conj_limitNormalVec_eq_two_mul_wirtingerDeriv (ψ : ℂ → ℝ) (p : ℂ) :
    starRingEnd ℂ (limitNormalVec ψ p) =
      2 * TauCeti.wirtingerDeriv (fun z ↦ (ψ z : ℂ)) p 1 := by
  rw [limitNormalVec_def, TauCeti.wirtingerDeriv_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_one, TauCeti.fderiv_ofReal_comp_apply, TauCeti.fderiv_ofReal_comp_apply]
  apply Complex.ext <;> simp

/-- Real directional derivative identity `Re(conj(limitNormalVec ψ p) * z) = fderiv ℝ ψ p z`. -/
theorem re_conj_limitNormalVec_mul (ψ : ℂ → ℝ) (p z : ℂ) :
    (starRingEnd ℂ (limitNormalVec ψ p) * z).re = fderiv ℝ ψ p z := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
  conv_rhs => rw [hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [limitNormalVec_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I, Complex.mul_re, Complex.add_re, Complex.mul_re, Complex.neg_re,
    Complex.add_im, Complex.mul_im, Complex.neg_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- The Euclidean norm of `limitNormalVec ψ p` equals the operator norm `‖fderiv ℝ ψ p‖`. -/
@[simp]
theorem norm_limitNormalVec (ψ : ℂ → ℝ) (p : ℂ) :
    ‖limitNormalVec ψ p‖ = ‖fderiv ℝ ψ p‖ := by
  set ω := limitNormalVec ψ p
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne ω 0 with h0 | hne
    · simp [h0]
    · have h1 : ‖ω‖ ^ 2 = fderiv ℝ ψ p ω := by
        rw [← re_conj_limitNormalVec_mul, show starRingEnd ℂ (limitNormalVec ψ p) * ω =
          starRingEnd ℂ ω * ω from rfl, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      have h2 : fderiv ℝ ψ p ω ≤ ‖fderiv ℝ ψ p‖ * ‖ω‖ :=
        (le_abs_self _).trans ((fderiv ℝ ψ p).le_opNorm ω)
      nlinarith [norm_pos_iff.mpr hne]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ω) fun z ↦ ?_
    rw [Real.norm_eq_abs, ← re_conj_limitNormalVec_mul]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, RingHomIsometric.norm_map])

/-- Under `IsLocalC2DefiningFunction D U p ψ`, `limitNormalVec ψ q ≠ 0` along `U ∩ frontier D`. -/
lemma IsLocalC2DefiningFunction.limitNormalVec_ne_zero_of_mem {D U : Set ℂ} {p : ℂ}
    {ψ : ℂ → ℝ} (h : IsLocalC2DefiningFunction D U p ψ) {q : ℂ} (hq : q ∈ U ∩ frontier D) :
    limitNormalVec ψ q ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_limitNormalVec, norm_ne_zero_iff]
  exact h.2.2.2.2.2.2 q hq

/-- Under `IsLocalC2DefiningFunction D U p ψ`, `limitNormalVec ψ p ≠ 0`. -/
theorem IsLocalC2DefiningFunction.limitNormalVec_ne_zero {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (h : IsLocalC2DefiningFunction D U p ψ) : limitNormalVec ψ p ≠ 0 :=
  h.limitNormalVec_ne_zero_of_mem ⟨h.2.1, h.2.2.1⟩

/-- The limiting affine defining function `ψ_∞(z) = -1 + Re(conj ω * z)`. -/
noncomputable def limitDefiningFun (ψ : ℂ → ℝ) (p z : ℂ) : ℝ :=
  -1 + (starRingEnd ℂ (limitNormalVec ψ p) * z).re

/-- Definitional formula for `limitDefiningFun`. -/
theorem limitDefiningFun_def (ψ : ℂ → ℝ) (p z : ℂ) :
    limitDefiningFun ψ p z = -1 + (starRingEnd ℂ (limitNormalVec ψ p) * z).re := rfl

/-- Real Fréchet-derivative formula `limitDefiningFun ψ p z = -1 + fderiv ℝ ψ p z`. -/
theorem limitDefiningFun_eq_fderiv (ψ : ℂ → ℝ) (p z : ℂ) :
    limitDefiningFun ψ p z = -1 + fderiv ℝ ψ p z := by
  rw [limitDefiningFun_def, re_conj_limitNormalVec_mul]

/-- Wirtinger-derivative representation of `limitDefiningFun`:
`ψ_∞(z) = -1 + 2 * Re((∂ψ / ∂z)(p) * z)`. -/
theorem limitDefiningFun_eq_wirtinger (ψ : ℂ → ℝ) (p z : ℂ) :
    limitDefiningFun ψ p z =
      -1 + 2 * (TauCeti.wirtingerDeriv (fun w ↦ (ψ w : ℂ)) p 1 * z).re := by
  rw [limitDefiningFun_def, conj_limitNormalVec_eq_two_mul_wirtingerDeriv, mul_assoc]
  have h2 := Complex.re_ofReal_mul 2 (TauCeti.wirtingerDeriv (fun w ↦ (ψ w : ℂ)) p 1 * z)
  rw [Complex.ofReal_ofNat] at h2
  rw [h2]

/-- The limiting affine defining function evaluates to `-1` at `0`. -/
@[simp]
theorem limitDefiningFun_zero (ψ : ℂ → ℝ) (p : ℂ) : limitDefiningFun ψ p 0 = -1 := by
  simp [limitDefiningFun_def]

private lemma continuous_limitDefiningFun (ψ : ℂ → ℝ) (p : ℂ) :
    Continuous (limitDefiningFun ψ p) := by
  have heq : limitDefiningFun ψ p = fun z ↦ -1 + fderiv ℝ ψ p z := by
    ext z; exact limitDefiningFun_eq_fderiv ψ p z
  rw [heq]
  exact continuous_const.add (fderiv ℝ ψ p).continuous

/-- The limiting open half-space `ℋ = {z : ℂ | limitDefiningFun ψ p z < 0}`. -/
def limitHalfSpace (ψ : ℂ → ℝ) (p : ℂ) : Set ℂ :=
  {z : ℂ | limitDefiningFun ψ p z < 0}

/-- Definitional formula for `limitHalfSpace`. -/
theorem limitHalfSpace_def (ψ : ℂ → ℝ) (p : ℂ) :
    limitHalfSpace ψ p = {z : ℂ | limitDefiningFun ψ p z < 0} := rfl

/-- Simp membership characterization of `limitHalfSpace`. -/
@[simp, grind =]
theorem mem_limitHalfSpace_iff {ψ : ℂ → ℝ} {p z : ℂ} :
    z ∈ limitHalfSpace ψ p ↔ limitDefiningFun ψ p z < 0 := Iff.rfl

/-- The origin `0` belongs to `limitHalfSpace ψ p`. -/
theorem zero_mem_limitHalfSpace (ψ : ℂ → ℝ) (p : ℂ) : (0 : ℂ) ∈ limitHalfSpace ψ p := by simp

/-- `limitHalfSpace ψ p` is open. -/
theorem isOpen_limitHalfSpace (ψ : ℂ → ℝ) (p : ℂ) : IsOpen (limitHalfSpace ψ p) :=
  isOpen_Iio.preimage (continuous_limitDefiningFun ψ p)

/-- `limitHalfSpace ψ p` is convex. -/
theorem convex_limitHalfSpace (ψ : ℂ → ℝ) (p : ℂ) : Convex ℝ (limitHalfSpace ψ p) := by
  intro x hx y hy a b ha hb hab
  rw [mem_limitHalfSpace_iff, limitDefiningFun_eq_fderiv] at hx hy ⊢
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hx1 : fderiv ℝ ψ p x < 1 := by linarith
  have hy1 : fderiv ℝ ψ p y < 1 := by linarith
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; linarith
  · have h2 : b * fderiv ℝ ψ p y ≤ b * 1 := mul_le_mul_of_nonneg_left hy1.le hb
    linarith [mul_lt_mul_of_pos_left hx1 ha_pos]

/-- `limitHalfSpace ψ p` is connected. -/
theorem isConnected_limitHalfSpace (ψ : ℂ → ℝ) (p : ℂ) : IsConnected (limitHalfSpace ψ p) :=
  (convex_limitHalfSpace ψ p).isConnected ⟨0, zero_mem_limitHalfSpace ψ p⟩

/-- `limitHalfSpace ψ p` is simply connected. -/
theorem isSimplyConnected_limitHalfSpace (ψ : ℂ → ℝ) (p : ℂ) :
    IsSimplyConnected (limitHalfSpace ψ p) := by
  have : ContractibleSpace (limitHalfSpace ψ p) :=
    (convex_limitHalfSpace ψ p).contractibleSpace ⟨0, zero_mem_limitHalfSpace ψ p⟩
  exact SimplyConnectedSpace.ofContractible _

/-- When `limitNormalVec ψ p ≠ 0`, `limitHalfSpace ψ p` is a proper subset of `ℂ`. -/
theorem limitHalfSpace_ne_univ {ψ : ℂ → ℝ} {p : ℂ} (hω : limitNormalVec ψ p ≠ 0) :
    limitHalfSpace ψ p ≠ Set.univ := by
  intro huniv
  set ω := limitNormalVec ψ p
  have hω_pos : 0 < ‖ω‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hω)
  let z : ℂ := (2 / ‖ω‖ ^ 2) • ω
  have hz : z ∈ limitHalfSpace ψ p := huniv ▸ Set.mem_univ z
  rw [mem_limitHalfSpace_iff, limitDefiningFun_eq_fderiv] at hz
  have hω2 : fderiv ℝ ψ p ω = ‖ω‖ ^ 2 := by
    rw [← re_conj_limitNormalVec_mul,
      show starRingEnd ℂ (limitNormalVec ψ p) * ω = starRingEnd ℂ ω * ω from rfl,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hre : fderiv ℝ ψ p z = 2 := by
    rw [map_smul, smul_eq_mul, hω2, div_mul_cancel₀ _ hω_pos.ne']
  linarith

/-- Under `IsLocalC2DefiningFunction D U p ψ`, `limitHalfSpace ψ p ≠ Set.univ`. -/
theorem IsLocalC2DefiningFunction.limitHalfSpace_ne_univ {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (h : IsLocalC2DefiningFunction D U p ψ) : limitHalfSpace ψ p ≠ Set.univ :=
  Papers.arxiv_2011_15022.limitHalfSpace_ne_univ h.limitNormalVec_ne_zero

/-- Exact closure of `limitHalfSpace ψ p`: `{z : ℂ | limitDefiningFun ψ p z ≤ 0}`. -/
@[simp]
theorem closure_limitHalfSpace (ψ : ℂ → ℝ) (p : ℂ) :
    closure (limitHalfSpace ψ p) = {z : ℂ | limitDefiningFun ψ p z ≤ 0} := by
  refine Set.Subset.antisymm
    (closure_minimal (fun _ hz ↦ le_of_lt (mem_limitHalfSpace_iff.mp hz))
      (isClosed_Iic.preimage (continuous_limitDefiningFun ψ p))) fun z hz ↦ ?_
  rw [Set.mem_ofPred_eq, limitDefiningFun_eq_fderiv] at hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := min (1 / 2) (ε / (2 * (‖z‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  refine ⟨(1 - t) • z, ?_, ?_⟩
  · rw [mem_limitHalfSpace_iff, limitDefiningFun_eq_fderiv, map_smul, smul_eq_mul]
    nlinarith [min_le_left (1 / 2) (ε / (2 * (‖z‖ + 1)))]
  · rw [dist_eq_norm, show z - (1 - t) • z = t • z by module, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have ht_le : t ≤ ε / (2 * (‖z‖ + 1)) := min_le_right _ _
    have h2 : t * (‖z‖ + 1) ≤ ε / 2 := by
      calc t * (‖z‖ + 1) ≤ ε / (2 * (‖z‖ + 1)) * (‖z‖ + 1) :=
            mul_le_mul_of_nonneg_right ht_le (by positivity)
        _ = ε / 2 := by field_simp [(by positivity : ‖z‖ + 1 ≠ 0)]
    nlinarith [norm_nonneg z]

/-- Exact frontier of `limitHalfSpace ψ p`: `{z : ℂ | limitDefiningFun ψ p z = 0}`. -/
@[simp]
theorem frontier_limitHalfSpace (ψ : ℂ → ℝ) (p : ℂ) :
    frontier (limitHalfSpace ψ p) = {z : ℂ | limitDefiningFun ψ p z = 0} := by
  rw [frontier, closure_limitHalfSpace, (isOpen_limitHalfSpace ψ p).interior_eq]
  ext z
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_limitHalfSpace_iff, not_lt]
  exact le_antisymm_iff.symm

/-- For `p_seq n ∈ D` converging to `p`, eventually `p_seq n ∈ U ∩ D` and `ψ (p_seq n) < 0`. -/
theorem IsLocalC2DefiningFunction.eventually_mem_inter_and_neg {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (h : IsLocalC2DefiningFunction D U p ψ) {p_seq : ℕ → ℂ} (hpD : ∀ n, p_seq n ∈ D)
    (hpt : Tendsto p_seq atTop (𝓝 p)) :
    ∀ᶠ n in atTop, p_seq n ∈ U ∩ D ∧ ψ (p_seq n) < 0 := by
  filter_upwards [hpt (h.1.mem_nhds h.2.1)] with n hnU
  exact ⟨⟨hnU, hpD n⟩, (h.mem_inter_iff.mp ⟨hnU, hpD n⟩).2⟩

private lemma IsLocalC2DefiningFunction.tendsto_apply_zero {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (h : IsLocalC2DefiningFunction D U p ψ) {p_seq : ℕ → ℂ}
    (hpt : Tendsto p_seq atTop (𝓝 p)) :
    Tendsto (fun n ↦ ψ (p_seq n)) atTop (𝓝 0) := by
  have hc : Tendsto (ψ ∘ p_seq) atTop (𝓝 (ψ p)) :=
    (h.differentiableAt h.2.1).continuousAt.tendsto.comp hpt
  rwa [h.apply_self] at hc

/-- **Compact exhaustion of scaled neighborhoods:** if `p_seq n ∈ D` converges to `p`, then for
every compact set `K ⊆ ℂ`, eventually `K ⊆ scalingMap ψ (p_seq n) '' U`. -/
theorem IsLocalC2DefiningFunction.eventually_subset_image_scalingMap {D U : Set ℂ} {p : ℂ}
    {ψ : ℂ → ℝ} (h : IsLocalC2DefiningFunction D U p ψ) {p_seq : ℕ → ℂ}
    (hpD : ∀ n, p_seq n ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) {K : Set ℂ} (hK : IsCompact K) :
    ∀ᶠ n in atTop, K ⊆ scalingMap ψ (p_seq n) '' U := by
  obtain ⟨δ, hδ, hballU⟩ := Metric.isOpen_iff.mp h.1 p h.2.1
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hdist := Metric.tendsto_nhds.mp hpt (δ / 2) (half_pos hδ)
  have hψ_small : ∀ᶠ n in atTop, |ψ (p_seq n)| < δ / (2 * M') := by
    simpa [Real.dist_eq] using
      Metric.tendsto_nhds.mp (h.tendsto_apply_zero hpt) (δ / (2 * M')) (by positivity)
  filter_upwards [h.eventually_mem_inter_and_neg hpD hpt, hdist, hψ_small] with n ⟨_, hψn⟩ hdn hψs
  intro z hzK
  refine ⟨scalingMapInv ψ (p_seq n) z, hballU ?_, scalingMap_scalingMapInv hψn.ne z⟩
  rw [Metric.mem_ball]
  have hz_norm : ‖z‖ ≤ M' := (mem_closedBall_zero_iff.mp (hM hzK)).trans (le_max_left _ _)
  have hsub : dist (scalingMapInv ψ (p_seq n) z) (p_seq n) = |ψ (p_seq n)| * ‖z‖ := by
    rw [dist_eq_norm, scalingMapInv_apply, add_sub_cancel_right, norm_mul, norm_neg,
      Complex.norm_real, Real.norm_eq_abs]
  calc dist (scalingMapInv ψ (p_seq n) z) p
      ≤ dist (scalingMapInv ψ (p_seq n) z) (p_seq n) + dist (p_seq n) p := dist_triangle _ _ _
    _ = |ψ (p_seq n)| * ‖z‖ + dist (p_seq n) p := by rw [hsub]
    _ ≤ |ψ (p_seq n)| * M' + dist (p_seq n) p := by gcongr
    _ < δ / (2 * M') * M' + δ / 2 := by linarith [mul_lt_mul_of_pos_right hψs hM'_pos]
    _ = δ := by field_simp [hM'_pos.ne']; ring

/-- **Uniform convergence on compact sets of rescaled defining functions:**
`scaledDefiningFun ψ (p_seq n) → limitDefiningFun ψ p` uniformly on every compact `K ⊆ ℂ`. -/
theorem IsLocalC2DefiningFunction.tendstoUniformlyOn_scaledDefiningFun {D U : Set ℂ} {p : ℂ}
    {ψ : ℂ → ℝ} (h : IsLocalC2DefiningFunction D U p ψ) {p_seq : ℕ → ℂ}
    (hpD : ∀ n, p_seq n ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n ↦ scaledDefiningFun ψ (p_seq n)) (limitDefiningFun ψ p) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hcont_fderiv : ContinuousAt (fderiv ℝ ψ) p :=
    ((h.contDiffAt h.2.1).fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt
  obtain ⟨r₁, hr₁_pos, hr₁U⟩ := Metric.isOpen_iff.mp h.1 p h.2.1
  obtain ⟨r₂, hr₂_pos, hr₂_lip⟩ := Metric.continuousAt_iff.mp hcont_fderiv (ε / (2 * R'))
    (by positivity)
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hball_sub_U : Metric.ball p r ⊆ U :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁U
  let g : ℂ → ℝ := fun y ↦ ψ y - fderiv ℝ ψ p y
  have hg_diff : ∀ y ∈ Metric.ball p r, DifferentiableAt ℝ g y := fun y hy ↦
    (h.differentiableAt (hball_sub_U hy)).sub (fderiv ℝ ψ p).differentiableAt
  have hg_bound : ∀ y ∈ Metric.ball p r, ‖fderiv ℝ g y‖ ≤ ε / (2 * R') := by
    intro y hy
    have hdf : HasFDerivAt g (fderiv ℝ ψ y - fderiv ℝ ψ p) y :=
      (h.differentiableAt (hball_sub_U hy)).hasFDerivAt.sub (fderiv ℝ ψ p).hasFDerivAt
    rw [hdf.fderiv, ← dist_eq_norm]
    exact (hr₂_lip ((Metric.mem_ball.mp hy).trans_le (min_le_right _ _))).le
  have hdist := Metric.tendsto_nhds.mp hpt (r / 2) (half_pos hr_pos)
  have hψ_small : ∀ᶠ n in atTop, |ψ (p_seq n)| < r / (2 * R') := by
    simpa [Real.dist_eq] using
      Metric.tendsto_nhds.mp (h.tendsto_apply_zero hpt) (r / (2 * R')) (by positivity)
  filter_upwards [h.eventually_mem_inter_and_neg hpD hpt, hdist, hψ_small] with n ⟨_, hψn⟩ hdn hψs
  intro z hzK
  have hz_norm : ‖z‖ ≤ R' := (mem_closedBall_zero_iff.mp (hKR hzK)).trans (le_max_left _ _)
  set t : ℝ := -ψ (p_seq n)
  have ht_pos : 0 < t := neg_pos.mpr hψn
  have hwn_mem : p_seq n ∈ Metric.ball p r := Metric.mem_ball.mpr (by linarith)
  have hnorm_diff : ‖scalingMapInv ψ (p_seq n) z - p_seq n‖ = t * ‖z‖ := by
    rw [scalingMapInv_apply, add_sub_cancel_right, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg hψn]
  have hinv_mem : scalingMapInv ψ (p_seq n) z ∈ Metric.ball p r := by
    rw [Metric.mem_ball]
    have habs : t < r / (2 * R') := by rwa [abs_of_neg hψn] at hψs
    calc dist (scalingMapInv ψ (p_seq n) z) p
        ≤ dist (scalingMapInv ψ (p_seq n) z) (p_seq n) + dist (p_seq n) p := dist_triangle _ _ _
      _ = t * ‖z‖ + dist (p_seq n) p := by rw [dist_eq_norm, hnorm_diff]
      _ ≤ t * R' + dist (p_seq n) p := by gcongr
      _ < r / (2 * R') * R' + r / 2 := by linarith [mul_lt_mul_of_pos_right habs hR'_pos]
      _ = r := by field_simp [hR'_pos.ne']; ring
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hg_diff hg_bound (convex_ball p r)
    hwn_mem hinv_mem
  have hid : scaledDefiningFun ψ (p_seq n) z - limitDefiningFun ψ p z =
      t⁻¹ * (g (scalingMapInv ψ (p_seq n) z) - g (p_seq n)) := by
    rw [scaledDefiningFun_apply, limitDefiningFun_eq_fderiv, scalingMapInv_apply]
    dsimp only [g]
    have hsmul : -(ψ (p_seq n) : ℂ) * z = t • z := by rw [Complex.real_smul]; simp [t]
    rw [hsmul, map_add, map_smul, smul_eq_mul, show -ψ (p_seq n) = t from rfl,
      show ψ (p_seq n) = -t by ring]
    field_simp [ht_pos.ne']
    ring
  rw [Real.dist_eq, abs_sub_comm, hid, abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
  rw [Real.norm_eq_abs, hnorm_diff] at hmvt
  calc t⁻¹ * |g (scalingMapInv ψ (p_seq n) z) - g (p_seq n)|
      ≤ t⁻¹ * (ε / (2 * R') * (t * ‖z‖)) :=
        mul_le_mul_of_nonneg_left hmvt (inv_pos.mpr ht_pos).le
    _ = ε / (2 * R') * ‖z‖ := by field_simp [ht_pos.ne']
    _ ≤ ε / (2 * R') * R' := by gcongr
    _ = ε / 2 := by field_simp [hR'_pos.ne']
    _ < ε := half_lt_self hε

/-- **Locally uniform convergence of rescaled defining functions:**
`scaledDefiningFun ψ (p_seq n) → limitDefiningFun ψ p` locally uniformly on `ℂ`. -/
theorem IsLocalC2DefiningFunction.tendstoLocallyUniformly_scaledDefiningFun {D U : Set ℂ} {p : ℂ}
    {ψ : ℂ → ℝ} (h : IsLocalC2DefiningFunction D U p ψ) {p_seq : ℕ → ℂ}
    (hpD : ∀ n, p_seq n ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) :
    TendstoLocallyUniformly (fun n ↦ scaledDefiningFun ψ (p_seq n))
      (limitDefiningFun ψ p) atTop :=
  tendstoLocallyUniformly_iff_forall_isCompact.mpr fun _ hK ↦
    h.tendstoUniformlyOn_scaledDefiningFun hpD hpt hK


end Papers.arxiv_2011_15022
