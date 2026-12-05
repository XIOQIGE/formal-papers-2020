module

public import PaperLib.Analysis.BrouwerDegree.Basic
public import PaperLib.Geometry.EuclideanConeSurface.Basic
public import PaperLib.Geometry.Manifold.PoincareHopf.DiskIndex
public import PaperLib.Topology.Circle.MapDegree
public import TauCeti.Topology.Circle.Degree

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Planar Cross Fields, Brouwer Degree, and Multi-Boundary Index Conservation

This module formalizes the theoretical background on planar cross fields, Brouwer degrees,
isolated singularity indices, and multi-boundary planar Poincaré–Hopf relations from Macq,
Reberol, Henrotte, Beaufort, Chemin, Remacle, and Van Schaftingen, *Ginzburg-Landau energy and
placement of singularities in generated cross fields* (`arXiv:2010.16381`, Section 2).

## Main declarations

- `Papers.arxiv_2010_16381.UnitCross`, `Papers.arxiv_2010_16381.fourthPowerHom`,
  `Papers.arxiv_2010_16381.unitCrossMulEquivCircle`: the quotient group $\mathrm{SO}(2)/C_4$ of
  unit planar crosses and its canonical fourth-power isomorphism $c \mapsto c^4$ with $S^1$.
- `Papers.arxiv_2010_16381.crossBranches`, `Papers.arxiv_2010_16381.crossBranches_pow_four`,
  `Papers.arxiv_2010_16381.boundaryAlignment_iff_pow_four_eq`: the four orthogonal/opposite
  branches of a unit cross and the exact boundary-alignment equivalence
  $c \cdot \mathbf{n} \in \{-1, 0, 1\} \iff c^4 = \mathbf{n}^4$ (`\eqref{eq:boundarycond}`).
- `Papers.arxiv_2010_16381.loopBrouwerDegree`,
  `Papers.arxiv_2010_16381.loopBrouwerDegree_eq_integral_deriv_div_two_pi`,
  `Papers.arxiv_2010_16381.erratum_loopDegree_orientation_reversal`: Brouwer degree of a
  nowhere-vanishing field along a closed curve, smooth angle-integral formula
  (`\eqref{eq:brouwerdeg}`), and counterexample to the Section 2.1 remark asserting orientation
  independence.
- `Papers.arxiv_2010_16381.planarVectorFieldIndex`, `Papers.arxiv_2010_16381.source_index`,
  `Papers.arxiv_2010_16381.sink_index`, `Papers.arxiv_2010_16381.vortex_index`,
  `Papers.arxiv_2010_16381.saddle_index`: exact local indices (`+1` for source, sink, vortex;
  `-1` for saddle) verified via both `PoincareHopf.vectorFieldIndex` and `TauCeti.brouwerDegree`
  (Fig. 2, `\eqref{eq:indexsing}`).
- `Papers.arxiv_2010_16381.surfaceEulerChar`, `Papers.arxiv_2010_16381.circleDegree_pow_four`,
  `Papers.arxiv_2010_16381.circleDegree_eq_sum_interior_index_add_sum_hole_circleDegree`,
  `Papers.arxiv_2010_16381.circleDegree_eq_sum_interior_index_sub_sum_cw_hole_circleDegree`,
  `Papers.arxiv_2010_16381.erratum_section24_clockwise_hole_sign`,
  `Papers.arxiv_2010_16381.crossField_total_index_eq_four_sub_four_mul`: Euler–Poincaré
  characteristic (`\eqref{eq:EulerChar}`), fourth-power degree quadrupling
  (`\eqref{eq:brouwer4}`), multi-boundary index conservation on perforated planar disks
  (`\eqref{eq:IndexVecField}`) for both counterclockwise and clockwise internal holes, and the
  cross-field total index identity (`\eqref{eq:fourSing}`).

## Formalization Notes

- Section 2.1 (`arXiv:2010.16381`): the text remarks that the Brouwer degree of a vector field
  on a closed curve $\gamma$ "is independent of the orientation of $\gamma$", whereas reversing
  orientation negates the Brouwer degree ($\deg(v, \gamma^{-1}) = -\deg(v, \gamma)$); see
  `erratum_loopDegree_orientation_reversal`.
- Section 2.4 (`arXiv:2010.16381`, `\eqref{eq:IndexVecField}`): internal hole boundaries
  $\Gamma_k$ are oriented clockwise with $\deg(v, \Gamma_{\mathrm{ext}}) = 1$ and
  $\deg(v, \Gamma_k) = -1$, under which the conservation law carries a minus sign
  $\deg(v, \Gamma_{\mathrm{ext}}) = \sum_i \mathrm{index}(P_i) - \sum_k \deg(v, \Gamma_k)$
  rather than a plus sign; see `erratum_section24_clockwise_hole_sign` and
  `circleDegree_eq_sum_interior_index_sub_sum_cw_hole_circleDegree`.
-/

public section

noncomputable section

open Bundle Complex Metric PaperLib PaperLib.PoincareHopf Real Set
open TauCeti TauCeti.Manifold Topology
open scoped ComplexConjugate Manifold Topology unitInterval

namespace Papers.arxiv_2010_16381

/-! ### Section 1: Unit planar crosses `SO(2)/C₄`, branches, and boundary alignment -/

/-- A unit planar cross is an element of the quotient group `SO(2) / C₄ = Circle ⧸ C₄`, where
`C₄ = TauCeti.cyclicCircleSubgroup 4` is the group of fourth roots of unity. -/
abbrev UnitCross := Circle ⧸ TauCeti.cyclicCircleSubgroup 4

/-- The fourth-power homomorphism `c ↦ c ^ 4` on `Circle`, mapping each unit cross branch to its
unambiguous representative unit complex number `u = c ^ 4`. -/
def fourthPowerHom : Circle →* Circle where
  toFun c := c ^ 4
  map_one' := one_pow 4
  map_mul' a b := mul_pow a b 4

/-- Definitional unfolding of `fourthPowerHom`. -/
theorem fourthPowerHom_def :
    (fourthPowerHom : Circle → Circle) = fun c ↦ c ^ 4 := by rfl

/-- Evaluation of `fourthPowerHom` at `c : Circle`. -/
@[simp, grind =]
theorem fourthPowerHom_apply (c : Circle) : fourthPowerHom c = c ^ 4 := by rfl

/-- The kernel of `c ↦ c ^ 4` on `Circle` is exactly the fourth-root subgroup `C₄`. -/
theorem fourthPowerHom_ker : fourthPowerHom.ker = TauCeti.cyclicCircleSubgroup 4 := by
  ext c; simp [fourthPowerHom, MonoidHom.mem_ker, TauCeti.mem_cyclicCircleSubgroup_iff]

/-- Every unit complex number `u ∈ S¹` has a fourth root on `S¹`. -/
theorem fourthPowerHom_surjective : Function.Surjective fourthPowerHom := by
  intro u; obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  refine ⟨Circle.exp (θ / 4), ?_⟩
  rw [fourthPowerHom_apply, ← Circle.exp_natCast_mul]; congr 1; push_cast; ring

/-- Canonical group isomorphism `UnitCross = Circle ⧸ C₄ ≃* Circle` induced by `c ↦ c ^ 4`. -/
def unitCrossMulEquivCircle : UnitCross ≃* Circle :=
  (QuotientGroup.quotientMulEquivOfEq fourthPowerHom_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective fourthPowerHom fourthPowerHom_surjective)

/-- Evaluation of `unitCrossMulEquivCircle` on a coset representative `c : Circle`. -/
@[simp, grind =]
theorem unitCrossMulEquivCircle_mk (c : Circle) :
    unitCrossMulEquivCircle (QuotientGroup.mk c) = c ^ 4 := by rfl

/-- The four unit branches of a cross determined by a representative branch `c ∈ Circle`, obtained
by rotating `c` by `j · π/2` for `j ∈ Fin 4`. -/
def crossBranches (c : Circle) (j : Fin 4) : Circle :=
  c * Circle.exp ((j : ℝ) * (Real.pi / 2))

/-- Definitional unfolding of `crossBranches`. -/
theorem crossBranches_def (c : Circle) (j : Fin 4) :
    crossBranches c j = c * Circle.exp ((j : ℝ) * (Real.pi / 2)) := by rfl

/-- All four branches of a unit cross map to the same fourth-power representative `c ^ 4`. -/
@[simp]
theorem crossBranches_pow_four (c : Circle) (j : Fin 4) :
    (crossBranches c j) ^ 4 = c ^ 4 := by
  rw [crossBranches, mul_pow, ← Circle.exp_natCast_mul]
  have h4 : ((4 : ℕ) : ℝ) * ((j : ℝ) * (Real.pi / 2)) = ((j : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h4, Circle.exp_natCast_mul (2 * Real.pi) (j : ℕ), Circle.exp_two_pi, one_pow, mul_one]

/-- The four branches of a unit cross are pairwise distinct. -/
theorem crossBranches_injective (c : Circle) : Function.Injective (crossBranches c) := by
  intro i j hij
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (mul_left_cancel hij)
  have hdiff : ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) = 4 * (m : ℝ) := by
    have hmul : (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) - 4 * (m : ℝ)) * (Real.pi / 2) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · exact absurd (by linarith) Real.pi_ne_zero
  have hint : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) = 4 * m := by exact_mod_cast hdiff
  have hi : (i : ℕ) < 4 := i.isLt; have hj : (j : ℕ) < 4 := j.isLt
  exact Fin.ext (by omega)

/-- Real inner product of two unit complex numbers `c, n : Circle` equals `(c * n⁻¹).re`. -/
private theorem inner_circle_eq_re_mul_inv (c n : Circle) :
    inner ℝ (c : ℂ) (n : ℂ) = ((c * n⁻¹ : Circle) : ℂ).re := by
  rw [Complex.inner, Circle.coe_mul, Circle.coe_inv_eq_conj,
    ← Complex.conj_re ((c : ℂ) * conj (n : ℂ)), map_mul, Complex.conj_conj, mul_comm]

/-- Any two branches of the same cross are either equal, opposite, or orthogonal. -/
theorem crossBranches_inner_mem (c : Circle) (i j : Fin 4) :
    inner ℝ (crossBranches c i : ℂ) (crossBranches c j : ℂ) ∈ ({-1, 0, 1} : Set ℝ) := by
  rw [inner_circle_eq_re_mul_inv]
  have hquot : crossBranches c i * (crossBranches c j)⁻¹ =
      Circle.exp (((i : ℝ) - (j : ℝ)) * (Real.pi / 2)) := by
    simp only [crossBranches, mul_inv]
    rw [mul_mul_mul_comm, mul_inv_cancel, one_mul, ← Circle.exp_neg, ← Circle.exp_add]
    congr 1; ring
  rw [hquot, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  set d : ℤ := (i : ℕ) - (j : ℕ)
  rw [show ((i : ℝ) - (j : ℝ)) * (Real.pi / 2) = (d : ℝ) * (Real.pi / 2) by simp [d]]
  rw [show Real.cos ((d : ℝ) * (Real.pi / 2)) = Real.cos (((|d| : ℤ) : ℝ) * (Real.pi / 2)) by
    rcases le_or_gt 0 d with hd | hd
    · rw [abs_of_nonneg hd]
    · rw [abs_of_neg hd, Int.cast_neg, neg_mul, Real.cos_neg]]
  have habs : |d| = 0 ∨ |d| = 1 ∨ |d| = 2 ∨ |d| = 3 := by
    have hi : (i : ℕ) < 4 := i.isLt; have hj : (j : ℕ) < 4 := j.isLt
    rcases le_or_gt 0 d with h0 | h0
    · rw [abs_of_nonneg h0]; omega
    · rw [abs_of_neg h0]; omega
  rcases habs with h | h | h | h <;> rw [h]
  · simp
  · simp [Real.cos_pi_div_two]
  · rw [show ((2 : ℤ) : ℝ) * (Real.pi / 2) = Real.pi by push_cast; ring]; simp [Real.cos_pi]
  · rw [show ((3 : ℤ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi by push_cast; ring]
    simp [Real.cos_add_pi, Real.cos_pi_div_two]

/-- **Boundary alignment equivalence**: for a unit cross branch `c ∈ S¹` and unit outward boundary
normal `n ∈ S¹`, the alignment condition `c · n ∈ {-1, 0, 1}` holds if and only if `c ^ 4 = n ^ 4`.
-/
theorem boundaryAlignment_iff_pow_four_eq (c n : Circle) :
    inner ℝ (c : ℂ) (n : ℂ) ∈ ({-1, 0, 1} : Set ℝ) ↔ c ^ 4 = n ^ 4 := by
  set w : Circle := c * n⁻¹
  rw [inner_circle_eq_re_mul_inv c n,
    show c ^ 4 = n ^ 4 ↔ w ^ 4 = 1 by simp only [w, mul_pow, inv_pow, mul_inv_eq_one]]
  have hnorm : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
    have h := Complex.sq_norm (w : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
    linarith [sq (w : ℂ).re, sq (w : ℂ).im]
  have hw4 : w ^ 4 = 1 ↔ ((w : ℂ) ^ 4).re = 1 ∧ ((w : ℂ) ^ 4).im = 0 := by
    constructor
    · intro h
      have hc : (w : ℂ) ^ 4 = 1 := by exact_mod_cast congrArg ((↑) : Circle → ℂ) h
      simp [hc]
    · intro ⟨hre, him⟩
      apply Circle.coe_injective; push_cast; exact Complex.ext hre him
  have hre4 : ((w : ℂ) ^ 4).re =
      (w : ℂ).re ^ 4 - 6 * (w : ℂ).re ^ 2 * (w : ℂ).im ^ 2 + (w : ℂ).im ^ 4 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  have him4 : ((w : ℂ) ^ 4).im =
      4 * (w : ℂ).re * (w : ℂ).im * ((w : ℂ).re ^ 2 - (w : ℂ).im ^ 2) := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  rw [hw4, hre4, him4]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h)
    · have him0 : (w : ℂ).im = 0 := by nlinarith
      rw [h, him0]; norm_num
    · have himsq : (w : ℂ).im ^ 2 = 1 := by nlinarith
      rw [h]; constructor <;> nlinarith
    · have him0 : (w : ℂ).im = 0 := by nlinarith
      rw [h, him0]; norm_num
  · rintro ⟨hre1, _⟩
    have hprod : (w : ℂ).re ^ 2 * (w : ℂ).im ^ 2 = 0 := by
      have hid : ((w : ℂ).re ^ 2 + (w : ℂ).im ^ 2) ^ 2 -
          ((w : ℂ).re ^ 4 - 6 * (w : ℂ).re ^ 2 * (w : ℂ).im ^ 2 + (w : ℂ).im ^ 4) =
          8 * ((w : ℂ).re ^ 2 * (w : ℂ).im ^ 2) := by ring
      rw [hnorm, one_pow, hre1] at hid; linarith
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact Or.inr (Or.inl (sq_eq_zero_iff.mp h1))
    · have him_eq : (w : ℂ).im = 0 := sq_eq_zero_iff.mp h2
      rcases sq_eq_one_iff.mp (by rw [him_eq] at hnorm; linarith : (w : ℂ).re ^ 2 = 1) with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h

/-! ### Section 2: Loop Brouwer degree, angle integral, and orientation reversal -/

/-- Normalize a nonzero complex number `z ≠ 0` to a point on `Circle`. -/
def unitCircleOfNeZero (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨(‖z‖⁻¹ : ℝ) • z, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg z)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)])⟩

/-- Coercion of `unitCircleOfNeZero` to `ℂ`. -/
@[simp, grind =]
theorem coe_unitCircleOfNeZero (z : ℂ) (hz : z ≠ 0) :
    (unitCircleOfNeZero z hz : ℂ) = (‖z‖⁻¹ : ℝ) • z := by rfl

/-- Normalization of a continuous nowhere-vanishing `ℂ`-valued map into `Circle` is continuous. -/
theorem continuous_unitCircleOfNeZero {α : Type*} [TopologicalSpace α] {f : α → ℂ}
    (hf : Continuous f) (hne : ∀ x, f x ≠ 0) :
    Continuous fun x ↦ unitCircleOfNeZero (f x) (hne x) :=
  Continuous.subtype_mk
    (((continuous_norm.comp hf).inv₀ fun x ↦ norm_ne_zero_iff.2 (hne x)).smul hf) _

/-- The direction loop in `Circle` associated to a continuous nowhere-vanishing planar vector
field `v : ℂ → ℂ` along a closed loop `γ : Path x₀ x₀` in `ℂ`. -/
def unitDirectionLoop {x₀ : ℂ} (γ : Path x₀ x₀) {v : ℂ → ℂ}
    (hv : ContinuousOn v (Set.range γ)) (hne : ∀ t : I, v (γ t) ≠ 0) :
    Path (unitCircleOfNeZero (v x₀) (by simpa [γ.source] using hne 0))
      (unitCircleOfNeZero (v x₀) (by simpa [γ.source] using hne 0)) where
  toFun t := unitCircleOfNeZero (v (γ t)) (hne t)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hcomp : Continuous fun t : I ↦ v (γ t) :=
      hv.comp_continuous γ.continuous fun t ↦ ⟨t, rfl⟩
    exact ((continuous_norm.comp hcomp).inv₀ fun t ↦ norm_ne_zero_iff.2 (hne t)).smul hcomp
  source' := by apply Circle.coe_injective; simp [γ.source]
  target' := by apply Circle.coe_injective; simp [γ.target]

/-- Evaluation of `unitDirectionLoop` at `t ∈ I`. -/
@[simp, grind =]
theorem unitDirectionLoop_apply {x₀ : ℂ} (γ : Path x₀ x₀) {v : ℂ → ℂ}
    (hv : ContinuousOn v (Set.range γ)) (hne : ∀ t : I, v (γ t) ≠ 0) (t : I) :
    unitDirectionLoop γ hv hne t = unitCircleOfNeZero (v (γ t)) (hne t) := by rfl

/-- **Brouwer degree along a closed curve**: the integer winding degree of the normalized direction
loop of a nowhere-vanishing vector field `v` along a closed loop `γ`. -/
def loopBrouwerDegree {x₀ : ℂ} (γ : Path x₀ x₀) {v : ℂ → ℂ}
    (hv : ContinuousOn v (Set.range γ)) (hne : ∀ t : I, v (γ t) ≠ 0) : ℤ :=
  Circle.degree (unitDirectionLoop γ hv hne)

/-- Definitional unfolding of `loopBrouwerDegree`. -/
theorem loopBrouwerDegree_def {x₀ : ℂ} (γ : Path x₀ x₀) {v : ℂ → ℂ}
    (hv : ContinuousOn v (Set.range γ)) (hne : ∀ t : I, v (γ t) ≠ 0) :
    loopBrouwerDegree γ hv hne = Circle.degree (unitDirectionLoop γ hv hne) := by rfl

/-- **Integral formula for Brouwer degree**: for any loop `γ` in `Circle` with a `C¹` angle lift
`θ : ℝ → ℝ` (`Circle.exp (θ t) = γ t` on `[0, 1]`), `deg(γ) = (1 / (2π)) ∫₀¹ θ'(t) dt`. -/
theorem degree_eq_integral_deriv_div_two_pi {x : Circle} (γ : Path x x)
    {θ θ' : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Set.Icc (0 : ℝ) 1))
    (hθ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt θ (θ' t) t)
    (hθ'_int : IntervalIntegrable θ' MeasureTheory.volume 0 1)
    (hlift : ∀ t : I, Circle.exp (θ t) = γ t) :
    (Circle.degree γ : ℝ) = (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..1, θ' t := by
  have hftc : ∫ t in (0 : ℝ)..1, θ' t = θ 1 - θ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hθ_deriv t (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht))
      hθ'_int
  have hsub : θ (1 : I) - θ (0 : I) = Circle.degree γ * (2 * Real.pi) :=
    Circle.sub_eq_degree_mul γ (hθ_cont.comp_continuous continuous_subtype_val fun t ↦ t.2) hlift
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [hftc]
  change (Circle.degree γ : ℝ) = (1 / (2 * Real.pi)) * (θ (1 : I) - θ (0 : I))
  rw [hsub]; field_simp [hpi]

/-- **Integral formula for `loopBrouwerDegree`**: for a continuous nowhere-vanishing vector field
`v` along a closed loop `γ` with a `C¹` direction-angle lift `θ : ℝ → ℝ` satisfying
`Circle.exp (θ t) = unitCircleOfNeZero (v (γ t)) (hne t)`,
`(loopBrouwerDegree γ hv hne : ℝ) = (1 / (2π)) ∫₀¹ θ'(t) dt`. -/
theorem loopBrouwerDegree_eq_integral_deriv_div_two_pi {x₀ : ℂ} (γ : Path x₀ x₀) {v : ℂ → ℂ}
    (hv : ContinuousOn v (Set.range γ)) (hne : ∀ t : I, v (γ t) ≠ 0) {θ θ' : ℝ → ℝ}
    (hθ_cont : ContinuousOn θ (Set.Icc (0 : ℝ) 1))
    (hθ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt θ (θ' t) t)
    (hθ'_int : IntervalIntegrable θ' MeasureTheory.volume 0 1)
    (hlift : ∀ t : I, Circle.exp (θ t) = unitCircleOfNeZero (v (γ t)) (hne t)) :
    (loopBrouwerDegree γ hv hne : ℝ) = (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..1, θ' t := by
  rw [loopBrouwerDegree_def]
  exact degree_eq_integral_deriv_div_two_pi (unitDirectionLoop γ hv hne)
    hθ_cont hθ_deriv hθ'_int (fun t ↦ by simpa [unitDirectionLoop_apply] using hlift t)

/-- **Fourth-power degree quadrupling for loops**: raising a `Circle` loop pointwise to the 4th
power multiplies its Brouwer degree by `4`. -/
theorem loopDegree_pow_four {x : Circle} (γ : Path x x) :
    Circle.degree (γ.map (continuous_pow 4)) = 4 * Circle.degree γ := by simp

/-- **Fourth-power degree quadrupling for circle self-maps**:
`(g ^ 4).circleDegree = 4 * g.circleDegree`. -/
theorem circleDegree_pow_four (g : C(Circle, Circle)) :
    (g ^ 4).circleDegree = 4 * g.circleDegree := by simp

/-- Reversing the orientation of a closed loop `γ` negates `loopBrouwerDegree`. -/
theorem loopBrouwerDegree_symm {x₀ : ℂ} (γ : Path x₀ x₀) {v : ℂ → ℂ}
    (hv : ContinuousOn v (Set.range γ)) (hne : ∀ t : I, v (γ t) ≠ 0)
    (hv' : ContinuousOn v (Set.range γ.symm)) (hne' : ∀ t : I, v (γ.symm t) ≠ 0) :
    loopBrouwerDegree γ.symm hv' hne' = -loopBrouwerDegree γ hv hne := by
  rw [loopBrouwerDegree_def, loopBrouwerDegree_def, ← Circle.degree_symm]
  refine Circle.degree_congr _ _ fun t ↦ ?_
  apply Circle.coe_injective; simp [unitDirectionLoop_apply, Path.symm_apply]

/-- The standard counterclockwise unit circle loop `t ↦ (Circle.expLoop t : ℂ)` in `ℂ`. -/
def unitCircleLoop : Path (1 : ℂ) 1 :=
  Circle.expLoop.map continuous_subtype_val

/-- Evaluation of `unitCircleLoop` at `t ∈ I`. -/
@[simp, grind =]
theorem unitCircleLoop_apply (t : I) : unitCircleLoop t = (Circle.expLoop t : ℂ) := by rfl

/-- Every point of `unitCircleLoop` is nonzero. -/
theorem unitCircleLoop_ne_zero (t : I) : unitCircleLoop t ≠ 0 := by
  rw [unitCircleLoop_apply]; exact Circle.coe_ne_zero _

/-- Every point of `unitCircleLoop.symm` is nonzero. -/
theorem unitCircleLoop_symm_ne_zero (t : I) : unitCircleLoop.symm t ≠ 0 := by
  rw [Path.symm_apply]; exact unitCircleLoop_ne_zero _

/-- **Orientation-reversal counterexample**: reversing the orientation of a closed loop negates its
Brouwer degree (`Circle.degree γ.symm = -Circle.degree γ` and
`loopBrouwerDegree γ.symm = -loopBrouwerDegree γ`). For the unit-circle loop `unitCircleLoop`
with `v = id`, the counterclockwise degree is `1` while the reversed degree is `-1 ≠ 1`. -/
theorem erratum_loopDegree_orientation_reversal :
    Circle.degree Circle.expLoop = 1 ∧
      Circle.degree Circle.expLoop.symm = -1 ∧
      Circle.degree Circle.expLoop.symm ≠ Circle.degree Circle.expLoop ∧
      loopBrouwerDegree (v := id) unitCircleLoop continuousOn_id unitCircleLoop_ne_zero = 1 ∧
      loopBrouwerDegree (v := id) unitCircleLoop.symm continuousOn_id
        unitCircleLoop_symm_ne_zero = -1 ∧
      loopBrouwerDegree (v := id) unitCircleLoop.symm continuousOn_id
        unitCircleLoop_symm_ne_zero ≠
        loopBrouwerDegree (v := id) unitCircleLoop continuousOn_id unitCircleLoop_ne_zero := by
  have hdeg : loopBrouwerDegree (v := id) unitCircleLoop continuousOn_id
      unitCircleLoop_ne_zero = 1 := by
    rw [loopBrouwerDegree_def, ← Circle.degree_expLoop]
    refine Circle.degree_congr _ _ fun t ↦ Circle.coe_injective ?_
    rw [unitDirectionLoop_apply, coe_unitCircleOfNeZero, id, unitCircleLoop_apply,
      Circle.norm_coe, inv_one, one_smul]
  have hsymm : loopBrouwerDegree (v := id) unitCircleLoop.symm continuousOn_id
      unitCircleLoop_symm_ne_zero = -1 := by
    rw [loopBrouwerDegree_symm unitCircleLoop continuousOn_id unitCircleLoop_ne_zero, hdeg]
  refine ⟨Circle.degree_expLoop, ?_, ?_, hdeg, hsymm, ?_⟩
  · rw [Circle.degree_symm, Circle.degree_expLoop]
  · rw [Circle.degree_symm, Circle.degree_expLoop]; norm_num
  · rw [hdeg, hsymm]; norm_num

/-! ### Section 3: Isolated singularity indices — source, sink, vortex, and saddle (Fig. 2) -/

/-- Intrinsic local index of a continuous planar vector field `v : ℂ → ℂ` at `z ∈ ℂ`, defined via
`PoincareHopf.vectorFieldIndex`. -/
def planarVectorFieldIndex {v : ℂ → ℂ} (hv : Continuous v) (z : ℂ) : ℤ :=
  PoincareHopf.vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
    (v := fun x : ℂ ↦ (v x : TangentSpace 𝓘(ℝ, ℂ) x))
    (PoincareHopf.continuous_totalSpaceMk_model hv) z

/-- Definitional unfolding of `planarVectorFieldIndex`. -/
theorem planarVectorFieldIndex_def {v : ℂ → ℂ} (hv : Continuous v) (z : ℂ) :
    planarVectorFieldIndex hv z =
      PoincareHopf.vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun x : ℂ ↦ (v x : TangentSpace 𝓘(ℝ, ℂ) x))
        (PoincareHopf.continuous_totalSpaceMk_model hv) z := by rfl

/-- Real determinant of multiplication by `I` on `ℂ` (the `90°` counterclockwise rotation
`(x, y) ↦ (-y, x)`) is `1`. -/
private theorem det_mulI_complex :
    (ContinuousLinearMap.mul ℝ ℂ Complex.I).det = 1 := by
  have hlin : (ContinuousLinearMap.mul ℝ ℂ Complex.I).toLinearMap =
      LinearMap.mulLeft ℝ Complex.I := LinearMap.ext fun _ ↦ rfl
  rw [ContinuousLinearMap.det, hlin, ← LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- **Source benchmark**: the radial source `z ↦ z` has local index `+1` at `0` and Brouwer degree
`+1` on the unit disk. -/
theorem source_index :
    planarVectorFieldIndex (v := fun z : ℂ ↦ z) continuous_id 0 = 1 ∧
      TauCeti.brouwerDegree (fun z : ℂ ↦ z) (Metric.ball 0 1) 0 = 1 := by
  refine ⟨?_, TauCeti.brouwerDegree_id_of_mem isOpen_ball (mem_ball_self zero_lt_one)⟩
  simpa [planarVectorFieldIndex] using
    PoincareHopf.vectorFieldIndex_model_sub_self (E := ℂ) (n := 1)
      Complex.finrank_real_complex (0 : ℂ)

/-- **Sink benchmark**: the radial sink `z ↦ -z` has local index `+1` at `0` and Brouwer degree
`+1` on the unit disk. -/
theorem sink_index :
    planarVectorFieldIndex (v := fun z : ℂ ↦ -z) continuous_neg 0 = 1 ∧
      TauCeti.brouwerDegree (fun z : ℂ ↦ -z) (Metric.ball 0 1) 0 = 1 := by
  have hdet : (-ContinuousLinearMap.id ℝ ℂ).det = 1 := by
    have hsmul : (-ContinuousLinearMap.id ℝ ℂ).toLinearMap = (-1 : ℝ) • LinearMap.id := by
      ext z; simp
    rw [ContinuousLinearMap.det, hsmul, LinearMap.det_smul, Complex.finrank_real_complex,
      LinearMap.det_id]; norm_num
  refine ⟨?_, ?_⟩
  · simpa [planarVectorFieldIndex] using
      PoincareHopf.vectorFieldIndex_model_neg_sub_self (E := ℂ) (n := 1)
        Complex.finrank_real_complex (0 : ℂ)
  · have h := TauCeti.brouwerDegree_eq_sign_det_of_unique isOpen_ball isBounded_ball
      continuous_neg.continuousOn (mem_ball_self zero_lt_one) neg_zero
      (fun x _ hx ↦ neg_eq_zero.1 hx) (hasFDerivAt_id (0 : ℂ)).neg
      (by rw [hdet]; exact one_ne_zero)
    rw [h, hdet]; simp

/-- **Vortex benchmark**: the planar vortex `z ↦ i z` (i.e. `(x, y) ↦ (-y, x)`) has local index
`+1` at `0` and Brouwer degree `+1` on the unit disk. -/
theorem vortex_index :
    planarVectorFieldIndex (v := fun z : ℂ ↦ Complex.I * z) (by fun_prop) 0 = 1 ∧
      TauCeti.brouwerDegree (fun z : ℂ ↦ Complex.I * z) (Metric.ball 0 1) 0 = 1 := by
  let A : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ Complex.I
  have hdet : A.det = 1 := det_mulI_complex
  refine ⟨?_, ?_⟩
  · have h := PoincareHopf.vectorFieldIndex_model_linear (E := ℂ) (n := 1)
      Complex.finrank_real_complex A (by rw [hdet]; exact one_ne_zero)
    rw [hdet] at h; simpa [planarVectorFieldIndex, A] using h
  · have h := TauCeti.brouwerDegree_eq_sign_det_of_unique isOpen_ball isBounded_ball
      (by fun_prop : Continuous fun z : ℂ ↦ Complex.I * z).continuousOn
      (mem_ball_self zero_lt_one) (mul_zero Complex.I)
      (fun x _ hx ↦ (mul_eq_zero.mp hx).resolve_left Complex.I_ne_zero)
      A.hasFDerivAt (by rw [hdet]; exact one_ne_zero)
    rw [h, hdet]; simp

/-- **Saddle benchmark**: the planar saddle `z ↦ conj z` (i.e. `(x, y) ↦ (x, -y)`) has local index
`-1` at `0` and Brouwer degree `-1` on the unit disk. -/
theorem saddle_index :
    planarVectorFieldIndex (v := fun z : ℂ ↦ conj z) Complex.continuous_conj 0 = -1 ∧
      TauCeti.brouwerDegree (fun z : ℂ ↦ conj z) (Metric.ball 0 1) 0 = -1 := by
  let A : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hdet : A.det = -1 := by change A.toLinearMap.det = -1; simp [A]
  refine ⟨?_, ?_⟩
  · have h := PoincareHopf.vectorFieldIndex_model_linear (E := ℂ) (n := 1)
      Complex.finrank_real_complex A (by rw [hdet]; norm_num)
    rw [hdet] at h; simpa [planarVectorFieldIndex, A] using h
  · have h := TauCeti.brouwerDegree_eq_sign_det_of_unique isOpen_ball isBounded_ball
      Complex.continuous_conj.continuousOn (mem_ball_self zero_lt_one) (map_zero _)
      (fun x _ hx ↦ star_eq_zero.1 hx) A.hasFDerivAt (by rw [hdet]; norm_num)
    rw [h, hdet]; simp

/-! ### Section 4: Euler characteristic and multi-boundary planar index conservation -/

/-- Euler–Poincaré characteristic `χ(M) = 2 - 2g - b` of a compact orientable surface of genus `g`
with `b` boundary components. -/
def surfaceEulerChar (g b : ℕ) : ℤ :=
  2 - 2 * (g : ℤ) - (b : ℤ)

/-- Definitional unfolding of `surfaceEulerChar`. -/
theorem surfaceEulerChar_def (g b : ℕ) :
    surfaceEulerChar g b = 2 - 2 * (g : ℤ) - (b : ℤ) := by rfl

/-- For a planar region (`g = 0`) with one external boundary and `N_int` internal holes
(`b = 1 + N_int`), the Euler–Poincaré characteristic equals `1 - N_int`. -/
@[simp]
theorem surfaceEulerChar_planar (N_int : ℕ) :
    surfaceEulerChar 0 (1 + N_int) = 1 - (N_int : ℤ) := by
  unfold surfaceEulerChar; omega

/-- Local index of a rescaled and shifted planar field `z ↦ r⁻¹ • g(c + r * z)` at `w` equals
the local index of `g` at `c + r * w`. -/
private theorem planarVectorFieldIndex_affine_rescale {g : ℂ → ℂ} (hg : Continuous g)
    (c : ℂ) {r : ℝ} (hr : 0 < r) (w : ℂ) :
    planarVectorFieldIndex (v := fun z : ℂ ↦ (r⁻¹ : ℝ) • g (c + (r : ℂ) * z))
        (by fun_prop) w =
      planarVectorFieldIndex hg (c + (r : ℂ) * w) := by
  let Φ : ℂ ≃L[ℝ] ℂ :=
    { toFun := fun z ↦ (r : ℂ) * z
      invFun := fun z ↦ (r⁻¹ : ℂ) * z
      map_add' := fun x y ↦ mul_add _ x y
      map_smul' := fun a x ↦ by simp [Complex.real_smul]; ring
      left_inv := fun z ↦ by field_simp [hr.ne']
      right_inv := fun z ↦ by field_simp [hr.ne']
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let φ : ℂ → ℂ := fun z ↦ c + (r : ℂ) * z
  have hφ_deriv : ∀ z : ℂ, HasFDerivAt φ (Φ : ℂ →L[ℝ] ℂ) z := fun z ↦ by
    simpa [φ, Φ] using (Φ.toContinuousLinearMap.hasFDerivAt (x := z)).const_add c
  have hφ_loc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ :=
    TauCeti.isLocalDiffeomorph_of_mfderiv_eq
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff le_rfl fun z ↦
        ⟨((NormedSpace.fromTangentSpace z).trans Φ).trans
            (NormedSpace.fromTangentSpace (φ z)).symm,
          by rw [mfderiv_eq_fderiv, (hφ_deriv z).fderiv]; rfl⟩
  have hpull_eq : ∀ z : ℂ,
      PoincareHopf.pullbackVectorField hφ_loc
          (fun x : ℂ ↦ (g x : TangentSpace 𝓘(ℝ, ℂ) x)) z =
        ((r⁻¹ : ℝ) • g (c + (r : ℂ) * z) : TangentSpace 𝓘(ℝ, ℂ) z) := fun z ↦
    (PoincareHopf.pullbackVectorField_eq_iff hφ_loc
      (fun x : ℂ ↦ (g x : TangentSpace 𝓘(ℝ, ℂ) x)) z _).2 <| by
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z ((r⁻¹ : ℝ) • g (φ z)) = g (φ z)
      rw [mfderiv_eq_fderiv, (hφ_deriv z).fderiv]
      change (r : ℂ) * ((r⁻¹ : ℝ) • g (φ z)) = g (φ z)
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne',
        Complex.ofReal_one, one_mul]
  have hpb := PoincareHopf.vectorFieldIndex_pullback (E := ℂ) (n := 1)
    Complex.finrank_real_complex hφ_loc (v := fun x : ℂ ↦ (g x : TangentSpace 𝓘(ℝ, ℂ) x))
    (PoincareHopf.continuous_totalSpaceMk_model hg) w
  have hcongr : PoincareHopf.vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
      (v := PoincareHopf.pullbackVectorField hφ_loc
        (fun x : ℂ ↦ (g x : TangentSpace 𝓘(ℝ, ℂ) x)))
      (PoincareHopf.continuous_pullbackVectorField hφ_loc
        (PoincareHopf.continuous_totalSpaceMk_model hg)) w =
      planarVectorFieldIndex (v := fun z : ℂ ↦ (r⁻¹ : ℝ) • g (c + (r : ℂ) * z))
        (by fun_prop) w :=
    PoincareHopf.vectorFieldIndex_congr_nhds _ _ _ (Filter.Eventually.of_forall hpull_eq)
  rw [← hcongr, hpb]; rfl

/-- Circle degree on any disk `ball c r` equals the sum of local indices of `g` at its zeros
inside `ball c r`, provided `g` is continuous and has finitely many zeros in `ball c r` and none
on `sphere c r`. -/
theorem circleDegree_on_disk_eq_sum_vectorFieldIndex {g : ℂ → ℂ} (hg : Continuous g)
    {c : ℂ} {r : ℝ} (hr : 0 < r) {Z_disk : Finset ℂ}
    (hZ : ∀ z ∈ Metric.closedBall c r, z ∈ Z_disk ↔ g z = 0)
    (hZball : ∀ z ∈ Z_disk, z ∈ Metric.ball c r) (u : C(Circle, Circle))
    (hu : ∀ w : Circle,
      (u w : ℂ) = (‖g (c + (r : ℂ) * (w : ℂ))‖⁻¹ : ℝ) • g (c + (r : ℂ) * (w : ℂ))) :
    u.circleDegree = ∑ z ∈ Z_disk, planarVectorFieldIndex hg z := by
  let gScaled : ℂ → ℂ := fun z ↦ (r⁻¹ : ℝ) • g (c + (r : ℂ) * z)
  have hgScaled_cont : Continuous gScaled := by fun_prop
  let gExt : ℂ → ℂ := fun z ↦
    if ‖z‖ ≤ 1 then gScaled z else (‖z‖ : ℂ) * gScaled ((‖z‖⁻¹ : ℝ) • z)
  have hgExt_cont : Continuous gExt := by
    have hcont2 : ContinuousOn (fun z : ℂ ↦ (‖z‖ : ℂ) * gScaled ((‖z‖⁻¹ : ℝ) • z))
        {z : ℂ | 1 ≤ ‖z‖} :=
      (Complex.continuous_ofReal.comp continuous_norm).continuousOn.mul
        (hgScaled_cont.comp_continuousOn <|
          ((continuous_norm.continuousOn.inv₀ fun z hz ↦ by
            have h1 : 1 ≤ ‖z‖ := hz; linarith)).smul continuousOn_id)
    rw [← continuousOn_univ, ← show {z : ℂ | ‖z‖ ≤ 1} ∪ {z : ℂ | 1 ≤ ‖z‖} = Set.univ
      by ext z; simp [le_total]]
    refine ContinuousOn.union_of_isClosed
      (hgScaled_cont.continuousOn.congr fun z hz ↦ by have h1 : ‖z‖ ≤ 1 := hz; simp [gExt, h1])
      (hcont2.congr fun z hz ↦ by
        have h1 : 1 ≤ ‖z‖ := hz
        by_cases hle : ‖z‖ ≤ 1
        · simp [gExt, le_antisymm hle h1]
        · simp [gExt, hle])
      (isClosed_le continuous_norm continuous_const)
      (isClosed_le continuous_const continuous_norm)
  have hg_ne_sphere : ∀ w : ℂ, ‖w‖ = 1 → gScaled w ≠ 0 := fun w hw h0 ↦ by
    have hmem_cl : c + (r : ℂ) * w ∈ Metric.closedBall c r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le, hw, mul_one]
    have hmem_ball := hZball _ ((hZ _ hmem_cl).2
      ((smul_eq_zero.mp h0).resolve_left (inv_ne_zero hr.ne')))
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le, hw, mul_one] at hmem_ball
    exact lt_irrefl r hmem_ball
  let Z' : Finset ℂ := Z_disk.image fun z ↦ ((r⁻¹ : ℝ) : ℂ) * (z - c)
  have hZ'_ball : ∀ w ∈ Z', ‖w‖ < 1 := fun w hw ↦ by
    rcases Finset.mem_image.1 hw with ⟨z, hz, rfl⟩
    have hzb := hZball z hz; rw [Metric.mem_ball, dist_eq_norm] at hzb
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    exact (inv_mul_lt_one₀ hr).2 hzb
  have hZ'_iff : ∀ w : ℂ, w ∈ Z' ↔ gExt w = 0 := fun w ↦ by
    by_cases hle : ‖w‖ ≤ 1
    · have hmem_cl : c + (r : ℂ) * w ∈ Metric.closedBall c r := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.le]; nlinarith
      simp only [gExt, hle, ↓reduceIte, gScaled, smul_eq_zero, inv_eq_zero, hr.ne', false_or]
      constructor
      · intro hw; rcases Finset.mem_image.1 hw with ⟨z, hz, hzw⟩
        have hcr : c + (r : ℂ) * w = z := by rw [← hzw]; push_cast; field_simp [hr.ne']; ring
        rw [hcr]; exact (hZ z (Metric.ball_subset_closedBall (hZball z hz))).1 hz
      · intro hg0
        refine Finset.mem_image.2 ⟨c + (r : ℂ) * w, (hZ _ hmem_cl).2 hg0, ?_⟩
        push_cast; field_simp [hr.ne']; ring
    · have hgt : 1 < ‖w‖ := lt_of_not_ge hle
      have hw0 : ‖w‖ ≠ 0 := by linarith
      have hunit : ‖(‖w‖⁻¹ : ℝ) • w‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w)), inv_mul_cancel₀ hw0]
      have hne_ext : gExt w ≠ 0 := by
        simp only [gExt, hle, ↓reduceIte, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, hw0,
          false_or]
        exact hg_ne_sphere _ hunit
      exact ⟨fun hw ↦ absurd (hZ'_ball w hw) (by linarith), fun h ↦ absurd h hne_ext⟩
  have hu_ext : ∀ w : Circle, (u w : ℂ) = (‖gExt w‖⁻¹ : ℝ) • gExt w := fun w ↦ by
    have hge : gExt w = (r⁻¹ : ℝ) • g (c + (r : ℂ) * (w : ℂ)) := by simp [gExt, gScaled]
    rw [hu w, hge, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
      mul_inv, inv_inv, smul_smul]
    congr 1; field_simp [hr.ne']
  rw [PaperLib.PoincareHopf.circleDegree_eq_sum_vectorFieldIndex
    hgExt_cont hZ'_iff hZ'_ball u hu_ext]
  refine Finset.sum_bij (fun w _ ↦ c + (r : ℂ) * w) ?_ ?_ ?_ ?_
  · intro w hw; rcases Finset.mem_image.1 hw with ⟨z, hz, rfl⟩
    have hcr : c + (r : ℂ) * (((r⁻¹ : ℝ) : ℂ) * (z - c)) = z := by
      push_cast; field_simp [hr.ne']; ring
    rw [hcr]; exact hz
  · exact fun _ _ _ _ h ↦ mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (add_left_cancel h)
  · intro z hz
    refine ⟨((r⁻¹ : ℝ) : ℂ) * (z - c), Finset.mem_image.2 ⟨z, hz, rfl⟩, ?_⟩
    push_cast; field_simp [hr.ne']; ring
  · intro w hw
    have heq_nhds : gExt =ᶠ[𝓝 w] gScaled := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hZ'_ball w hw))] with z hz
      simp [gExt, le_of_lt (mem_ball_zero_iff.1 hz)]
    have hidx1 : PoincareHopf.vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun x : ℂ ↦ (gExt x : TangentSpace 𝓘(ℝ, ℂ) x))
        (PoincareHopf.continuous_totalSpaceMk_model hgExt_cont) w =
        planarVectorFieldIndex hgScaled_cont w :=
      PoincareHopf.vectorFieldIndex_congr_nhds _ _ _ heq_nhds
    rw [hidx1, planarVectorFieldIndex_affine_rescale hg c hr w]

/-- **Multi-boundary planar index conservation**: for a continuous planar vector field
`g : ℂ → ℂ` with finite zero set `Z ⊂ B(0, 1)`, `N_int` pairwise disjoint circular holes
`B(c_k, r_k) ⊂ B(0, 1)` whose boundaries avoid `Z`, and interior zeros
`Z_int = Z \ ⋃_k B(c_k, r_k)`, counterclockwise boundary traversals satisfy
`deg(g, ∂B(0, 1)) = ∑_{z ∈ Z_int} index(g, z) + ∑_k deg(g, ∂B(c_k, r_k))`. -/
theorem circleDegree_eq_sum_interior_index_add_sum_hole_circleDegree
    {N_int : ℕ} {g : ℂ → ℂ} (hg : Continuous g) {Z Z_int : Finset ℂ}
    (hZ : ∀ z, z ∈ Z ↔ g z = 0) (hZball : ∀ z ∈ Z, ‖z‖ < 1)
    {c : Fin N_int → ℂ} {r : Fin N_int → ℝ} (hr : ∀ k, 0 < r k)
    (hdisj : Pairwise fun j k ↦ Disjoint (Metric.ball (c j) (r j)) (Metric.ball (c k) (r k)))
    (havoid : ∀ k, ∀ z ∈ Metric.sphere (c k) (r k), g z ≠ 0)
    (hZ_int : ∀ z, z ∈ Z_int ↔ z ∈ Z ∧ ∀ k, z ∉ Metric.ball (c k) (r k))
    (u_ext : C(Circle, Circle)) (hu_ext : ∀ w : Circle, (u_ext w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w)
    (u_hole : Fin N_int → C(Circle, Circle))
    (hu_hole : ∀ (k : Fin N_int) (w : Circle),
      (u_hole k w : ℂ) =
        (‖g (c k + (r k : ℂ) * (w : ℂ))‖⁻¹ : ℝ) • g (c k + (r k : ℂ) * (w : ℂ))) :
    u_ext.circleDegree =
      (∑ z ∈ Z_int, planarVectorFieldIndex hg z) +
        ∑ k : Fin N_int, (u_hole k).circleDegree := by
  classical
  have htot : u_ext.circleDegree = ∑ z ∈ Z, planarVectorFieldIndex hg z :=
    PaperLib.PoincareHopf.circleDegree_eq_sum_vectorFieldIndex hg hZ hZball u_ext hu_ext
  have hhole : ∀ k : Fin N_int,
      (u_hole k).circleDegree =
        ∑ z ∈ Z.filter (fun z ↦ z ∈ Metric.ball (c k) (r k)),
          planarVectorFieldIndex hg z := fun k ↦ by
    refine circleDegree_on_disk_eq_sum_vectorFieldIndex hg (hr k)
      (Z_disk := Z.filter (fun z ↦ z ∈ Metric.ball (c k) (r k))) ?_ ?_ (u_hole k) (hu_hole k)
    · intro z hz; simp only [Finset.mem_filter, hZ]
      refine ⟨fun h ↦ h.1, fun hg0 ↦ ⟨hg0, lt_of_le_of_ne (Metric.mem_closedBall.1 hz)
        fun heq ↦ havoid k z (Metric.mem_sphere.2 heq) hg0⟩⟩
    · exact fun z hz ↦ (Finset.mem_filter.1 hz).2
  rw [htot]; simp_rw [hhole]
  let S_in : Finset ℂ := Z.filter (fun z ↦ ∃ k, z ∈ Metric.ball (c k) (r k))
  have hZ_int_eq : Z_int = Z.filter (fun z ↦ ¬ ∃ k, z ∈ Metric.ball (c k) (r k)) := by
    ext z; simp [hZ_int]
  have hsplit : ∑ z ∈ Z, planarVectorFieldIndex hg z =
      (∑ z ∈ Z_int, planarVectorFieldIndex hg z) + ∑ z ∈ S_in, planarVectorFieldIndex hg z := by
    rw [hZ_int_eq, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Z
      (fun z ↦ ∃ k, z ∈ Metric.ball (c k) (r k)) (planarVectorFieldIndex hg)).symm
  have hbiUnion : S_in = Finset.univ.biUnion
      (fun k : Fin N_int ↦ Z.filter (fun z ↦ z ∈ Metric.ball (c k) (r k))) := by
    ext z; simp [S_in]
  have hpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N_int)) : Set (Fin N_int))
      (fun k ↦ Z.filter (fun z ↦ z ∈ Metric.ball (c k) (r k))) := by
    intro j _ k _ hjk; change Disjoint _ _; rw [Finset.disjoint_left]
    intro z hzj hzk
    exact Set.disjoint_left.1 (hdisj hjk) (Finset.mem_filter.1 hzj).2 (Finset.mem_filter.1 hzk).2
  rw [hsplit, hbiUnion, Finset.sum_biUnion hpw]

/-- **Multi-boundary index conservation for clockwise internal holes**: when internal holes
`∂B(c_k, r_k)` are traversed clockwise (`w ↦ c_k + r_k · conj w`), the clockwise hole degrees carry
opposite sign, giving `deg(g, Γ_ext) = ∑_{z ∈ Z_int} index(g, z) - ∑_k deg(g, Γ_k)` (equivalently
`deg(g, Γ_ext) + ∑_k deg(g, Γ_k) = ∑_{z ∈ Z_int} index(g, z)`). -/
theorem circleDegree_eq_sum_interior_index_sub_sum_cw_hole_circleDegree
    {N_int : ℕ} {g : ℂ → ℂ} (hg : Continuous g) {Z Z_int : Finset ℂ}
    (hZ : ∀ z, z ∈ Z ↔ g z = 0) (hZball : ∀ z ∈ Z, ‖z‖ < 1)
    {c : Fin N_int → ℂ} {r : Fin N_int → ℝ} (hr : ∀ k, 0 < r k)
    (hdisj : Pairwise fun j k ↦ Disjoint (Metric.ball (c j) (r j)) (Metric.ball (c k) (r k)))
    (havoid : ∀ k, ∀ z ∈ Metric.sphere (c k) (r k), g z ≠ 0)
    (hZ_int : ∀ z, z ∈ Z_int ↔ z ∈ Z ∧ ∀ k, z ∉ Metric.ball (c k) (r k))
    (u_ext : C(Circle, Circle)) (hu_ext : ∀ w : Circle, (u_ext w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w)
    (u_hole_cw : Fin N_int → C(Circle, Circle))
    (hu_hole_cw : ∀ (k : Fin N_int) (w : Circle),
      (u_hole_cw k w : ℂ) =
        (‖g (c k + (r k : ℂ) * conj (w : ℂ))‖⁻¹ : ℝ) •
          g (c k + (r k : ℂ) * conj (w : ℂ))) :
    u_ext.circleDegree =
        (∑ z ∈ Z_int, planarVectorFieldIndex hg z) -
          ∑ k : Fin N_int, (u_hole_cw k).circleDegree ∧
      u_ext.circleDegree + ∑ k : Fin N_int, (u_hole_cw k).circleDegree =
        ∑ z ∈ Z_int, planarVectorFieldIndex hg z := by
  let u_hole : Fin N_int → C(Circle, Circle) :=
    fun k ↦ (u_hole_cw k).comp (Circle.conjHomeomorph : C(Circle, Circle))
  have hccw := circleDegree_eq_sum_interior_index_add_sum_hole_circleDegree hg hZ hZball hr
    hdisj havoid hZ_int u_ext hu_ext u_hole (fun k w ↦ by
      have h := hu_hole_cw k (Circle.conjHomeomorph w)
      rw [Circle.coe_conjHomeomorph_apply, Complex.conj_conj] at h; exact h)
  have hneg : ∀ k : Fin N_int, (u_hole k).circleDegree = -(u_hole_cw k).circleDegree := fun k ↦ by
    dsimp only [u_hole]
    rw [ContinuousMap.circleDegree_comp, ContinuousMap.circleDegree_conjHomeomorph]; ring
  simp_rw [hneg, Finset.sum_neg_distrib, ← sub_eq_add_neg] at hccw
  exact ⟨hccw, by linarith⟩

/-- **Clockwise internal-hole sign counterexample**: on the unit annulus
`G = B(0, 1) \ B(0, 1/2)` with the smooth nowhere-vanishing field `g(z) = z`, `u_ext = id` on
`∂B(0, 1)` has degree `1` and the clockwise hole map `u_hole_cw = conjHomeomorph` along
`w ↦ (1/2) * conj w` has degree `-1`, while `g` has no zeros in `closedBall 0 1 \ ball 0 (1/2)`.
Thus `u_ext.circleDegree ≠ 0 + u_hole_cw.circleDegree` (`1 ≠ -1`), whereas the minus-sign relation
holds (`1 = 0 - (-1)`). -/
theorem erratum_section24_clockwise_hole_sign :
    let u_ext : C(Circle, Circle) := ContinuousMap.id Circle
    let u_hole_cw : C(Circle, Circle) := (Circle.conjHomeomorph : C(Circle, Circle))
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1 \ Metric.ball (0 : ℂ) (1 / 2), z ≠ 0) ∧
      (∀ w : Circle, (u_ext w : ℂ) = (‖(w : ℂ)‖⁻¹ : ℝ) • (w : ℂ)) ∧
      (∀ w : Circle, (u_hole_cw w : ℂ) =
        (‖((1 / 2 : ℝ) : ℂ) * conj (w : ℂ)‖⁻¹ : ℝ) • (((1 / 2 : ℝ) : ℂ) * conj (w : ℂ))) ∧
      u_ext.circleDegree = 1 ∧
      u_hole_cw.circleDegree = -1 ∧
      u_ext.circleDegree ≠ (0 : ℤ) + u_hole_cw.circleDegree ∧
      u_ext.circleDegree = (0 : ℤ) - u_hole_cw.circleDegree := by
  dsimp only
  have hnozero : ∀ z ∈ Metric.closedBall (0 : ℂ) 1 \ Metric.ball (0 : ℂ) (1 / 2), z ≠ 0 :=
    fun z hz h0 ↦ hz.2 (by rw [h0]; exact Metric.mem_ball_self (by norm_num))
  have hext_match : ∀ w : Circle,
      (ContinuousMap.id Circle w : ℂ) = (‖(w : ℂ)‖⁻¹ : ℝ) • (w : ℂ) := fun w ↦ by
    simp [Circle.norm_coe]
  have hcw_match : ∀ w : Circle,
      ((Circle.conjHomeomorph : C(Circle, Circle)) w : ℂ) =
        (‖((1 / 2 : ℝ) : ℂ) * conj (w : ℂ)‖⁻¹ : ℝ) • (((1 / 2 : ℝ) : ℂ) * conj (w : ℂ)) :=
    fun w ↦ by
      have hnorm : ‖((1 / 2 : ℝ) : ℂ) * conj (w : ℂ)‖ = 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
          Complex.norm_conj, Circle.norm_coe, mul_one]
      change (Circle.conjHomeomorph w : ℂ) = _
      rw [Circle.coe_conjHomeomorph_apply, hnorm, Complex.real_smul]; push_cast; ring
  have hdeg_ext : (ContinuousMap.id Circle).circleDegree = 1 := ContinuousMap.circleDegree_id
  have hdeg_cw : (Circle.conjHomeomorph : C(Circle, Circle)).circleDegree = -1 :=
    ContinuousMap.circleDegree_conjHomeomorph
  refine ⟨hnozero, hext_match, hcw_match, hdeg_ext, hdeg_cw, ?_, ?_⟩ <;>
    (rw [hdeg_ext, hdeg_cw]; norm_num)

/-- **Cross-field total index identity**: for a continuous planar 4th-power representation field
`g : ℂ → ℂ` on a perforated unit disk with `N_int` disjoint circular holes, whose boundary
traces match `g_ext ^ 4` and `g_hole k ^ 4` for unit boundary cross fields of degree `1`, the
sum of interior 4th-power indices equals `4 - 4 * N_int` and the sum of interior cross-field
indices equals `1 - N_int`. -/
theorem crossField_total_index_eq_four_sub_four_mul {N_int : ℕ}
    {g : ℂ → ℂ} (hg : Continuous g) {Z Z_int : Finset ℂ}
    (hZ : ∀ z, z ∈ Z ↔ g z = 0) (hZball : ∀ z ∈ Z, ‖z‖ < 1)
    {c : Fin N_int → ℂ} {r : Fin N_int → ℝ} (hr : ∀ k, 0 < r k)
    (hdisj : Pairwise fun j k ↦ Disjoint (Metric.ball (c j) (r j)) (Metric.ball (c k) (r k)))
    (havoid : ∀ k, ∀ z ∈ Metric.sphere (c k) (r k), g z ≠ 0)
    (hZ_int : ∀ z, z ∈ Z_int ↔ z ∈ Z ∧ ∀ k, z ∉ Metric.ball (c k) (r k))
    (g_ext : C(Circle, Circle)) (h_ext : g_ext.circleDegree = 1)
    (hu_ext : ∀ w : Circle, ((g_ext ^ 4) w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w)
    (g_hole : Fin N_int → C(Circle, Circle)) (h_hole : ∀ k, (g_hole k).circleDegree = 1)
    (hu_hole : ∀ (k : Fin N_int) (w : Circle),
      ((g_hole k ^ 4) w : ℂ) =
        (‖g (c k + (r k : ℂ) * (w : ℂ))‖⁻¹ : ℝ) • g (c k + (r k : ℂ) * (w : ℂ))) :
    (∑ z ∈ Z_int, planarVectorFieldIndex hg z) = 4 - 4 * (N_int : ℤ) ∧
      (∑ z ∈ Z_int, (planarVectorFieldIndex hg z : ℝ) / 4) = 1 - (N_int : ℝ) := by
  have hcons := circleDegree_eq_sum_interior_index_add_sum_hole_circleDegree hg hZ hZball hr
    hdisj havoid hZ_int (g_ext ^ 4) hu_ext (fun k ↦ g_hole k ^ 4) hu_hole
  have hext4 : (g_ext ^ 4).circleDegree = 4 := by rw [circleDegree_pow_four, h_ext]; norm_num
  have hhole4 : ∑ k : Fin N_int, (g_hole k ^ 4).circleDegree = 4 * (N_int : ℤ) := by
    simp [h_hole]; ring
  have htot : (∑ z ∈ Z_int, planarVectorFieldIndex hg z) = 4 - 4 * (N_int : ℤ) := by linarith
  refine ⟨htot, ?_⟩
  rw [← Finset.sum_div, ← Int.cast_sum, htot]
  push_cast; ring

end Papers.arxiv_2010_16381

end
