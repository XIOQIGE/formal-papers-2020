module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Felipe Prieto-Martínez, "A solution to
   two old problems by Menger concerning angle spaces", arXiv:2011.12152 (v3),
   https://arxiv.org/abs/2011.12152v3. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.AngleSpace
public import Papers.arxiv_2011_12152.Basic
public import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Section 3 (Part I): Trigons in Axiomatic Angle Spaces

Formalization of Section 3 (, Lemma , and Proposition part
`(a)`) of Prieto-Martínez, *A solution to two old problems by Menger concerning angle spaces*
(`arXiv:2011.12152v3`, `manuscript.tex`), together with reusable Euclidean plane and
Law-of-Cosines/Law-of-Sines utilities:

1. **Angle sum of a trigon**: necessity of `α + β + γ = π` for any trigon admitting
   a Euclidean-compatible metric (`angle_sum_eq_pi_of_isEuclideanCompatible_trigon`), and
   automatic `α + β + γ = π` for collinear triples (`angle_sum_eq_pi_of_collinear`).
2. **Law of Sines and metric uniqueness (`manuscript.tex:296-298`)**: `law_of_sines_trigon`,
   scaling propagation `dist_scale_of_trigon`, and `exists_unique_up_to_scale_metric_trigon` (plus
   existence on arbitrary Euclidean trigons via `exists_conformalEmbedding_trigon_euclideanTwo`).
3. **Law of Cosines sign-typo witness (, `manuscript.tex:153`)**:
   `ec_equation_typo_counterexample` exhibits an equilateral-triangle witness refuting the `+`
   sign typo in , whereas the rest of the paper uses the standard Euclidean Law of
   Cosines.

All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2011_12152

open Metric
open scoped RealInnerProductSpace

/-! ### Reusable Euclidean Plane, Angle-Positivity, and Law-of-Cosines Utilities -/

section Helpers

/-- Construct a point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def e2Pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (![x, y] : Fin 2 → ℝ)

private lemma e2Pt_inner (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪e2Pt x₁ y₁, e2Pt x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  simp [e2Pt, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma e2Pt_norm_sq (x y : ℝ) : ‖e2Pt x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, e2Pt_inner]; ring

/-- Squared Euclidean distance formula between `e2Pt x₁ y₁` and `e2Pt x₂ y₂`. -/
theorem e2Pt_dist_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (e2Pt x₁ y₁) (e2Pt x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  have hsub : e2Pt x₁ y₁ - e2Pt x₂ y₂ = e2Pt (x₁ - x₂) (y₁ - y₂) := by
    ext i; fin_cases i <;> simp [e2Pt]
  rw [dist_eq_norm, hsub, e2Pt_norm_sq]

/-- Euclidean distance formula between `e2Pt x₁ y₁` and `e2Pt x₂ y₂`. -/
theorem e2Pt_dist (x₁ y₁ x₂ y₂ : ℝ) :
    dist (e2Pt x₁ y₁) (e2Pt x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  refine ((Real.sqrt_eq_iff_mul_self_eq (add_nonneg (sq_nonneg _) (sq_nonneg _))
    dist_nonneg).mpr ?_).symm
  rw [← sq, e2Pt_dist_sq]

/-- Distance from `(0, 0)` to `(x, 0)` in `EuclideanSpace ℝ (Fin 2)` for `0 ≤ x`. -/
theorem e2Pt_dist_origin_right (x : ℝ) (hx : 0 ≤ x) :
    dist (e2Pt 0 0) (e2Pt x 0) = x := by
  rw [e2Pt_dist]
  have h : (0 - x) ^ 2 + (0 - 0) ^ 2 = x ^ 2 := by ring
  rw [h, Real.sqrt_sq hx]

/-- Distance from `(0, 0)` to `(r cos θ, r sin θ)` in `EuclideanSpace ℝ (Fin 2)` for `0 ≤ r`. -/
theorem e2Pt_dist_origin_polar (r θ : ℝ) (hr : 0 ≤ r) :
    dist (e2Pt 0 0) (e2Pt (r * Real.cos θ) (r * Real.sin θ)) = r := by
  rw [e2Pt_dist]
  have h : (0 - r * Real.cos θ) ^ 2 + (0 - r * Real.sin θ) ^ 2 =
      r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
  rw [h, Real.sin_sq_add_cos_sq, mul_one, Real.sqrt_sq hr]

/-- Squared distance between `(c, 0)` and `(r cos θ, r sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem e2Pt_dist_polar_sq (c r θ : ℝ) :
    dist (e2Pt c 0) (e2Pt (r * Real.cos θ) (r * Real.sin θ)) ^ 2 =
      c ^ 2 + r ^ 2 - 2 * c * r * Real.cos θ := by
  rw [e2Pt_dist_sq]
  have h1 : (c - r * Real.cos θ) ^ 2 + (0 - r * Real.sin θ) ^ 2 =
      c ^ 2 - 2 * c * r * Real.cos θ + r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
  rw [h1, Real.sin_sq_add_cos_sq]; ring

/-- Comparison angle of a congruent Euclidean triangle agrees with the abstract angle of a
Euclidean-compatible metric `m`. -/
theorem angle_eq_comparisonAngle_of_dist_eq {X : Type*} {S : AngleSpace X}
    {m : MetricSpace X} (h : S.IsEuclideanCompatibleMetric m)
    {u v w : X} (huv : u ≠ v) (huw : u ≠ w)
    {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : dist p q = @dist X m.toDist u v)
    (hpr : dist p r = @dist X m.toDist u w)
    (hqr : dist q r = @dist X m.toDist v w) :
    comparisonAngle p q r = S.angle v u w := by
  have hpos1 : 0 < @dist X m.toDist u v := (@dist_pos X m).mpr huv
  have hpos2 : 0 < @dist X m.toDist u w := (@dist_pos X m).mpr huw
  have hcos_euc := dist_sq_eq_of_comparisonAngle p q r
  rw [hpq, hpr, hqr] at hcos_euc
  have hcos_S := (AngleSpace.isEuclideanCompatibleMetric_iff.mp h) huv.symm huw.symm
  have hcos_eq : Real.cos (comparisonAngle p q r) = Real.cos (S.angle v u w) := by
    have hmul : (2 * @dist X m.toDist u v * @dist X m.toDist u w) *
        (Real.cos (comparisonAngle p q r) - Real.cos (S.angle v u w)) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by positivity))
  exact Real.injOn_cos (comparisonAngle_mem_Icc p q r)
    ⟨S.isAngleFunction.nonneg huv.symm huw.symm, S.isAngleFunction.le_pi huv.symm huw.symm⟩
    hcos_eq

/-- Trigonometric Law of Cosines for sines when `α + β + γ = π`. -/
theorem sin_sq_law_of_cosines_of_sum_pi {α β γ : ℝ} (hsum : α + β + γ = Real.pi) :
    Real.sin α ^ 2 =
      Real.sin β ^ 2 + Real.sin γ ^ 2 - 2 * Real.sin β * Real.sin γ * Real.cos α := by
  have hα : α = Real.pi - (β + γ) := by linarith
  rw [hα, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_add, Real.cos_add]
  have h1 : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
  have h2 : Real.sin γ ^ 2 + Real.cos γ ^ 2 = 1 := Real.sin_sq_add_cos_sq γ
  nlinarith [sq_nonneg (Real.sin β * Real.sin γ), sq_nonneg (Real.cos β * Real.cos γ)]

private lemma law_of_cosines_of_sin_mul {α β γ R x y z : ℝ}
    (hsum : α + β + γ = Real.pi)
    (hx : x = R * Real.sin α) (hy : y = R * Real.sin β) (hz : z = R * Real.sin γ) :
    x ^ 2 = y ^ 2 + z ^ 2 - 2 * y * z * Real.cos α := by
  rw [hx, hy, hz]
  have htrig := sin_sq_law_of_cosines_of_sum_pi hsum
  calc (R * Real.sin α) ^ 2 = R ^ 2 * Real.sin α ^ 2 := by ring
    _ = R ^ 2 * (Real.sin β ^ 2 + Real.sin γ ^ 2 -
          2 * Real.sin β * Real.sin γ * Real.cos α) := by rw [htrig]
    _ = (R * Real.sin β) ^ 2 + (R * Real.sin γ) ^ 2 -
          2 * (R * Real.sin β) * (R * Real.sin γ) * Real.cos α := by ring

/-- Law of Cosines at all three vertices of a Euclidean angle-space triangle given a Law of Sines
proportionality constant `R`. -/
theorem law_of_cosines_triple_of_sin_ratios {X : Type*} {S : AngleSpace X}
    (heuc : S.IsEuclidean) {u v w : X} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (R duv dvw duw : ℝ)
    (hr_u : dvw = R * Real.sin (S.angle v u w))
    (hr_v : duw = R * Real.sin (S.angle u v w))
    (hr_w : duv = R * Real.sin (S.angle u w v)) :
    (dvw ^ 2 = duv ^ 2 + duw ^ 2 - 2 * duv * duw * Real.cos (S.angle v u w)) ∧
    (duw ^ 2 = duv ^ 2 + dvw ^ 2 - 2 * duv * dvw * Real.cos (S.angle u v w)) ∧
    (duv ^ 2 = duw ^ 2 + dvw ^ 2 - 2 * duw * dvw * Real.cos (S.angle u w v)) := by
  have hf := S.isAngleFunction
  have hsum : S.angle v u w + S.angle u v w + S.angle u w v = Real.pi := by
    have h1 := (AngleSpace.isEuclidean_iff.mp heuc) u v w huv hvw huw
    rw [hf.comm huw.symm huv.symm, hf.comm hvw huw] at h1; linarith
  exact ⟨by have h := law_of_cosines_of_sin_mul hsum hr_u hr_v hr_w; linarith,
    by have h := law_of_cosines_of_sin_mul (by linarith) hr_v hr_u hr_w; linarith,
    by have h := law_of_cosines_of_sin_mul (by linarith) hr_w hr_v hr_u; linarith⟩

private lemma mem_three_of_card_eq_three {X : Type*} [Fintype X] (hcard : Fintype.card X = 3)
    {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (x : X) :
    x = a ∨ x = b ∨ x = c := by
  classical
  by_contra h
  push Not at h
  obtain ⟨hxa, hxb, hxc⟩ := h
  have hsub : ({x, a, b, c} : Finset X).card ≤ Fintype.card X := Finset.card_le_univ _
  have hcard4 : ({x, a, b, c} : Finset X).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [hxa, hxb, hxc, hab, hac, hbc]
  omega

/-- The triangle inequality `x ≤ y + z` follows from the Law of Cosines when `0 ≤ θ < π`. -/
theorem triangle_ineq_of_law_of_cosines {x y z θ : ℝ}
    (hx0 : 0 ≤ x) (hy : 0 < y) (hz : 0 < z) (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi)
    (hcos : x ^ 2 = y ^ 2 + z ^ 2 - 2 * y * z * Real.cos θ) :
    x ≤ y + z := by
  have hcos_gt : -1 < Real.cos θ := by
    refine (Real.neg_one_le_cos θ).lt_of_ne' fun heq ↦ ?_
    have hpi : θ = Real.pi :=
      Real.injOn_cos ⟨hθ0, hθpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ (heq.trans Real.cos_pi.symm)
    linarith
  have hsq : x ^ 2 ≤ (y + z) ^ 2 := by nlinarith [mul_pos hy hz]
  nlinarith

/-- Strict positivity of `Real.sin (S.angle u v w)` for a non-collinear triple. -/
theorem sin_angle_pos_of_not_collinear {X : Type*} {S : AngleSpace X}
    {u v w : X} (huv : u ≠ v) (hwv : w ≠ v) (huw : u ≠ w) (hncol : ¬ S.Collinear u v w) :
    0 < Real.sin (S.angle u v w) :=
  S.isAngleFunction.sin_pos_of_not_collinear huv hwv huw
    (fun hc ↦ hncol ((S.collinear_def u v w).mpr hc))

/-- Strict upper bound `S.angle u v w < π` for a non-collinear triple. -/
theorem angle_lt_pi_of_not_collinear {X : Type*} {S : AngleSpace X}
    {u v w : X} (huv : u ≠ v) (hwv : w ≠ v) (hncol : ¬ S.Collinear u v w) :
    S.angle u v w < Real.pi := by
  refine (S.isAngleFunction.le_pi huv hwv).lt_of_ne fun hpi ↦ hncol ?_
  rw [AngleSpace.collinear_iff]
  exact Or.inr (Or.inl ((S.isAngleFunction.eq_pi_iff huv hwv).mp hpi))

/-- Triangle inequality on all ordered permutations of a non-collinear triple `{u, v, w}` given
positive symmetric edge lengths satisfying the three Laws of Cosines. -/
theorem triangle_ineq_on_triple {X : Type*} {S : AngleSpace X} (f : X → X → ℝ)
    (hf_symm : ∀ x y, f x y = f y x)
    {u v w : X} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hnd : ¬ S.Collinear u v w)
    (hfuw : 0 < f u w) (hfuv : 0 < f u v) (hfvw : 0 < f v w)
    (hcos_u : f v w ^ 2 = f u v ^ 2 + f u w ^ 2 -
      2 * f u v * f u w * Real.cos (S.angle v u w))
    (hcos_v : f u w ^ 2 = f u v ^ 2 + f v w ^ 2 -
      2 * f u v * f v w * Real.cos (S.angle u v w))
    (hcos_w : f u v ^ 2 = f u w ^ 2 + f v w ^ 2 -
      2 * f u w * f v w * Real.cos (S.angle u w v))
    {x y z : X} (hx : x = u ∨ x = v ∨ x = w) (hy : y = u ∨ y = v ∨ y = w)
    (hz : z = u ∨ z = v ∨ z = w) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    f x z ≤ f x y + f y z := by
  have hf := S.isAngleFunction
  have hlt_u := angle_lt_pi_of_not_collinear huv.symm huw.symm (fun h ↦ hnd h.perm_213)
  have hlt_v := angle_lt_pi_of_not_collinear huv hvw.symm hnd
  have hlt_w := angle_lt_pi_of_not_collinear huw hvw (fun h ↦ hnd h.perm_132)
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rcases hz with hz | hz | hz <;>
    simp only [hx, hy, hz] at hxy hyz hxz ⊢ <;>
    first
    | exact absurd rfl hxy
    | exact absurd rfl hyz
    | exact absurd rfl hxz
    | exact triangle_ineq_of_law_of_cosines hfuw.le hfuv hfvw
        (hf.nonneg huv hvw.symm) hlt_v hcos_v
    | (rw [hf_symm w u, hf_symm w v, hf_symm v u, add_comm]
       exact triangle_ineq_of_law_of_cosines hfuw.le hfuv hfvw
         (hf.nonneg huv hvw.symm) hlt_v hcos_v)
    | (rw [hf_symm w v]
       exact triangle_ineq_of_law_of_cosines hfuv.le hfuw hfvw (hf.nonneg huw hvw) hlt_w hcos_w)
    | (rw [hf_symm v u, hf_symm w u, add_comm]
       exact triangle_ineq_of_law_of_cosines hfuv.le hfuw hfvw (hf.nonneg huw hvw) hlt_w hcos_w)
    | (rw [hf_symm v u]
       exact triangle_ineq_of_law_of_cosines hfvw.le hfuv hfuw
         (hf.nonneg huv.symm huw.symm) hlt_u hcos_u)
    | (rw [hf_symm w v, hf_symm w u, add_comm]
       exact triangle_ineq_of_law_of_cosines hfvw.le hfuv hfuw
         (hf.nonneg huv.symm huw.symm) hlt_u hcos_u)

/-- Euclidean Law of Cosines on all ordered permutations of `{u, v, w}` given symmetric edge
lengths satisfying the three vertex Laws of Cosines. -/
theorem euclidean_compat_on_triple {X : Type*} {S : AngleSpace X} (f : X → X → ℝ)
    (hf_symm : ∀ x y, f x y = f y x)
    {u v w : X} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hcos_u : f v w ^ 2 = f u v ^ 2 + f u w ^ 2 -
      2 * f u v * f u w * Real.cos (S.angle v u w))
    (hcos_v : f u w ^ 2 = f u v ^ 2 + f v w ^ 2 -
      2 * f u v * f v w * Real.cos (S.angle u v w))
    (hcos_w : f u v ^ 2 = f u w ^ 2 + f v w ^ 2 -
      2 * f u w * f v w * Real.cos (S.angle u w v))
    {x y z : X} (hx : x = u ∨ x = v ∨ x = w) (hy : y = u ∨ y = v ∨ y = w)
    (hz : z = u ∨ z = v ∨ z = w) (hxy : x ≠ y) (hzy : z ≠ y) (hxz : x ≠ z) :
    f x z ^ 2 = f y x ^ 2 + f y z ^ 2 - 2 * f y x * f y z * Real.cos (S.angle x y z) := by
  have hf := S.isAngleFunction
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rcases hz with hz | hz | hz <;>
    simp only [hx, hy, hz] at hxy hzy hxz ⊢ <;>
    first
    | exact absurd rfl hxy
    | exact absurd rfl hzy
    | exact absurd rfl hxz
    | (rw [hf_symm v u]; linear_combination hcos_v)
    | (rw [hf_symm w u, hf_symm v u, hf.comm hvw.symm huv]; linear_combination hcos_v)
    | (rw [hf_symm w u, hf_symm w v]; linear_combination hcos_w)
    | (rw [hf_symm v u, hf_symm w v, hf_symm w u, hf.comm hvw huw]; linear_combination hcos_w)
    | linear_combination hcos_u
    | (rw [hf_symm w v, hf.comm huw.symm huv.symm]; linear_combination hcos_u)

end Helpers

/-! ### Section 3: Trigons (, Proposition `(a)`) -/

section Trigons

/-- **Angle Sum of a Realizable Trigon** (, `manuscript.tex:284-295`): if an
axiomatic angle space `S` admits a Euclidean-compatible metric `m`, then the interior angles of
every trigon `{a, b, c}` sum to `π`. -/
theorem angle_sum_eq_pi_of_isEuclideanCompatible_trigon {X : Type*}
    {S : Metric.AngleSpace X} {m : MetricSpace X} (h : S.IsEuclideanCompatibleMetric m)
    {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    S.angle b a c + S.angle a b c + S.angle a c b = Real.pi := by
  let dab : ℝ := @dist X m.toDist a b
  let dac : ℝ := @dist X m.toDist a c
  let dbc : ℝ := @dist X m.toDist b c
  let α : ℝ := S.angle b a c
  have hdab_pos : 0 < dab := (@dist_pos X m).mpr hab
  have hdac_pos : 0 < dac := (@dist_pos X m).mpr hac
  let p₀ : EuclideanSpace ℝ (Fin 2) := e2Pt 0 0
  let p₁ : EuclideanSpace ℝ (Fin 2) := e2Pt dab 0
  let p₂ : EuclideanSpace ℝ (Fin 2) := e2Pt (dac * Real.cos α) (dac * Real.sin α)
  have hp01 : dist p₀ p₁ = dab := e2Pt_dist_origin_right dab hdab_pos.le
  have hp02 : dist p₀ p₂ = dac := e2Pt_dist_origin_polar dac α hdac_pos.le
  have hp12 : dist p₁ p₂ = dbc := by
    have hsq1 : dist p₁ p₂ ^ 2 = dbc ^ 2 := by
      rw [e2Pt_dist_polar_sq dab dac α]
      exact ((AngleSpace.isEuclideanCompatibleMetric_iff.mp h) hab.symm hac.symm).symm
    exact (sq_eq_sq₀ dist_nonneg (@dist_nonneg X m.toPseudoMetricSpace b c)).mp hsq1
  have hang_a : comparisonAngle p₀ p₁ p₂ = S.angle b a c :=
    angle_eq_comparisonAngle_of_dist_eq h hab hac hp01 hp02 hp12
  have hang_b : comparisonAngle p₁ p₀ p₂ = S.angle a b c :=
    angle_eq_comparisonAngle_of_dist_eq h hab.symm hbc
      (by rw [dist_comm p₁ p₀, hp01]; exact @dist_comm X m.toPseudoMetricSpace a b) hp12 hp02
  have hang_c : comparisonAngle p₂ p₀ p₁ = S.angle a c b :=
    angle_eq_comparisonAngle_of_dist_eq h hac.symm hbc.symm
      (by rw [dist_comm p₂ p₀, hp02]; exact @dist_comm X m.toPseudoMetricSpace a c)
      (by rw [dist_comm p₂ p₁, hp12]; exact @dist_comm X m.toPseudoMetricSpace b c) hp01
  have hsum := (AngleSpace.isEuclidean_iff.mp
    (isEuclidean_ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))))
    p₀ p₁ p₂ (dist_pos.mp (by rw [hp01]; exact hdab_pos))
    (dist_pos.mp (by rw [hp12]; exact (@dist_pos X m).mpr hbc))
    (dist_pos.mp (by rw [hp02]; exact hdac_pos))
  simp only [AngleSpace.ofInnerProductSpace_angle] at hsum
  rw [comparisonAngle_comm p₂ p₁ p₀, comparisonAngle_comm p₀ p₂ p₁,
    hang_a, hang_b, hang_c] at hsum
  linarith

/-- For any collinear triple `{a, b, c}` in any axiomatic angle space `S`, one interior angle
equals `π` and the other two equal `0`, so their sum is `π`. -/
theorem angle_sum_eq_pi_of_collinear {X : Type*} (S : Metric.AngleSpace X) {a b c : X}
    (hcol : S.Collinear a b c) :
    S.angle a b c + S.angle b c a + S.angle c a b = Real.pi := by
  obtain ⟨hab, hbc, hac⟩ := hcol.pairwise_ne
  have hf := S.isAngleFunction
  rcases S.collinear_iff.mp hcol with hbac | habc | hacb
  · have ha : S.angle c a b = Real.pi :=
      (hf.eq_pi_iff hac.symm hab.symm).mpr (IsPseudometricBetweenness.symm hbac)
    have hb : S.angle a b c = 0 := (hf.eq_zero_iff hab hbc.symm).mpr (Or.inr (Or.inl hbac))
    have hc : S.angle b c a = 0 :=
      (hf.eq_zero_iff hbc hac).mpr (Or.inr (Or.inr (IsPseudometricBetweenness.symm hbac)))
    linarith
  · have hb : S.angle a b c = Real.pi := (hf.eq_pi_iff hab hbc.symm).mpr habc
    have hc : S.angle b c a = 0 :=
      (hf.eq_zero_iff hbc hac).mpr (Or.inr (Or.inl (IsPseudometricBetweenness.symm habc)))
    have ha : S.angle c a b = 0 := (hf.eq_zero_iff hac.symm hab.symm).mpr (Or.inr (Or.inr habc))
    linarith
  · have hc : S.angle b c a = Real.pi :=
      (hf.eq_pi_iff hbc hac).mpr (IsPseudometricBetweenness.symm hacb)
    have ha : S.angle c a b = 0 := (hf.eq_zero_iff hac.symm hab.symm).mpr (Or.inr (Or.inl hacb))
    have hb : S.angle a b c = 0 :=
      (hf.eq_zero_iff hab hbc.symm).mpr (Or.inr (Or.inr (IsPseudometricBetweenness.symm hacb)))
    linarith

/-- **Law of Sines for Euclidean Angle Spaces** (, `manuscript.tex:296-298`):
in any non-degenerate trigon `{a, b, c}` endowed with a Euclidean-compatible metric `m`, the ratios
of opposite side lengths to sines of interior angles coincide. -/
theorem law_of_sines_trigon {X : Type*} {S : Metric.AngleSpace X} {m : MetricSpace X}
    (h : S.IsEuclideanCompatibleMetric m) {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hncol : ¬ S.Collinear a b c) :
    @dist X m.toDist b c / Real.sin (S.angle c a b) =
        @dist X m.toDist a c / Real.sin (S.angle a b c) ∧
      @dist X m.toDist a c / Real.sin (S.angle a b c) =
        @dist X m.toDist a b / Real.sin (S.angle b c a) := by
  let dab : ℝ := @dist X m.toDist a b
  let dac : ℝ := @dist X m.toDist a c
  let dbc : ℝ := @dist X m.toDist b c
  let α : ℝ := S.angle c a b
  let β : ℝ := S.angle a b c
  let γ : ℝ := S.angle b c a
  have hdab : 0 < dab := (@dist_pos X m).mpr hab
  have hdac : 0 < dac := (@dist_pos X m).mpr hac
  have hdbc : 0 < dbc := (@dist_pos X m).mpr hbc
  have hsinα : 0 < Real.sin α :=
    sin_angle_pos_of_not_collinear hac.symm hab.symm hbc.symm (fun hc ↦ hncol hc.perm_231)
  have hsinβ : 0 < Real.sin β := sin_angle_pos_of_not_collinear hab hbc.symm hac hncol
  have hsinγ : 0 < Real.sin γ :=
    sin_angle_pos_of_not_collinear hbc hac hab.symm (fun hc ↦ hncol hc.perm_312)
  have hm := AngleSpace.isEuclideanCompatibleMetric_iff.mp h
  have hcosα : dbc ^ 2 = dab ^ 2 + dac ^ 2 - 2 * dab * dac * Real.cos α := by
    have h1 := hm hac.symm hab.symm; rw [@dist_comm X m.toPseudoMetricSpace c b] at h1; linarith
  have hcosβ : dac ^ 2 = dab ^ 2 + dbc ^ 2 - 2 * dab * dbc * Real.cos β := by
    have h1 := hm hab hbc.symm; rw [@dist_comm X m.toPseudoMetricSpace b a] at h1; linarith
  have hcosγ : dab ^ 2 = dac ^ 2 + dbc ^ 2 - 2 * dac * dbc * Real.cos γ := by
    have h1 := hm hbc hac
    rw [@dist_comm X m.toPseudoMetricSpace b a, @dist_comm X m.toPseudoMetricSpace c b,
      @dist_comm X m.toPseudoMetricSpace c a] at h1
    linarith
  let H : ℝ := 2 * dab ^ 2 * dbc ^ 2 + 2 * dbc ^ 2 * dac ^ 2 + 2 * dac ^ 2 * dab ^ 2 -
    dab ^ 4 - dbc ^ 4 - dac ^ 4
  have hsqα : (2 * dab * dac * Real.sin α) ^ 2 = H := by
    have hsc : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
    have hc : 2 * dab * dac * Real.cos α = dab ^ 2 + dac ^ 2 - dbc ^ 2 := by linarith
    calc (2 * dab * dac * Real.sin α) ^ 2 = 4 * dab ^ 2 * dac ^ 2 * Real.sin α ^ 2 := by ring
      _ = 4 * dab ^ 2 * dac ^ 2 - (2 * dab * dac * Real.cos α) ^ 2 := by rw [hsc]; ring
      _ = H := by rw [hc]; dsimp [H]; ring
  have hsqβ : (2 * dab * dbc * Real.sin β) ^ 2 = H := by
    have hsc : Real.sin β ^ 2 = 1 - Real.cos β ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
    have hc : 2 * dab * dbc * Real.cos β = dab ^ 2 + dbc ^ 2 - dac ^ 2 := by linarith
    calc (2 * dab * dbc * Real.sin β) ^ 2 = 4 * dab ^ 2 * dbc ^ 2 * Real.sin β ^ 2 := by ring
      _ = 4 * dab ^ 2 * dbc ^ 2 - (2 * dab * dbc * Real.cos β) ^ 2 := by rw [hsc]; ring
      _ = H := by rw [hc]; dsimp [H]; ring
  have hsqγ : (2 * dac * dbc * Real.sin γ) ^ 2 = H := by
    have hsc : Real.sin γ ^ 2 = 1 - Real.cos γ ^ 2 := by linarith [Real.sin_sq_add_cos_sq γ]
    have hc : 2 * dac * dbc * Real.cos γ = dac ^ 2 + dbc ^ 2 - dab ^ 2 := by linarith
    calc (2 * dac * dbc * Real.sin γ) ^ 2 = 4 * dac ^ 2 * dbc ^ 2 * Real.sin γ ^ 2 := by ring
      _ = 4 * dac ^ 2 * dbc ^ 2 - (2 * dac * dbc * Real.cos γ) ^ 2 := by rw [hsc]; ring
      _ = H := by rw [hc]; dsimp [H]; ring
  have heq1 : 2 * dab * dac * Real.sin α = 2 * dab * dbc * Real.sin β :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp (hsqα.trans hsqβ.symm)
  have heq2 : 2 * dab * dbc * Real.sin β = 2 * dac * dbc * Real.sin γ :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp (hsqβ.trans hsqγ.symm)
  refine ⟨?_, ?_⟩
  · rw [div_eq_div_iff hsinα.ne' hsinβ.ne']
    have hmul : (2 * dab) * (dbc * Real.sin β - dac * Real.sin α) = 0 := by linear_combination -heq1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by positivity))
  · rw [div_eq_div_iff hsinβ.ne' hsinγ.ne']
    have hmul : (2 * dbc) * (dac * Real.sin γ - dab * Real.sin β) = 0 := by linear_combination -heq2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by positivity))

/-- Proportionality across a non-collinear triangle `{u, v, w}`: if two Euclidean-compatible
metrics `m₁, m₂` satisfy `dist₂ v w = k * dist₁ v w`, then the same factor `k` scales `u w` and
`u v`. -/
theorem dist_scale_of_trigon {X : Type*} {S : AngleSpace X}
    {m₁ m₂ : MetricSpace X} (hm₁ : S.IsEuclideanCompatibleMetric m₁)
    (hm₂ : S.IsEuclideanCompatibleMetric m₂)
    {u v w : X} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hncol : ¬ S.Collinear u v w) {k : ℝ}
    (hk_vw : @dist X m₂.toDist v w = k * @dist X m₁.toDist v w) :
    @dist X m₂.toDist u w = k * @dist X m₁.toDist u w ∧
    @dist X m₂.toDist u v = k * @dist X m₁.toDist u v := by
  have hsin_v := sin_angle_pos_of_not_collinear huv hvw.symm huw hncol
  have hsin_w := sin_angle_pos_of_not_collinear hvw huw huv.symm (fun hc ↦ hncol hc.perm_312)
  obtain ⟨hs₁_a, hs₁_b⟩ := law_of_sines_trigon hm₁ huv hvw huw hncol
  obtain ⟨hs₂_a, hs₂_b⟩ := law_of_sines_trigon hm₂ huv hvw huw hncol
  refine ⟨?_, ?_⟩
  · have h1 : @dist X m₂.toDist u w / Real.sin (S.angle u v w) =
        k * (@dist X m₁.toDist u w / Real.sin (S.angle u v w)) := by
      rw [← hs₂_a, ← hs₁_a, hk_vw]; ring
    have hmul : (@dist X m₂.toDist u w - k * @dist X m₁.toDist u w) /
        Real.sin (S.angle u v w) = 0 := by rw [sub_div, h1]; ring
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hmul).resolve_right hsin_v.ne')
  · have h1 : @dist X m₂.toDist u v / Real.sin (S.angle v w u) =
        k * (@dist X m₁.toDist u v / Real.sin (S.angle v w u)) := by
      rw [← hs₂_b, ← hs₁_b, ← hs₂_a, ← hs₁_a, hk_vw]; ring
    have hmul : (@dist X m₂.toDist u v - k * @dist X m₁.toDist u v) /
        Real.sin (S.angle v w u) = 0 := by rw [sub_div, h1]; ring
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hmul).resolve_right hsin_w.ne')

private noncomputable def trigonNondegEmbed {X : Type*} (S : Metric.AngleSpace X) (a b c : X) :
    X → EuclideanSpace ℝ (Fin 2) := by
  classical
  let α : ℝ := S.angle c a b
  let β : ℝ := S.angle a b c
  let γ : ℝ := S.angle b c a
  exact fun x ↦
    if x = a then e2Pt 0 0
    else if x = b then e2Pt (Real.sin γ) 0
    else e2Pt (Real.sin β * Real.cos α) (Real.sin β * Real.sin α)

private lemma trigonNondegEmbed_properties {X : Type*} [Fintype X]
    (hcard : Fintype.card X = 3) (S : Metric.AngleSpace X) (heuc : S.IsEuclidean)
    {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hncol : ¬ S.Collinear a b c) :
    (∃ m : MetricSpace X, S.IsEuclideanCompatibleMetric m) ∧
      S.IsConformalEmbedding
        (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2)))
        (trigonNondegEmbed S a b c) := by
  classical
  let α : ℝ := S.angle c a b
  let β : ℝ := S.angle a b c
  let γ : ℝ := S.angle b c a
  let f := trigonNondegEmbed S a b c
  let p₀ : EuclideanSpace ℝ (Fin 2) := e2Pt 0 0
  let p₁ : EuclideanSpace ℝ (Fin 2) := e2Pt (Real.sin γ) 0
  let p₂ : EuclideanSpace ℝ (Fin 2) :=
    e2Pt (Real.sin β * Real.cos α) (Real.sin β * Real.sin α)
  have hfa : f a = p₀ := by simp [f, trigonNondegEmbed, p₀]
  have hfb : f b = p₁ := by simp [f, trigonNondegEmbed, hab.symm, p₁, γ]
  have hfc : f c = p₂ := by simp [f, trigonNondegEmbed, hac.symm, hbc.symm, p₂, α, β]
  have hsum : α + β + γ = Real.pi := by
    have h1 := (AngleSpace.isEuclidean_iff.mp heuc) c a b hac.symm hab hbc.symm
    dsimp only [α, β, γ]; linarith
  have hf := S.isAngleFunction
  have hsinα : 0 < Real.sin α :=
    sin_angle_pos_of_not_collinear hac.symm hab.symm hbc.symm (fun hc ↦ hncol hc.perm_231)
  have hsinβ : 0 < Real.sin β := sin_angle_pos_of_not_collinear hab hbc.symm hac hncol
  have hsinγ : 0 < Real.sin γ :=
    sin_angle_pos_of_not_collinear hbc hac hab.symm (fun hc ↦ hncol hc.perm_312)
  have hp01 : dist p₀ p₁ = Real.sin γ := e2Pt_dist_origin_right (Real.sin γ) hsinγ.le
  have hp02 : dist p₀ p₂ = Real.sin β := e2Pt_dist_origin_polar (Real.sin β) α hsinβ.le
  have hp12 : dist p₁ p₂ = Real.sin α := by
    have hsq : dist p₁ p₂ ^ 2 = Real.sin α ^ 2 := by
      rw [e2Pt_dist_polar_sq (Real.sin γ) (Real.sin β) α]
      linarith [sin_sq_law_of_cosines_of_sum_pi hsum]
    exact (sq_eq_sq₀ dist_nonneg hsinα.le).mp hsq
  have hp01_ne : p₀ ≠ p₁ := dist_pos.mp (by rw [hp01]; exact hsinγ)
  have hp02_ne : p₀ ≠ p₂ := dist_pos.mp (by rw [hp02]; exact hsinβ)
  have hp12_ne : p₁ ≠ p₂ := dist_pos.mp (by rw [hp12]; exact hsinα)
  have hinj : Function.Injective f := by
    intro x y hxy
    rcases mem_three_of_card_eq_three hcard hab hbc hac x with rfl | rfl | rfl <;>
      rcases mem_three_of_card_eq_three hcard hab hbc hac y with rfl | rfl | rfl <;>
      first
      | rfl
      | exact absurd (hfa.symm.trans (hxy.trans hfb)) hp01_ne
      | exact absurd (hfb.symm.trans (hxy.trans hfa)) hp01_ne.symm
      | exact absurd (hfa.symm.trans (hxy.trans hfc)) hp02_ne
      | exact absurd (hfc.symm.trans (hxy.trans hfa)) hp02_ne.symm
      | exact absurd (hfb.symm.trans (hxy.trans hfc)) hp12_ne
      | exact absurd (hfc.symm.trans (hxy.trans hfb)) hp12_ne.symm
  let m : MetricSpace X := MetricSpace.induced f hinj inferInstance
  have hcomp : S.IsEuclideanCompatibleMetric m := by
    rw [AngleSpace.isEuclideanCompatibleMetric_iff]
    intro u v w huv hwv
    change dist (f u) (f w) ^ 2 = dist (f v) (f u) ^ 2 + dist (f v) (f w) ^ 2 -
      2 * dist (f v) (f u) * dist (f v) (f w) * Real.cos (S.angle u v w)
    by_cases huw : u = w
    · subst huw; rw [(hf.eq_zero_iff huv huv).mpr (Or.inl rfl), Real.cos_zero, dist_self]; ring
    · have hcos_a : dist (f b) (f c) ^ 2 = dist (f a) (f b) ^ 2 + dist (f a) (f c) ^ 2 -
          2 * dist (f a) (f b) * dist (f a) (f c) * Real.cos (S.angle b a c) := by
        rw [hfa, hfb, hfc, hp01, hp02, hp12, hf.comm hab.symm hac.symm]
        exact sin_sq_law_of_cosines_of_sum_pi (by linarith : α + γ + β = Real.pi)
      have hcos_b : dist (f a) (f c) ^ 2 = dist (f a) (f b) ^ 2 + dist (f b) (f c) ^ 2 -
          2 * dist (f a) (f b) * dist (f b) (f c) * Real.cos (S.angle a b c) := by
        rw [hfa, hfb, hfc, hp01, hp02, hp12]
        exact sin_sq_law_of_cosines_of_sum_pi (by linarith : β + γ + α = Real.pi)
      have hcos_c : dist (f a) (f b) ^ 2 = dist (f a) (f c) ^ 2 + dist (f b) (f c) ^ 2 -
          2 * dist (f a) (f c) * dist (f b) (f c) * Real.cos (S.angle a c b) := by
        rw [hfa, hfb, hfc, hp01, hp02, hp12, hf.comm hac hbc]
        exact sin_sq_law_of_cosines_of_sum_pi (by linarith : γ + β + α = Real.pi)
      exact euclidean_compat_on_triple (fun x y ↦ dist (f x) (f y))
        (fun x y ↦ dist_comm (f x) (f y)) hab hbc hac hcos_a hcos_b hcos_c
        (mem_three_of_card_eq_three hcard hab hbc hac u)
        (mem_three_of_card_eq_three hcard hab hbc hac v)
        (mem_three_of_card_eq_three hcard hab hbc hac w) huv hwv huw
  refine ⟨⟨m, hcomp⟩, ?_⟩
  rw [AngleSpace.isConformalEmbedding_iff]
  have hang_eq : ∀ u v w : X, u ≠ v → w ≠ v →
      (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))).angle (f u) (f v) (f w) =
        S.angle u v w := by
    intro u v w huv hwv
    rw [AngleSpace.ofInnerProductSpace_angle]
    by_cases huw : u = w
    · subst huw
      rw [comparisonAngle_self (hinj.ne huv), (hf.eq_zero_iff huv huv).mpr (Or.inl rfl)]
    · exact angle_eq_comparisonAngle_of_dist_eq (u := v) (v := u) (w := w) (m := m)
        hcomp huv.symm hwv.symm rfl rfl rfl
  refine ⟨hinj, ?_, hang_eq⟩
  intro u v w
  by_cases huv : u = v
  · subst huv; simp [IsPseudometricBetweenness.not_rel_self_left]
  by_cases hvw : v = w
  · subst hvw; simp [IsPseudometricBetweenness.not_rel_self_right]
  by_cases huw : u = w
  · subst huw; simp [IsPseudometricBetweenness.not_rel_self_outer]
  have hf_ang := (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))).isAngleFunction
  rw [← hf.eq_pi_iff huv (Ne.symm hvw), ← hang_eq u v w huv (Ne.symm hvw),
    hf_ang.eq_pi_iff (hinj.ne huv) (hinj.ne (Ne.symm hvw)),
    AngleSpace.ofInnerProductSpace_between]

/-- **Existence and Uniqueness up to Scale of a Compatible Metric on a Non-Trivial Euclidean
Trigon** (Proposition part `(a)`, `manuscript.tex:614`): on a 3-element non-trivial Euclidean
angle space `S`, there exists a Euclidean-compatible metric `m`, and any two such metrics differ
by a positive constant factor. -/
theorem exists_unique_up_to_scale_metric_trigon {X : Type*} [Fintype X]
    (hcard : Fintype.card X = 3) (S : Metric.AngleSpace X) (heuc : S.IsEuclidean)
    (hnontriv : S.IsNonTrivial) :
    (∃ m : MetricSpace X, S.IsEuclideanCompatibleMetric m) ∧
      ∀ m₁ m₂ : MetricSpace X,
        S.IsEuclideanCompatibleMetric m₁ → S.IsEuclideanCompatibleMetric m₂ →
          ∃ c : ℝ, 0 < c ∧ ∀ x y : X, @dist X m₂.toDist x y = c * @dist X m₁.toDist x y := by
  obtain ⟨a, b, c, hab, hbc, hac, hncol⟩ := AngleSpace.isNonTrivial_def S |>.mp hnontriv
  obtain ⟨hex, _⟩ := trigonNondegEmbed_properties hcard S heuc hab hbc hac hncol
  refine ⟨hex, ?_⟩
  intro m₁ m₂ hm₁ hm₂
  let k : ℝ := @dist X m₂.toDist b c / @dist X m₁.toDist b c
  have hbc₁ : 0 < @dist X m₁.toDist b c := (@dist_pos X m₁).mpr hbc
  have hbc₂ : 0 < @dist X m₂.toDist b c := (@dist_pos X m₂).mpr hbc
  refine ⟨k, div_pos hbc₂ hbc₁, ?_⟩
  have hk_bc : @dist X m₂.toDist b c = k * @dist X m₁.toDist b c := by
    dsimp only [k]; rw [div_mul_cancel₀ _ hbc₁.ne']
  obtain ⟨hk_ac, hk_ab⟩ := dist_scale_of_trigon hm₁ hm₂ hab hbc hac hncol hk_bc
  intro x y
  rcases mem_three_of_card_eq_three hcard hab hbc hac x with rfl | rfl | rfl <;>
    rcases mem_three_of_card_eq_three hcard hab hbc hac y with rfl | rfl | rfl <;>
    first
    | simp [@dist_self X m₁.toPseudoMetricSpace]
    | exact hk_ab
    | exact hk_ac
    | exact hk_bc
    | rwa [@dist_comm X m₂.toPseudoMetricSpace, @dist_comm X m₁.toPseudoMetricSpace]

private noncomputable def trigonCollinearEmbed {X : Type*} (u v : X) :
    X → EuclideanSpace ℝ (Fin 2) := by
  classical
  exact fun x ↦ if x = u then e2Pt 0 0 else if x = v then e2Pt 1 0 else e2Pt 2 0

private lemma exists_conformalEmbedding_collinear_trigon {X : Type*} [Fintype X]
    (hcard : Fintype.card X = 3) (S : Metric.AngleSpace X)
    {u v w : X} (huvw : S.between u v w) :
    ∃ f : X → EuclideanSpace ℝ (Fin 2),
      S.IsConformalEmbedding
        (Metric.AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))) f := by
  classical
  obtain ⟨huv, hvw, huw⟩ := IsPseudometricBetweenness.ne_of_rel huvw
  let f := trigonCollinearEmbed u v
  have hfu : f u = e2Pt 0 0 := by simp [f, trigonCollinearEmbed]
  have hfv : f v = e2Pt 1 0 := by simp [f, trigonCollinearEmbed, huv.symm]
  have hfw : f w = e2Pt 2 0 := by simp [f, trigonCollinearEmbed, huw.symm, hvw.symm]
  have hd01 : dist (e2Pt 0 0) (e2Pt 1 0) = 1 := e2Pt_dist_origin_right 1 zero_le_one
  have hd02 : dist (e2Pt 0 0) (e2Pt 2 0) = 2 := e2Pt_dist_origin_right 2 zero_le_two
  have hd12 : dist (e2Pt 1 0) (e2Pt 2 0) = 1 := by
    rw [e2Pt_dist]; norm_num
  have hp01_ne : e2Pt 0 0 ≠ e2Pt 1 0 := dist_pos.mp (by rw [hd01]; norm_num)
  have hp02_ne : e2Pt 0 0 ≠ e2Pt 2 0 := dist_pos.mp (by rw [hd02]; norm_num)
  have hp12_ne : e2Pt 1 0 ≠ e2Pt 2 0 := dist_pos.mp (by rw [hd12]; norm_num)
  have hinj : Function.Injective f := by
    intro x y hxy
    rcases mem_three_of_card_eq_three hcard huv hvw huw x with rfl | rfl | rfl <;>
      rcases mem_three_of_card_eq_three hcard huv hvw huw y with rfl | rfl | rfl <;>
      first
      | rfl
      | exact absurd (hfu.symm.trans (hxy.trans hfv)) hp01_ne
      | exact absurd (hfv.symm.trans (hxy.trans hfu)) hp01_ne.symm
      | exact absurd (hfu.symm.trans (hxy.trans hfw)) hp02_ne
      | exact absurd (hfw.symm.trans (hxy.trans hfu)) hp02_ne.symm
      | exact absurd (hfv.symm.trans (hxy.trans hfw)) hp12_ne
      | exact absurd (hfw.symm.trans (hxy.trans hfv)) hp12_ne.symm
  have hsb : StrictBetween (e2Pt 0 0) (e2Pt 1 0) (e2Pt 2 0) :=
    ⟨hp01_ne, hp12_ne, hp02_ne, by linarith⟩
  have hbet : ∀ x y z : X, S.between x y z ↔ StrictBetween (f x) (f y) (f z) := by
    intro x y z
    rcases mem_three_of_card_eq_three hcard huv hvw huw x with rfl | rfl | rfl <;>
      rcases mem_three_of_card_eq_three hcard huv hvw huw y with rfl | rfl | rfl <;>
      rcases mem_three_of_card_eq_three hcard huv hvw huw z with rfl | rfl | rfl <;>
      simp only [hfu, hfv, hfw] <;>
      first
      | exact ⟨fun h ↦ absurd h (IsPseudometricBetweenness.not_rel_self_left _ _),
          fun h ↦ absurd h (IsPseudometricBetweenness.not_rel_self_left _ _)⟩
      | exact ⟨fun h ↦ absurd h (IsPseudometricBetweenness.not_rel_self_right _ _),
          fun h ↦ absurd h (IsPseudometricBetweenness.not_rel_self_right _ _)⟩
      | exact ⟨fun h ↦ absurd h (IsPseudometricBetweenness.not_rel_self_outer _ _),
          fun h ↦ absurd h (IsPseudometricBetweenness.not_rel_self_outer _ _)⟩
      | exact ⟨fun _ ↦ hsb, fun _ ↦ huvw⟩
      | exact ⟨fun _ ↦ hsb.symm, fun _ ↦ IsPseudometricBetweenness.symm huvw⟩
      | exact ⟨fun h ↦ absurd h (IsPseudometricBetweenness.not_swap_left huvw),
          fun h ↦ absurd h (IsPseudometricBetweenness.not_swap_left hsb)⟩
      | exact ⟨fun h ↦ absurd h (IsPseudometricBetweenness.not_swap_right huvw),
          fun h ↦ absurd h (IsPseudometricBetweenness.not_swap_right hsb)⟩
      | exact ⟨fun h ↦ absurd h (IsPseudometricBetweenness.not_swap_left
            (IsPseudometricBetweenness.symm huvw)),
          fun h ↦ absurd h (IsPseudometricBetweenness.not_swap_left hsb.symm)⟩
      | exact ⟨fun h ↦ absurd h (IsPseudometricBetweenness.not_swap_right
            (IsPseudometricBetweenness.symm huvw)),
          fun h ↦ absurd h (IsPseudometricBetweenness.not_swap_right hsb.symm)⟩
  refine ⟨f, (AngleSpace.isConformalEmbedding_iff).mpr
      ⟨hinj, fun x y z ↦ ?_, fun x y z hxy hzy ↦ ?_⟩⟩
  · rw [AngleSpace.ofInnerProductSpace_between]; exact hbet x y z
  · have hfS := S.isAngleFunction
    have hfE := (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))).isAngleFunction
    by_cases hxz : x = z
    · subst hxz
      rw [(hfS.eq_zero_iff hxy hxy).mpr (Or.inl rfl),
        (hfE.eq_zero_iff (hinj.ne hxy) (hinj.ne hxy)).mpr (Or.inl rfl)]
    · by_cases hb : S.between x y z
      · have hbE : (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))).between
            (f x) (f y) (f z) := by
          rw [AngleSpace.ofInnerProductSpace_between]; exact (hbet x y z).mp hb
        rw [(hfS.eq_pi_iff hxy hzy).mpr hb,
          (hfE.eq_pi_iff (hinj.ne hxy) (hinj.ne hzy)).mpr hbE]
      · have hcolS : CollinearBetween S.between x y z := by
          rw [collinearBetween_iff]
          rcases mem_three_of_card_eq_three hcard huv hvw huw x with rfl | rfl | rfl <;>
            rcases mem_three_of_card_eq_three hcard huv hvw huw y with rfl | rfl | rfl <;>
            rcases mem_three_of_card_eq_three hcard huv hvw huw z with rfl | rfl | rfl <;>
            first
            | exact absurd rfl hxy
            | exact absurd rfl hzy
            | exact absurd rfl hxz
            | exact Or.inl huvw
            | exact Or.inl (IsPseudometricBetweenness.symm huvw)
            | exact Or.inr (Or.inl huvw)
            | exact Or.inr (Or.inl (IsPseudometricBetweenness.symm huvw))
            | exact Or.inr (Or.inr huvw)
            | exact Or.inr (Or.inr (IsPseudometricBetweenness.symm huvw))
        have h0S : S.angle x y z = 0 :=
          ((hfS.first_collinearity hxy hzy hxz).mp hcolS).resolve_right
            (fun hpi ↦ hb ((hfS.eq_pi_iff hxy hzy).mp hpi))
        have hcolE : CollinearBetween
            (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))).between
            (f x) (f y) (f z) := by
          rw [AngleSpace.ofInnerProductSpace_between, collinearBetween_iff]
          rcases collinearBetween_iff.mp hcolS with h | h | h
          · exact Or.inl ((hbet _ _ _).mp h)
          · exact Or.inr (Or.inl ((hbet _ _ _).mp h))
          · exact Or.inr (Or.inr ((hbet _ _ _).mp h))
        have h0E : (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))).angle
            (f x) (f y) (f z) = 0 :=
          ((hfE.first_collinearity (hinj.ne hxy) (hinj.ne hzy) (hinj.ne hxz)).mp
            hcolE).resolve_right fun hpi ↦ by
              have hbw : StrictBetween (f x) (f y) (f z) := by
                rw [← AngleSpace.ofInnerProductSpace_between (EuclideanSpace ℝ (Fin 2))]
                exact (hfE.eq_pi_iff (hinj.ne hxy) (hinj.ne hzy)).mp hpi
              exact hb ((hbet x y z).mpr hbw)
        rw [h0S, h0E]

/-- **Conformal Embeddability of Euclidean Trigons in `𝔼²`** (cf. `manuscript.tex:614`): every
three-element Euclidean angle space admits a conformal embedding into `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_conformalEmbedding_trigon_euclideanTwo {X : Type*} [Fintype X]
    (hcard : Fintype.card X = 3) (S : Metric.AngleSpace X) (heuc : S.IsEuclidean) :
    ∃ f : X → EuclideanSpace ℝ (Fin 2),
      S.IsConformalEmbedding
        (Metric.AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))) f := by
  let e : Fin 3 ≃ X := (Fintype.equivFinOfCardEq hcard).symm
  let a : X := e 0
  let b : X := e 1
  let c : X := e 2
  have hab : a ≠ b := e.injective.ne (by decide)
  have hbc : b ≠ c := e.injective.ne (by decide)
  have hac : a ≠ c := e.injective.ne (by decide)
  by_cases hcol : S.Collinear a b c
  · rcases S.collinear_iff.mp hcol with hbac | habc | hacb
    · exact exists_conformalEmbedding_collinear_trigon hcard S hbac
    · exact exists_conformalEmbedding_collinear_trigon hcard S habc
    · exact exists_conformalEmbedding_collinear_trigon hcard S hacb
  · obtain ⟨_, hconf⟩ := trigonNondegEmbed_properties hcard S heuc hab hbc hac hcol
    exact ⟨trigonNondegEmbed S a b c, hconf⟩

/-- **Existence of a Compatible Metric on Every Euclidean Trigon**: every three-element Euclidean
angle space (degenerate or not) admits a Euclidean-compatible metric. -/
theorem exists_euclideanCompatible_metric_trigon {X : Type*} [Fintype X]
    (hcard : Fintype.card X = 3) (S : Metric.AngleSpace X) (heuc : S.IsEuclidean) :
    ∃ m : MetricSpace X, S.IsEuclideanCompatibleMetric m := by
  obtain ⟨f, hconf⟩ := exists_conformalEmbedding_trigon_euclideanTwo hcard S heuc
  obtain ⟨hinj, hbet, hang⟩ := (AngleSpace.isConformalEmbedding_iff.mp hconf)
  let m : MetricSpace X := MetricSpace.induced f hinj inferInstance
  refine ⟨m, (AngleSpace.isEuclideanCompatibleMetric_iff (S := S) (m := m)).mpr ?_⟩
  intro b a c hba hca
  have hcompat :=
    (AngleSpace.isEuclideanCompatibleMetric_iff.mp
      (Metric.isEuclideanCompatibleMetric_ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))))
      (hinj.ne hba) (hinj.ne hca)
  have h1 := hang b a c hba hca
  rw [AngleSpace.ofInnerProductSpace_angle] at h1
  change dist (f b) (f c) ^ 2 = dist (f a) (f b) ^ 2 + dist (f a) (f c) ^ 2 -
    2 * dist (f a) (f b) * dist (f a) (f c) * Real.cos (S.angle b a c)
  rw [← h1]
  simpa [AngleSpace.ofInnerProductSpace_angle] using hcompat

/-- **Sign-typo witness for equation  (`manuscript.tex:153`)**: the literal printed
formula `d(B,C)^2 = d(A,C)^2 + d(A,B)^2 + 2·d(A,C)·d(A,B)·cos ∠(B,A,C)` fails on a unit
equilateral triangle in `ℝ²` (`d = 1`, `cos(π/3) = 1/2`), giving `1 ≠ 3`, whereas the rest of
the paper uses the standard Euclidean Law of Cosines
`d(B,C)^2 = d(A,B)^2 + d(A,C)^2 - 2·d(A,B)·d(A,C)·cos ∠(B,A,C)`. -/
theorem ec_equation_typo_counterexample :
    ∃ A B C : EuclideanSpace ℝ (Fin 2),
      A ≠ B ∧ B ≠ C ∧ A ≠ C ∧
      dist B C ^ 2 ≠
        dist A C ^ 2 + dist A B ^ 2 +
          2 * dist A C * dist A B *
            Real.cos ((AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))).angle B A C) := by
  let A : EuclideanSpace ℝ (Fin 2) := e2Pt 0 0
  let B : EuclideanSpace ℝ (Fin 2) := e2Pt 1 0
  let C : EuclideanSpace ℝ (Fin 2) := e2Pt (1 / 2) (Real.sqrt 3 / 2)
  have hAB : dist A B = 1 := e2Pt_dist_origin_right 1 zero_le_one
  have hAC : dist A C = 1 := by
    rw [e2Pt_dist]
    have hsq : (0 - (1 / 2 : ℝ)) ^ 2 + (0 - Real.sqrt 3 / 2) ^ 2 = 1 := by
      have : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linarith [show (0 - (1 / 2 : ℝ)) ^ 2 + (0 - Real.sqrt 3 / 2) ^ 2 =
        (1 + Real.sqrt 3 ^ 2) / 4 by ring]
    rw [hsq, Real.sqrt_one]
  have hBC : dist B C = 1 := by
    rw [e2Pt_dist]
    have hsq : ((1 : ℝ) - 1 / 2) ^ 2 + (0 - Real.sqrt 3 / 2) ^ 2 = 1 := by
      have : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linarith [show ((1 : ℝ) - 1 / 2) ^ 2 + (0 - Real.sqrt 3 / 2) ^ 2 =
        (1 + Real.sqrt 3 ^ 2) / 4 by ring]
    rw [hsq, Real.sqrt_one]
  have hcos : Real.cos ((AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))).angle B A C) =
      1 / 2 := by
    rw [AngleSpace.ofInnerProductSpace_angle, Metric.cos_comparisonAngle,
      Metric.comparisonCos_def, hAB, hAC, hBC]
    norm_num
  refine ⟨A, B, C, dist_pos.mp (by rw [hAB]; norm_num), dist_pos.mp (by rw [hBC]; norm_num),
    dist_pos.mp (by rw [hAC]; norm_num), ?_⟩
  rw [hBC, hAC, hAB, hcos]
  norm_num

end Trigons

end Papers.arxiv_2011_12152

end
