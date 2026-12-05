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
public import Papers.arxiv_2011_12152.Trigon
public import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 3 (Part IIa): Non-Metrizable Euclidean Tetragon & Degenerate Tetragons (`EC2`)

Formalization of the degenerate-tetragon characterization (`(EC2)` and Proposition part `(b)`,
`manuscript.tex:616-625`) from Section 3 of Prieto-Martínez (`arXiv:2011.12152v3`), together with a
4-point non-metrizable Euclidean counterexample, using standard Lean axioms:

1. **Counterexample tetragon**: `noDistanceTetragonAngleSpace` is a four-point non-collinear
   Euclidean angle space (`isEuclidean_noDistanceTetragonAngleSpace`) that admits no
   Euclidean-compatible metric (`not_exists_euclideanCompatible_metric_noDistanceTetragon`).
2. **Condition `(EC2)` (Second Axiom of Collinearity, `manuscript.tex:622-623`)**:
   `SatisfiesSecondAxiomOfCollinearity` and pullback invariance
   `satisfiesSecondAxiomOfCollinearity_pullback`.
3. **Degenerate tetragon compatibility (`manuscript.tex:616-625`)**:
   `exists_euclideanCompatible_metric_degenerate_tetragon_iff_sac` characterizes metric
   compatibility on a four-point Euclidean angle space with one collinear triple (`S.between a b c`)
   together with scaling uniqueness, and `exists_unique_metric_fin4_of_degenerate` lifts this to any
   four-point degenerate configuration inside an ambient angle space.
-/

public section

namespace Papers.arxiv_2011_12152

open Metric
open scoped RealInnerProductSpace

section Helpers

private lemma mem_four_of_card_eq_four {X : Type*} [Fintype X] (hcard : Fintype.card X = 4)
    {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (x : X) :
    x = a ∨ x = b ∨ x = c ∨ x = d := by
  classical
  by_contra h
  push Not at h
  obtain ⟨hxa, hxb, hxc, hxd⟩ := h
  have hsub : ({x, a, b, c, d} : Finset X).card ≤ Fintype.card X := Finset.card_le_univ _
  have hcard5 : ({x, a, b, c, d} : Finset X).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [hxa, hxb, hxc, hxd, hab, hac, had, hbc, hbd, hcd]
  omega

private lemma triple_mem_four_faces {X : Type*} {a b c d x y z : X}
    (hx : x = a ∨ x = b ∨ x = c ∨ x = d) (hy : y = a ∨ y = b ∨ y = c ∨ y = d)
    (hz : z = a ∨ z = b ∨ z = c ∨ z = d) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ((x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c) ∧ (z = a ∨ z = b ∨ z = c)) ∨
    ((x = a ∨ x = b ∨ x = d) ∧ (y = a ∨ y = b ∨ y = d) ∧ (z = a ∨ z = b ∨ z = d)) ∨
    ((x = a ∨ x = c ∨ x = d) ∧ (y = a ∨ y = c ∨ y = d) ∧ (z = a ∨ z = c ∨ z = d)) ∨
    ((x = b ∨ x = c ∨ x = d) ∧ (y = b ∨ y = c ∨ y = d) ∧ (z = b ∨ z = c ∨ z = d)) := by
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | exact absurd rfl hyz
    | exact absurd rfl hxz
    | exact Or.inl ⟨by tauto, by tauto, by tauto⟩
    | exact Or.inr (Or.inl ⟨by tauto, by tauto, by tauto⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by tauto, by tauto, by tauto⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨by tauto, by tauto, by tauto⟩))

private lemma dist_eq_mul_of_four_points {X : Type*} [Fintype X] (hcard : Fintype.card X = 4)
    {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (m₁ m₂ : MetricSpace X) (k : ℝ)
    (hk_ab : @dist X m₂.toDist a b = k * @dist X m₁.toDist a b)
    (hk_ac : @dist X m₂.toDist a c = k * @dist X m₁.toDist a c)
    (hk_ad : @dist X m₂.toDist a d = k * @dist X m₁.toDist a d)
    (hk_bc : @dist X m₂.toDist b c = k * @dist X m₁.toDist b c)
    (hk_bd : @dist X m₂.toDist b d = k * @dist X m₁.toDist b d)
    (hk_cd : @dist X m₂.toDist c d = k * @dist X m₁.toDist c d)
    (x y : X) :
    @dist X m₂.toDist x y = k * @dist X m₁.toDist x y := by
  rcases mem_four_of_card_eq_four hcard hab hac had hbc hbd hcd x with rfl | rfl | rfl | rfl <;>
    rcases mem_four_of_card_eq_four hcard hab hac had hbc hbd hcd y with rfl | rfl | rfl | rfl <;>
    first
    | rw [@dist_self X m₁.toPseudoMetricSpace, @dist_self X m₂.toPseudoMetricSpace, mul_zero]
    | exact hk_ab
    | exact hk_ac
    | exact hk_ad
    | exact hk_bc
    | exact hk_bd
    | exact hk_cd
    | (rwa [@dist_comm X m₂.toPseudoMetricSpace, @dist_comm X m₁.toPseudoMetricSpace])

private lemma euclidean_compat_on_between_triple {X : Type*} {S : AngleSpace X} (f : X → X → ℝ)
    (hf_symm : ∀ x y, f x y = f y x)
    {a b c : X} (habc : S.between a b c)
    (hac_eq : f a c = f a b + f b c)
    {u v w : X} (hu : u = a ∨ u = b ∨ u = c) (hv : v = a ∨ v = b ∨ v = c)
    (hw : w = a ∨ w = b ∨ w = c) (huv : u ≠ v) (hwv : w ≠ v) (huw : u ≠ w) :
    f u w ^ 2 = f v u ^ 2 + f v w ^ 2 - 2 * f v u * f v w * Real.cos (S.angle u v w) := by
  have hf := S.isAngleFunction
  obtain ⟨hab, hbc, hac⟩ := IsPseudometricBetweenness.ne_of_rel habc
  have habc' : S.between c b a := IsPseudometricBetweenness.symm habc
  have hba : f b a = f a b := hf_symm b a
  have hcb : f c b = f b c := hf_symm c b
  have hca : f c a = f a c := hf_symm c a
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;>
    rcases hw with hw | hw | hw <;>
    simp only [hu, hv, hw] at huv hwv huw ⊢ <;>
    first
    | exact absurd rfl huv
    | exact absurd rfl hwv
    | exact absurd rfl huw
    | (rw [(hf.eq_pi_iff hab hbc.symm).mpr habc, Real.cos_pi]
       simp only [hac_eq, hba]; ring)
    | (rw [(hf.eq_zero_iff hac hbc).mpr (Or.inr (Or.inr habc')), Real.cos_zero]
       simp only [hca, hcb, hac_eq]; ring)
    | (rw [(hf.eq_zero_iff hab.symm hac.symm).mpr (Or.inr (Or.inl habc)), Real.cos_zero]
       simp only [hac_eq]; ring)
    | (rw [(hf.eq_zero_iff hbc hac).mpr (Or.inr (Or.inl habc')), Real.cos_zero]
       simp only [hba, hcb, hca, hac_eq]; ring)
    | (rw [(hf.eq_zero_iff hac.symm hab.symm).mpr (Or.inr (Or.inr habc)), Real.cos_zero]
       simp only [hcb, hac_eq]; ring)
    | (rw [(hf.eq_pi_iff hbc.symm hab).mpr habc', Real.cos_pi]
       simp only [hca, hba, hac_eq]; ring)

end Helpers

/-! ### Non-Metrizable Euclidean Tetragon -/

section NoDistanceCounterexample

private def noDistanceCoeff30 (x y z : Fin 4) : ℕ :=
  if y = 2 ∧ ((x = 0 ∧ z = 1) ∨ (x = 1 ∧ z = 0)) then 5
  else if y = 1 ∧ ((x = 0 ∧ z = 2) ∨ (x = 2 ∧ z = 0)) then 15
  else if y = 3 ∧ ((x = 0 ∧ z = 1) ∨ (x = 1 ∧ z = 0)) then 6
  else if y = 0 ∧ ((x = 1 ∧ z = 3) ∨ (x = 3 ∧ z = 1)) then 14
  else if x = y ∨ z = y ∨ x = z then 0
  else 10

private noncomputable def noDistanceAngle (x y z : Fin 4) : ℝ :=
  ((noDistanceCoeff30 x y z : ℝ) / 30) * Real.pi

private lemma isStrongBetweenness_false_fin4 :
    IsStrongBetweenness (fun _ _ _ : Fin 4 ↦ False) where
  ne_of_rel h := False.elim h
  symm h := False.elim h
  not_swap_left h := False.elim h
  menger h _ := False.elim h
  inner_trans h _ := False.elim h
  strong_trans h _ := False.elim h

private lemma isAngleFunction_noDistanceAngle :
    IsAngleFunction (fun _ _ _ : Fin 4 ↦ False) noDistanceAngle := by
  rw [Metric.isAngleFunction_iff]
  intro a b c hab hcb
  refine ⟨⟨by dsimp only [noDistanceAngle]; positivity, ?_⟩, ?_, ?_, ?_, fun _ h ↦ False.elim h⟩
  · have hq : ∀ x y z : Fin 4, noDistanceCoeff30 x y z ≤ 30 := by decide
    have h1 : (noDistanceCoeff30 a b c : ℝ) ≤ 30 := by exact_mod_cast hq a b c
    dsimp only [noDistanceAngle]; nlinarith [Real.pi_pos]
  · have hq : ∀ x y z : Fin 4, noDistanceCoeff30 x y z = noDistanceCoeff30 z y x := by decide
    simp only [noDistanceAngle, hq a b c]
  · have hq : ∀ x y z : Fin 4, x ≠ y → z ≠ y → (noDistanceCoeff30 x y z = 0 ↔ x = z) := by
      decide
    simp only [noDistanceAngle, mul_eq_zero, div_eq_zero_iff, Nat.cast_eq_zero,
      OfNat.ofNat_ne_zero, or_false, Real.pi_ne_zero, hq a b c hab hcb]
  · have hq : ∀ x y z : Fin 4, noDistanceCoeff30 x y z ≠ 30 := by decide
    have hne : (noDistanceCoeff30 a b c : ℝ) ≠ 30 := by exact_mod_cast hq a b c
    dsimp only [noDistanceAngle]
    refine ⟨fun h ↦ absurd ?_ hne, False.elim⟩
    have h1 : ((noDistanceCoeff30 a b c : ℝ) / 30 - 1) * Real.pi = 0 := by linarith
    have h2 := (mul_eq_zero.mp h1).resolve_right Real.pi_ne_zero
    linarith

/-- **Counterexample Tetragon Without a Compatible Metric**: a four-point non-collinear Euclidean
angle space on `Fin 4` (`0 = A, 1 = B, 2 = C, 3 = D`) with `∠CAB = ∠ABD = π / 3`,
`∠ACD = ∠ADC = ∠CAD = π / 3`, `∠BCD = ∠BDC = ∠CBD = π / 3`, `∠ACB = π / 6`, `∠ABC = π / 2`,
`∠ADB = π / 5`, and `∠BAD = 7π / 15`. -/
noncomputable def noDistanceTetragonAngleSpace : Metric.AngleSpace (Fin 4) where
  between _ _ _ := False
  angle := noDistanceAngle
  isStrongBetweenness := isStrongBetweenness_false_fin4
  isAngleFunction := isAngleFunction_noDistanceAngle

/-- Betweenness characterization for `noDistanceTetragonAngleSpace`. -/
@[simp]
theorem noDistanceTetragonAngleSpace_between (x y z : Fin 4) :
    noDistanceTetragonAngleSpace.between x y z ↔ False := by
  unfold noDistanceTetragonAngleSpace; rfl

private lemma noDistanceTetragonAngleSpace_angle (x y z : Fin 4) :
    noDistanceTetragonAngleSpace.angle x y z = noDistanceAngle x y z := by
  unfold noDistanceTetragonAngleSpace; rfl

/-- `noDistanceTetragonAngleSpace` satisfies the Euclidean angle-sum condition `α + β + γ = π`
on every triple of pairwise distinct points. -/
theorem isEuclidean_noDistanceTetragonAngleSpace :
    noDistanceTetragonAngleSpace.IsEuclidean := by
  rw [AngleSpace.isEuclidean_iff]
  intro a b c hab hbc hac
  have hq : ∀ x y z : Fin 4, x ≠ y → y ≠ z → x ≠ z →
      noDistanceCoeff30 x y z + noDistanceCoeff30 y z x + noDistanceCoeff30 z x y = 30 := by
    decide
  have h1 : (noDistanceCoeff30 a b c : ℝ) + noDistanceCoeff30 b c a +
      noDistanceCoeff30 c a b = 30 := by
    exact_mod_cast hq a b c hab hbc hac
  simp only [noDistanceTetragonAngleSpace_angle, noDistanceAngle]
  linear_combination (Real.pi / 30) * h1

/-- Although `noDistanceTetragonAngleSpace` is Euclidean, it admits no Euclidean-compatible metric,
since the Law of Sines in `{A, B, C}` and `{A, B, D}` forces `sin(7π / 15) = 2 * sin(π / 5)`,
contradicting `2 * sin(π / 5) > 2 * sin(π / 6) = 1 ≥ sin(7π / 15)`. -/
theorem not_exists_euclideanCompatible_metric_noDistanceTetragon :
    ¬ ∃ m : MetricSpace (Fin 4),
      noDistanceTetragonAngleSpace.IsEuclideanCompatibleMetric m := by
  rintro ⟨m, hm⟩
  have hncol : ∀ x y z : Fin 4, ¬ noDistanceTetragonAngleSpace.Collinear x y z := by
    intro x y z hcol
    rcases AngleSpace.collinear_iff.mp hcol with h | h | h <;>
      exact (noDistanceTetragonAngleSpace_between _ _ _).mp h
  have h_acd := law_of_sines_trigon hm (by decide : (0 : Fin 4) ≠ 2)
    (by decide : (2 : Fin 4) ≠ 3) (by decide : (0 : Fin 4) ≠ 3) (hncol 0 2 3)
  have h_bcd := law_of_sines_trigon hm (by decide : (1 : Fin 4) ≠ 2)
    (by decide : (2 : Fin 4) ≠ 3) (by decide : (1 : Fin 4) ≠ 3) (hncol 1 2 3)
  have h_abc := law_of_sines_trigon hm (by decide : (0 : Fin 4) ≠ 1)
    (by decide : (1 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 2) (hncol 0 1 2)
  have h_abd := law_of_sines_trigon hm (by decide : (0 : Fin 4) ≠ 1)
    (by decide : (1 : Fin 4) ≠ 3) (by decide : (0 : Fin 4) ≠ 3) (hncol 0 1 3)
  have hang_302 : noDistanceTetragonAngleSpace.angle 3 0 2 = Real.pi / 3 := by
    rw [noDistanceTetragonAngleSpace_angle]; dsimp [noDistanceAngle, noDistanceCoeff30]
    norm_num; ring
  have hang_230 : noDistanceTetragonAngleSpace.angle 2 3 0 = Real.pi / 3 := by
    rw [noDistanceTetragonAngleSpace_angle]; dsimp [noDistanceAngle, noDistanceCoeff30]
    norm_num; ring
  have hang_312 : noDistanceTetragonAngleSpace.angle 3 1 2 = Real.pi / 3 := by
    rw [noDistanceTetragonAngleSpace_angle]; dsimp [noDistanceAngle, noDistanceCoeff30]
    norm_num; ring
  have hang_123 : noDistanceTetragonAngleSpace.angle 1 2 3 = Real.pi / 3 := by
    rw [noDistanceTetragonAngleSpace_angle]; dsimp [noDistanceAngle, noDistanceCoeff30]
    norm_num; ring
  have hang_012 : noDistanceTetragonAngleSpace.angle 0 1 2 = Real.pi / 2 := by
    rw [noDistanceTetragonAngleSpace_angle]; dsimp [noDistanceAngle, noDistanceCoeff30]
    norm_num; ring
  have hang_120 : noDistanceTetragonAngleSpace.angle 1 2 0 = Real.pi / 6 := by
    rw [noDistanceTetragonAngleSpace_angle]; dsimp [noDistanceAngle, noDistanceCoeff30]
    norm_num; ring
  have hang_301 : noDistanceTetragonAngleSpace.angle 3 0 1 = 7 * Real.pi / 15 := by
    rw [noDistanceTetragonAngleSpace_angle]; dsimp [noDistanceAngle, noDistanceCoeff30]
    norm_num; ring
  have hang_130 : noDistanceTetragonAngleSpace.angle 1 3 0 = Real.pi / 5 := by
    rw [noDistanceTetragonAngleSpace_angle]; dsimp [noDistanceAngle, noDistanceCoeff30]
    norm_num; ring
  have hsin_pi3 : Real.sin (Real.pi / 3) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne'
  have hd02 : @dist (Fin 4) m.toDist 0 2 = @dist (Fin 4) m.toDist 2 3 := by
    have h1 := h_acd.1.trans h_acd.2; rw [hang_302, hang_230] at h1
    exact (div_left_inj₀ hsin_pi3).mp h1.symm
  have hd13 : @dist (Fin 4) m.toDist 1 3 = @dist (Fin 4) m.toDist 2 3 := by
    have h1 := h_bcd.1; rw [hang_312, hang_123] at h1
    exact (div_left_inj₀ hsin_pi3).mp h1.symm
  have hd01_abc : @dist (Fin 4) m.toDist 0 1 = (1 / 2) * @dist (Fin 4) m.toDist 2 3 := by
    have h1 := h_abc.2
    rw [hang_012, hang_120, hd02, Real.sin_pi_div_two, Real.sin_pi_div_six, div_one] at h1
    linarith
  have hd01_abd : @dist (Fin 4) m.toDist 0 1 / Real.sin (Real.pi / 5) =
      @dist (Fin 4) m.toDist 2 3 / Real.sin (7 * Real.pi / 15) := by
    have h1 := h_abd.1.trans h_abd.2; rw [hang_301, hang_130, hd13] at h1; exact h1.symm
  have hsin_pi5_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsin_7pi15_pos : 0 < Real.sin (7 * Real.pi / 15) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hd23_pos : 0 < @dist (Fin 4) m.toDist 2 3 := (@dist_pos (Fin 4) m).mpr (by decide)
  rw [hd01_abc, div_eq_div_iff hsin_pi5_pos.ne' hsin_7pi15_pos.ne'] at hd01_abd
  have hsin_eq : Real.sin (7 * Real.pi / 15) = 2 * Real.sin (Real.pi / 5) := by
    have hmul : @dist (Fin 4) m.toDist 2 3 *
        (Real.sin (7 * Real.pi / 15) - 2 * Real.sin (Real.pi / 5)) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hd23_pos.ne')
  have hsin_gt : 1 / 2 < Real.sin (Real.pi / 5) := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  linarith [Real.sin_le_one (7 * Real.pi / 15)]

end NoDistanceCounterexample

/-! ### Condition `(EC2)` (`manuscript.tex:622-623`) & Proposition Part `(b)` -/

section DegenerateTetragons

/-- **Condition `(EC2)` (Second Axiom of Collinearity, `manuscript.tex:622-623`)**: for every
four pairwise distinct points `{a, b, c, d}` such that `S.between a b c` and `d` is collinear with
none of `{a, b}`, `{a, c}`, `{b, c}`, we have `∠adc = ∠adb + ∠bdc` and `∠abd + ∠cbd = π`. -/
def SatisfiesSecondAxiomOfCollinearity {X : Type*} (S : Metric.AngleSpace X) : Prop :=
  ∀ a b c d : X, a ≠ b → b ≠ c → a ≠ c → d ≠ a → d ≠ b → d ≠ c →
    S.between a b c → ¬ S.Collinear a b d → ¬ S.Collinear a c d → ¬ S.Collinear b c d →
    S.angle a d c = S.angle a d b + S.angle b d c ∧ S.angle a b d + S.angle c b d = Real.pi

/-- Unfolding characterization of `SatisfiesSecondAxiomOfCollinearity`. -/
theorem satisfiesSecondAxiomOfCollinearity_def {X : Type*} (S : Metric.AngleSpace X) :
    SatisfiesSecondAxiomOfCollinearity S ↔
      ∀ a b c d : X, a ≠ b → b ≠ c → a ≠ c → d ≠ a → d ≠ b → d ≠ c →
        S.between a b c → ¬ S.Collinear a b d → ¬ S.Collinear a c d → ¬ S.Collinear b c d →
        S.angle a d c = S.angle a d b + S.angle b d c ∧ S.angle a b d + S.angle c b d = Real.pi :=
  Iff.rfl

/-- Simplification equivalence for `SatisfiesSecondAxiomOfCollinearity`. -/
@[simp, grind =]
theorem satisfiesSecondAxiomOfCollinearity_iff {X : Type*} {S : Metric.AngleSpace X} :
    SatisfiesSecondAxiomOfCollinearity S ↔
      ∀ a b c d : X, a ≠ b → b ≠ c → a ≠ c → d ≠ a → d ≠ b → d ≠ c →
        S.between a b c → ¬ S.Collinear a b d → ¬ S.Collinear a c d → ¬ S.Collinear b c d →
        S.angle a d c = S.angle a d b + S.angle b d c ∧ S.angle a b d + S.angle c b d = Real.pi :=
  Iff.rfl

/-- Pulling back an angle space along an injection preserves `SatisfiesSecondAxiomOfCollinearity`.
-/
theorem satisfiesSecondAxiomOfCollinearity_pullback {V W : Type*} {S : Metric.AngleSpace W}
    (hsac : SatisfiesSecondAxiomOfCollinearity S) (ι : V → W) (hι : Function.Injective ι) :
    SatisfiesSecondAxiomOfCollinearity (S.pullback ι hι) := by
  intro a b c d hab hbc hac hda hdb hdc habc h1 h2 h3
  have habc' : S.between (ι a) (ι b) (ι c) :=
    (AngleSpace.pullback_between S ι hι a b c).mp habc
  have h1' : ¬ S.Collinear (ι a) (ι b) (ι d) := fun h ↦
    h1 ((AngleSpace.pullback_collinear_iff hι).mpr h)
  have h2' : ¬ S.Collinear (ι a) (ι c) (ι d) := fun h ↦
    h2 ((AngleSpace.pullback_collinear_iff hι).mpr h)
  have h3' : ¬ S.Collinear (ι b) (ι c) (ι d) := fun h ↦
    h3 ((AngleSpace.pullback_collinear_iff hι).mpr h)
  simpa using hsac (ι a) (ι b) (ι c) (ι d) (hι.ne hab) (hι.ne hbc) (hι.ne hac)
    (hι.ne hda) (hι.ne hdb) (hι.ne hdc) habc' h1' h2' h3'

private noncomputable def sacTetragonEmbed {X : Type*} (S : Metric.AngleSpace X)
    (a b c d : X) : X → EuclideanSpace ℝ (Fin 2) := by
  classical
  let α' : ℝ := S.angle c b d
  let β : ℝ := S.angle b a d
  let β' : ℝ := S.angle b c d
  let γ : ℝ := S.angle a d b
  let γ' : ℝ := S.angle b d c
  exact fun x ↦
    if x = b then e2Pt 0 0
    else if x = a then e2Pt (-(Real.sin γ / Real.sin β)) 0
    else if x = c then e2Pt (Real.sin γ' / Real.sin β') 0
    else e2Pt (Real.cos α') (Real.sin α')

private lemma not_collinear_with_d_of_triple {X : Type*} {S : AngleSpace X}
    {a b c d : X} (hnd_ab : ¬ S.Collinear a b d) (hnd_ac : ¬ S.Collinear a c d)
    (hnd_bc : ¬ S.Collinear b c d)
    {u v : X} (huv : u ≠ v) (hu : u = a ∨ u = b ∨ u = c) (hv : v = a ∨ v = b ∨ v = c) :
    ¬ S.Collinear d u v := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact fun h ↦ hnd_ab h.perm_231
  · exact fun h ↦ hnd_ac h.perm_231
  · exact fun h ↦ hnd_ab h.perm_321
  · exact absurd rfl huv
  · exact fun h ↦ hnd_bc h.perm_231
  · exact fun h ↦ hnd_ac h.perm_321
  · exact fun h ↦ hnd_bc h.perm_321
  · exact absurd rfl huv

private lemma sac_iff_local_fin4 {X : Type*} [Fintype X] (hcard : Fintype.card X = 4)
    (S : Metric.AngleSpace X) {a b c d : X} (habc : S.between a b c)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    (hnd_ab : ¬ S.Collinear a b d) (hnd_ac : ¬ S.Collinear a c d)
    (hnd_bc : ¬ S.Collinear b c d) :
    SatisfiesSecondAxiomOfCollinearity S ↔
      S.angle a d c = S.angle a d b + S.angle b d c ∧
        S.angle a b d + S.angle c b d = Real.pi := by
  obtain ⟨hab, hbc, hac⟩ := IsPseudometricBetweenness.ne_of_rel habc
  have hf := S.isAngleFunction
  refine ⟨fun hsac ↦ hsac a b c d hab hbc hac hda hdb hdc habc hnd_ab hnd_ac hnd_bc, ?_⟩
  rintro ⟨hδ_eq, hα_eq⟩ a' b' c' d' ha'b' hb'c' ha'c' hd'a' hd'b' hd'c' ha'b'c' _ _ _
  have in3 : ∀ x : X, x ≠ d → x = a ∨ x = b ∨ x = c := by
    intro x hxd
    rcases mem_four_of_card_eq_four hcard hab hac hda.symm hbc hdb.symm hdc.symm x with
      rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd rfl hxd
  have hd'_eq : d' = d := by
    by_contra hd'_ne
    have hd_in : d = a' ∨ d = b' ∨ d = c' := by
      rcases mem_four_of_card_eq_four hcard ha'b' ha'c' hd'a'.symm hb'c' hd'b'.symm hd'c'.symm
          d with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact absurd h.symm hd'_ne
    have hcol' : S.Collinear a' b' c' := S.collinear_iff.mpr (Or.inr (Or.inl ha'b'c'))
    rcases hd_in with hd_a | hd_b | hd_c
    · exact not_collinear_with_d_of_triple hnd_ab hnd_ac hnd_bc hb'c'
        (in3 b' (by rw [hd_a]; exact ha'b'.symm)) (in3 c' (by rw [hd_a]; exact ha'c'.symm))
        (hd_a ▸ hcol')
    · exact not_collinear_with_d_of_triple hnd_ab hnd_ac hnd_bc ha'c'
        (in3 a' (by rw [hd_b]; exact ha'b')) (in3 c' (by rw [hd_b]; exact hb'c'.symm))
        (hd_b ▸ hcol').perm_213
    · exact not_collinear_with_d_of_triple hnd_ab hnd_ac hnd_bc ha'b'
        (in3 a' (by rw [hd_c]; exact ha'c')) (in3 b' (by rw [hd_c]; exact hb'c'))
        (hd_c ▸ hcol').perm_312
  subst hd'_eq
  have ha3 := in3 a' hd'a'.symm
  have hb3 := in3 b' hd'b'.symm
  have hc3 := in3 c' hd'c'.symm
  rcases hb3 with hb3 | hb3 | hb3 <;>
    rcases ha3 with ha3 | ha3 | ha3 <;>
    rcases hc3 with hc3 | hc3 | hc3 <;>
    simp only [ha3, hb3, hc3] at ha'b' hb'c' ha'c' ha'b'c' ⊢ <;>
    first
    | exact absurd rfl ha'b'
    | exact absurd rfl hb'c'
    | exact absurd rfl ha'c'
    | exact absurd ha'b'c' (IsPseudometricBetweenness.not_swap_left habc)
    | exact absurd ha'b'c' (IsPseudometricBetweenness.not_swap_right habc)
    | exact absurd (IsPseudometricBetweenness.symm ha'b'c')
        (IsPseudometricBetweenness.not_swap_left habc)
    | exact absurd (IsPseudometricBetweenness.symm ha'b'c')
        (IsPseudometricBetweenness.not_swap_right habc)
    | exact ⟨hδ_eq, hα_eq⟩
    | exact ⟨by rw [hf.comm hdc.symm hda.symm, hf.comm hdc.symm hdb.symm,
          hf.comm hdb.symm hda.symm]; linarith, by linarith⟩

private lemma sacTetragonEmbed_isEuclideanCompatible {X : Type*} [Fintype X]
    (hcard : Fintype.card X = 4) (S : Metric.AngleSpace X) (heuc : S.IsEuclidean)
    {a b c d : X} (habc : S.between a b c) (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    (hnd_ab : ¬ S.Collinear a b d) (hnd_ac : ¬ S.Collinear a c d)
    (hnd_bc : ¬ S.Collinear b c d)
    (hδ_eq : S.angle a d c = S.angle a d b + S.angle b d c)
    (hα_eq : S.angle a b d + S.angle c b d = Real.pi) :
    ∃ m : MetricSpace X, S.IsEuclideanCompatibleMetric m := by
  classical
  obtain ⟨hab, hbc, hac⟩ := IsPseudometricBetweenness.ne_of_rel habc
  have hf := S.isAngleFunction
  let α : ℝ := S.angle a b d
  let α' : ℝ := S.angle c b d
  let β : ℝ := S.angle b a d
  let β' : ℝ := S.angle b c d
  let γ : ℝ := S.angle a d b
  let γ' : ℝ := S.angle b d c
  let δ : ℝ := S.angle a d c
  have hray_a : S.angle c a d = β := by
    rw [hf.comm hac.symm hda, ← hf.ray_eq_right hda hab.symm habc, hf.comm hda hab.symm]
  have hray_c : S.angle a c d = β' := by
    rw [hf.comm hac hdc, ← hf.ray_eq_right hdc hbc
      (IsPseudometricBetweenness.symm habc), hf.comm hdc hbc]
  have hsum_abd : α + β + γ = Real.pi := by
    have h1 := (AngleSpace.isEuclidean_iff.mp heuc) a b d hab hdb.symm hda.symm
    rw [hf.comm hdb.symm hda.symm, hf.comm hda hab.symm] at h1
    change α + γ + β = Real.pi at h1; linarith
  have hsum_bcd : α' + β' + γ' = Real.pi := by
    have h1 := (AngleSpace.isEuclidean_iff.mp heuc) c b d hbc.symm hdb.symm hdc.symm
    rw [hf.comm hdc hbc] at h1
    change α' + γ' + β' = Real.pi at h1; linarith
  have hsum_acd : β + β' + δ = Real.pi := by
    have h1 := (AngleSpace.isEuclidean_iff.mp heuc) a c d hac hdc.symm hda.symm
    rw [hf.comm hdc.symm hda.symm, hf.comm hda hac.symm, hray_c, hray_a] at h1
    change β' + δ + β = Real.pi at h1; linarith
  have hsinα : 0 < Real.sin α := sin_angle_pos_of_not_collinear hab hdb hda.symm hnd_ab
  have hsinα' : 0 < Real.sin α' :=
    sin_angle_pos_of_not_collinear hbc.symm hdb hdc.symm (fun h ↦ hnd_bc h.perm_213)
  have hsinβ : 0 < Real.sin β :=
    sin_angle_pos_of_not_collinear hab.symm hda hdb.symm (fun h ↦ hnd_ab h.perm_213)
  have hsinβ' : 0 < Real.sin β' := sin_angle_pos_of_not_collinear hbc hdc hdb.symm hnd_bc
  have hsinγ : 0 < Real.sin γ :=
    sin_angle_pos_of_not_collinear hda.symm hdb.symm hab (fun h ↦ hnd_ab h.perm_132)
  have hsinγ' : 0 < Real.sin γ' :=
    sin_angle_pos_of_not_collinear hdb.symm hdc.symm hbc (fun h ↦ hnd_bc h.perm_132)
  let f := sacTetragonEmbed S a b c d
  have hfb : f b = e2Pt 0 0 := by simp [f, sacTetragonEmbed]
  have hfa : f a = e2Pt (-(Real.sin γ / Real.sin β)) 0 := by
    simp [f, sacTetragonEmbed, hab, β, γ]
  have hfc : f c = e2Pt (Real.sin γ' / Real.sin β') 0 := by
    simp [f, sacTetragonEmbed, hbc.symm, hac.symm, β', γ']
  have hfd : f d = e2Pt (Real.cos α') (Real.sin α') := by
    simp [f, sacTetragonEmbed, hdb, hda, hdc, α']
  have hfd1 : f d = e2Pt (1 * Real.cos α') (1 * Real.sin α') := by
    rw [hfd, one_mul, one_mul]
  have hcosα_eq : Real.cos α = -Real.cos α' := by
    have h1 : α = Real.pi - α' := by linarith
    rw [h1, Real.cos_pi_sub]
  have hd_bd : dist (f b) (f d) = 1 := by
    rw [hfb, hfd]; simpa using e2Pt_dist_origin_polar 1 α' zero_le_one
  have hd_ab : dist (f a) (f b) = Real.sin γ / Real.sin β := by
    rw [hfa, hfb, e2Pt_dist]
    have hsq : (-(Real.sin γ / Real.sin β) - 0) ^ 2 + (0 - 0) ^ 2 =
        (Real.sin γ / Real.sin β) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (div_nonneg hsinγ.le hsinβ.le)]
  have hd_bc : dist (f b) (f c) = Real.sin γ' / Real.sin β' := by
    rw [hfb, hfc]
    exact e2Pt_dist_origin_right (Real.sin γ' / Real.sin β') (div_nonneg hsinγ'.le hsinβ'.le)
  have hd_ac : dist (f a) (f c) = dist (f a) (f b) + dist (f b) (f c) := by
    rw [hd_ab, hd_bc, hfa, hfc, e2Pt_dist]
    have hsq : (-(Real.sin γ / Real.sin β) - Real.sin γ' / Real.sin β') ^ 2 +
        (0 - 0) ^ 2 = (Real.sin γ / Real.sin β + Real.sin γ' / Real.sin β') ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (add_nonneg (div_nonneg hsinγ.le hsinβ.le)
      (div_nonneg hsinγ'.le hsinβ'.le))]
  have hd_ad : dist (f a) (f d) = Real.sin α / Real.sin β := by
    refine (sq_eq_sq₀ dist_nonneg (div_nonneg hsinα.le hsinβ.le)).mp ?_
    rw [hfa, hfd1, e2Pt_dist_polar_sq (-(Real.sin γ / Real.sin β)) 1 α']
    have h1 : (-(Real.sin γ / Real.sin β)) ^ 2 + 1 ^ 2 -
        2 * (-(Real.sin γ / Real.sin β)) * 1 * Real.cos α' =
        (Real.sin γ ^ 2 + Real.sin β ^ 2 - 2 * Real.sin γ * Real.sin β * Real.cos α) /
          Real.sin β ^ 2 := by rw [hcosα_eq]; field_simp [hsinβ.ne']
    rw [h1, ← sin_sq_law_of_cosines_of_sum_pi (by linarith : α + γ + β = Real.pi)]; ring
  have hd_cd : dist (f c) (f d) = Real.sin α' / Real.sin β' := by
    refine (sq_eq_sq₀ dist_nonneg (div_nonneg hsinα'.le hsinβ'.le)).mp ?_
    rw [hfc, hfd1, e2Pt_dist_polar_sq (Real.sin γ' / Real.sin β') 1 α']
    have h1 : (Real.sin γ' / Real.sin β') ^ 2 + 1 ^ 2 -
        2 * (Real.sin γ' / Real.sin β') * 1 * Real.cos α' =
        (Real.sin γ' ^ 2 + Real.sin β' ^ 2 - 2 * Real.sin γ' * Real.sin β' * Real.cos α') /
          Real.sin β' ^ 2 := by field_simp [hsinβ'.ne']
    rw [h1, ← sin_sq_law_of_cosines_of_sum_pi (by linarith : α' + γ' + β' = Real.pi)]; ring
  have hp_ab : 0 < dist (f a) (f b) := by rw [hd_ab]; exact div_pos hsinγ hsinβ
  have hp_bc : 0 < dist (f b) (f c) := by rw [hd_bc]; exact div_pos hsinγ' hsinβ'
  have hp_ac : 0 < dist (f a) (f c) := by linarith
  have hp_bd : 0 < dist (f b) (f d) := by rw [hd_bd]; exact zero_lt_one
  have hp_ad : 0 < dist (f a) (f d) := by rw [hd_ad]; exact div_pos hsinα hsinβ
  have hp_cd : 0 < dist (f c) (f d) := by rw [hd_cd]; exact div_pos hsinα' hsinβ'
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have h0 : dist (f x) (f y) = 0 := by rw [hxy, dist_self]
    rcases mem_four_of_card_eq_four hcard hab hac hda.symm hbc hdb.symm hdc.symm x with
      rfl | rfl | rfl | rfl <;>
      rcases mem_four_of_card_eq_four hcard hab hac hda.symm hbc hdb.symm hdc.symm y with
        rfl | rfl | rfl | rfl <;>
      first
      | exact hne rfl
      | linarith only [h0, hp_ab, hp_bc, hp_ac, hp_bd, hp_ad, hp_cd]
      | (rw [dist_comm] at h0; linarith only [h0, hp_ab, hp_bc, hp_ac, hp_bd, hp_ad, hp_cd])
  let m : MetricSpace X := MetricSpace.induced f hinj inferInstance
  refine ⟨m, ?_⟩
  rw [AngleSpace.isEuclideanCompatibleMetric_iff]
  intro u v w huv hwv
  change dist (f u) (f w) ^ 2 = dist (f v) (f u) ^ 2 + dist (f v) (f w) ^ 2 -
    2 * dist (f v) (f u) * dist (f v) (f w) * Real.cos (S.angle u v w)
  by_cases huw : u = w
  · subst huw; rw [(hf.eq_zero_iff huv huv).mpr (Or.inl rfl), Real.cos_zero, dist_self]; ring
  · obtain ⟨h_bad, h_abd, h_adb⟩ :=
      law_of_cosines_triple_of_sin_ratios heuc hab hdb.symm hda.symm
        (1 / Real.sin β) (dist (f a) (f b)) (dist (f b) (f d)) (dist (f a) (f d))
        (by rw [hd_bd]; change 1 = 1 / Real.sin β * Real.sin β; field_simp [hsinβ.ne'])
        (by rw [hd_ad]; change Real.sin α / Real.sin β = 1 / Real.sin β * Real.sin α; ring)
        (by rw [hd_ab]; change Real.sin γ / Real.sin β = 1 / Real.sin β * Real.sin γ; ring)
    obtain ⟨h_bcd, h_cbd, h_cdb⟩ :=
      law_of_cosines_triple_of_sin_ratios heuc hbc.symm hdb.symm hdc.symm
        (1 / Real.sin β') (dist (f c) (f b)) (dist (f b) (f d)) (dist (f c) (f d))
        (by rw [hd_bd]; change 1 = 1 / Real.sin β' * Real.sin β'; field_simp [hsinβ'.ne'])
        (by rw [hd_cd]; change Real.sin α' / Real.sin β' = 1 / Real.sin β' * Real.sin α'; ring)
        (by
          rw [dist_comm (f c) (f b), hf.comm hdc.symm hdb.symm, hd_bc]
          change Real.sin γ' / Real.sin β' = 1 / Real.sin β' * Real.sin γ'; ring)
    have hang_a : comparisonAngle (f a) (f c) (f d) = β := by
      have h1 := dist_sq_eq_of_comparisonAngle (f a) (f b) (f d); rw [h_bad] at h1
      have hcos_eq : Real.cos (comparisonAngle (f a) (f b) (f d)) = Real.cos β := by
        have hmul : (2 * dist (f a) (f b) * dist (f a) (f d)) *
            (Real.cos (comparisonAngle (f a) (f b) (f d)) - Real.cos β) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by positivity))
      have hb_eq : comparisonAngle (f a) (f b) (f d) = β :=
        Real.injOn_cos (comparisonAngle_mem_Icc _ _ _)
          ⟨hf.nonneg hab.symm hda, hf.le_pi hab.symm hda⟩ hcos_eq
      have hsb_abc : (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))).between
          (f a) (f b) (f c) := by
        rw [AngleSpace.ofInnerProductSpace_between]
        exact ⟨hinj.ne hab, hinj.ne hbc, hinj.ne hac, hd_ac.symm⟩
      have hray :=
        (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))).isAngleFunction.ray_eq_right
          (hinj.ne hda) (hinj.ne hab.symm) hsb_abc
      simp only [AngleSpace.ofInnerProductSpace_angle, comparisonAngle_comm (f a) (f d) (f b),
        comparisonAngle_comm (f a) (f d) (f c)] at hray
      exact hray.symm.trans hb_eq
    have hang_c : comparisonAngle (f c) (f a) (f d) = β' := by
      have h1 := dist_sq_eq_of_comparisonAngle (f c) (f b) (f d); rw [h_bcd] at h1
      have hp_cb : 0 < dist (f c) (f b) := by rw [dist_comm]; exact hp_bc
      have hcos_eq : Real.cos (comparisonAngle (f c) (f b) (f d)) = Real.cos β' := by
        have hmul : (2 * dist (f c) (f b) * dist (f c) (f d)) *
            (Real.cos (comparisonAngle (f c) (f b) (f d)) - Real.cos β') = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by positivity))
      have hb'_eq : comparisonAngle (f c) (f b) (f d) = β' :=
        Real.injOn_cos (comparisonAngle_mem_Icc _ _ _)
          ⟨hf.nonneg hbc hdc, hf.le_pi hbc hdc⟩ hcos_eq
      have hsb_cba : (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))).between
          (f c) (f b) (f a) := by
        rw [AngleSpace.ofInnerProductSpace_between]
        exact ⟨hinj.ne hbc.symm, hinj.ne hab.symm, hinj.ne hac.symm, by
          rw [dist_comm (f c) (f b), dist_comm (f b) (f a), dist_comm (f c) (f a)]; linarith⟩
      have hray :=
        (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))).isAngleFunction.ray_eq_right
          (hinj.ne hdc) (hinj.ne hbc) hsb_cba
      simp only [AngleSpace.ofInnerProductSpace_angle, comparisonAngle_comm (f c) (f d) (f b),
        comparisonAngle_comm (f c) (f d) (f a)] at hray
      exact hray.symm.trans hb'_eq
    have h_cad : dist (f c) (f d) ^ 2 = dist (f a) (f c) ^ 2 + dist (f a) (f d) ^ 2 -
        2 * dist (f a) (f c) * dist (f a) (f d) * Real.cos β := by
      have h1 := dist_sq_eq_of_comparisonAngle (f a) (f c) (f d); rwa [hang_a] at h1
    have h_acd_c : dist (f a) (f d) ^ 2 = dist (f c) (f a) ^ 2 + dist (f c) (f d) ^ 2 -
        2 * dist (f c) (f a) * dist (f c) (f d) * Real.cos β' := by
      have h1 := dist_sq_eq_of_comparisonAngle (f c) (f a) (f d); rwa [hang_c] at h1
    have h_acd : dist (f a) (f c) ^ 2 = dist (f d) (f a) ^ 2 + dist (f d) (f c) ^ 2 -
        2 * dist (f d) (f a) * dist (f d) (f c) * Real.cos δ := by
      have hcos_euc := dist_sq_eq_of_comparisonAngle (f d) (f a) (f c)
      have hsum_euc := (AngleSpace.isEuclidean_iff.mp
        (isEuclidean_ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))))
        (f a) (f c) (f d) (hinj.ne hac) (hinj.ne hdc.symm) (hinj.ne hda.symm)
      simp only [AngleSpace.ofInnerProductSpace_angle] at hsum_euc
      rw [comparisonAngle_comm (f d) (f c) (f a), comparisonAngle_comm (f a) (f d) (f c),
        hang_a, hang_c] at hsum_euc
      have hδ_euc : comparisonAngle (f d) (f a) (f c) = δ := by linarith
      rwa [hδ_euc] at hcos_euc
    rcases triple_mem_four_faces
      (mem_four_of_card_eq_four hcard hab hac hda.symm hbc hdb.symm hdc.symm u)
      (mem_four_of_card_eq_four hcard hab hac hda.symm hbc hdb.symm hdc.symm v)
      (mem_four_of_card_eq_four hcard hab hac hda.symm hbc hdb.symm hdc.symm w)
      huv hwv.symm huw with
      ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩
    · exact euclidean_compat_on_between_triple (fun x y ↦ dist (f x) (f y))
        (fun x y ↦ dist_comm (f x) (f y)) habc hd_ac hu hv hw huv hwv huw
    · exact euclidean_compat_on_triple (fun x y ↦ dist (f x) (f y))
        (fun x y ↦ dist_comm (f x) (f y)) hab hdb.symm hda.symm
        h_bad h_abd h_adb hu hv hw huv hwv huw
    · exact euclidean_compat_on_triple (fun x y ↦ dist (f x) (f y))
        (fun x y ↦ dist_comm (f x) (f y)) hac hdc.symm hda.symm
        (by rw [hray_a]; exact h_cad) (by rw [hray_c, dist_comm (f a) (f c)]; exact h_acd_c)
        (by rw [dist_comm (f a) (f d), dist_comm (f c) (f d)]; exact h_acd) hu hv hw huv hwv huw
    · have hu' : u = c ∨ u = b ∨ u = d := by rcases hu with rfl | rfl | rfl <;> simp
      have hv' : v = c ∨ v = b ∨ v = d := by rcases hv with rfl | rfl | rfl <;> simp
      have hw' : w = c ∨ w = b ∨ w = d := by rcases hw with rfl | rfl | rfl <;> simp
      exact euclidean_compat_on_triple (fun x y ↦ dist (f x) (f y))
        (fun x y ↦ dist_comm (f x) (f y)) hbc.symm hdb.symm hdc.symm
        h_bcd h_cbd h_cdb hu' hv' hw' huv hwv huw

/-- **Degenerate Tetragon Compatibility (`manuscript.tex:616-625`)**:
a four-element Euclidean angle space `{a, b, c, d}` with `S.between a b c` and `d` non-collinear
with `{a, b, c}` admits a Euclidean-compatible metric `m` if and only if it satisfies `(EC2)`
(`SatisfiesSecondAxiomOfCollinearity S`), and any two compatible metrics differ by a positive scalar
factor. -/
theorem exists_euclideanCompatible_metric_degenerate_tetragon_iff_sac {X : Type*} [Fintype X]
    (hcard : Fintype.card X = 4) (S : Metric.AngleSpace X) (heuc : S.IsEuclidean)
    {a b c d : X} (habc : S.between a b c) (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    (hnd_ab : ¬ S.Collinear a b d) (hnd_ac : ¬ S.Collinear a c d)
    (hnd_bc : ¬ S.Collinear b c d) :
    ((∃ m : MetricSpace X, S.IsEuclideanCompatibleMetric m) ↔
      SatisfiesSecondAxiomOfCollinearity S) ∧
    ∀ m₁ m₂ : MetricSpace X,
      S.IsEuclideanCompatibleMetric m₁ → S.IsEuclideanCompatibleMetric m₂ →
        ∃ k : ℝ, 0 < k ∧ ∀ x y : X, @dist X m₂.toDist x y = k * @dist X m₁.toDist x y := by
  obtain ⟨hab, hbc, hac⟩ := IsPseudometricBetweenness.ne_of_rel habc
  have hf := S.isAngleFunction
  let α : ℝ := S.angle a b d
  let α' : ℝ := S.angle c b d
  let β : ℝ := S.angle b a d
  let β' : ℝ := S.angle b c d
  let γ : ℝ := S.angle a d b
  let γ' : ℝ := S.angle b d c
  let δ : ℝ := S.angle a d c
  have hray_a : S.angle c a d = β := by
    rw [hf.comm hac.symm hda, ← hf.ray_eq_right hda hab.symm habc, hf.comm hda hab.symm]
  have hray_c : S.angle a c d = β' := by
    rw [hf.comm hac hdc, ← hf.ray_eq_right hdc hbc
      (IsPseudometricBetweenness.symm habc), hf.comm hdc hbc]
  have hsum_abd : α + β + γ = Real.pi := by
    have h1 := (AngleSpace.isEuclidean_iff.mp heuc) a b d hab hdb.symm hda.symm
    rw [hf.comm hdb.symm hda.symm, hf.comm hda hab.symm] at h1
    change α + γ + β = Real.pi at h1; linarith
  have hsum_bcd : α' + β' + γ' = Real.pi := by
    have h1 := (AngleSpace.isEuclidean_iff.mp heuc) c b d hbc.symm hdb.symm hdc.symm
    rw [hf.comm hdc hbc] at h1
    change α' + γ' + β' = Real.pi at h1; linarith
  have hsum_acd : β + β' + δ = Real.pi := by
    have h1 := (AngleSpace.isEuclidean_iff.mp heuc) a c d hac hdc.symm hda.symm
    rw [hf.comm hdc.symm hda.symm, hf.comm hda hac.symm, hray_c, hray_a] at h1
    change β' + δ + β = Real.pi at h1; linarith
  have hsinα : 0 < Real.sin α := sin_angle_pos_of_not_collinear hab hdb hda.symm hnd_ab
  have hsinα' : 0 < Real.sin α' :=
    sin_angle_pos_of_not_collinear hbc.symm hdb hdc.symm (fun h ↦ hnd_bc h.perm_213)
  have hsinβ : 0 < Real.sin β :=
    sin_angle_pos_of_not_collinear hab.symm hda hdb.symm (fun h ↦ hnd_ab h.perm_213)
  have hsinβ' : 0 < Real.sin β' := sin_angle_pos_of_not_collinear hbc hdc hdb.symm hnd_bc
  have hsinγ : 0 < Real.sin γ :=
    sin_angle_pos_of_not_collinear hda.symm hdb.symm hab (fun h ↦ hnd_ab h.perm_132)
  have hsinγ' : 0 < Real.sin γ' :=
    sin_angle_pos_of_not_collinear hdb.symm hdc.symm hbc (fun h ↦ hnd_bc h.perm_132)
  have hsinδ : 0 < Real.sin δ :=
    sin_angle_pos_of_not_collinear hda.symm hdc.symm hac (fun h ↦ hnd_ac h.perm_132)
  have hdist_ac_of_comp : ∀ m : MetricSpace X, S.IsEuclideanCompatibleMetric m →
      @dist X m.toDist a c = @dist X m.toDist a b + @dist X m.toDist b c := by
    intro m hm
    have hcos := (AngleSpace.isEuclideanCompatibleMetric_iff.mp hm) hab hbc.symm
    rw [(hf.eq_pi_iff hab hbc.symm).mpr habc, Real.cos_pi,
      @dist_comm X m.toPseudoMetricSpace b a] at hcos
    exact (sq_eq_sq₀ (@dist_nonneg X m.toPseudoMetricSpace a c)
      (add_nonneg (@dist_nonneg X m.toPseudoMetricSpace a b)
        (@dist_nonneg X m.toPseudoMetricSpace b c))).mp (by linarith)
  have hiff : (∃ m : MetricSpace X, S.IsEuclideanCompatibleMetric m) ↔
      SatisfiesSecondAxiomOfCollinearity S := by
    rw [sac_iff_local_fin4 hcard S habc hda hdb hdc hnd_ab hnd_ac hnd_bc]
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨hs_abd1, hs_abd2⟩ := law_of_sines_trigon hm hab hdb.symm hda.symm hnd_ab
      obtain ⟨hs_bcd1, hs_bcd2⟩ := law_of_sines_trigon hm hbc.symm hdb.symm hdc.symm
        (fun h ↦ hnd_bc h.perm_213)
      obtain ⟨hs_acd1, hs_acd2⟩ := law_of_sines_trigon hm hac hdc.symm hda.symm hnd_ac
      rw [hf.comm hda hab.symm] at hs_abd1
      rw [hf.comm hdb.symm hda.symm] at hs_abd2
      rw [hf.comm hdc hbc] at hs_bcd1
      rw [hf.comm hdc.symm hda.symm] at hs_acd2
      rw [hf.comm hda hac.symm] at hs_acd1
      rw [hray_c] at hs_acd1 hs_acd2
      rw [hray_a] at hs_acd1
      have hbd_pos : 0 < @dist X m.toDist b d := (@dist_pos X m).mpr hdb.symm
      have had_eq : @dist X m.toDist a d = @dist X m.toDist b d * Real.sin α / Real.sin β := by
        change @dist X m.toDist b d / Real.sin β = @dist X m.toDist a d / Real.sin α at hs_abd1
        field_simp [hsinα.ne', hsinβ.ne'] at hs_abd1 ⊢; linarith
      have hcd_eq : @dist X m.toDist c d = @dist X m.toDist b d * Real.sin α' / Real.sin β' := by
        change @dist X m.toDist b d / Real.sin β' = @dist X m.toDist c d / Real.sin α' at hs_bcd1
        field_simp [hsinα'.ne', hsinβ'.ne'] at hs_bcd1 ⊢; linarith
      have hab_eq : @dist X m.toDist a b = @dist X m.toDist b d * Real.sin γ / Real.sin β := by
        change @dist X m.toDist a d / Real.sin α = @dist X m.toDist a b / Real.sin γ at hs_abd2
        rw [had_eq] at hs_abd2
        field_simp [hsinα.ne', hsinβ.ne', hsinγ.ne'] at hs_abd2
        rw [eq_div_iff hsinβ.ne']
        linarith
      have hbc_eq : @dist X m.toDist b c = @dist X m.toDist b d * Real.sin γ' / Real.sin β' := by
        change @dist X m.toDist c d / Real.sin α' = @dist X m.toDist c b / Real.sin γ' at hs_bcd2
        rw [hcd_eq, @dist_comm X m.toPseudoMetricSpace c b] at hs_bcd2
        field_simp [hsinα'.ne', hsinβ'.ne', hsinγ'.ne'] at hs_bcd2
        rw [eq_div_iff hsinβ'.ne']
        linarith
      have hac_eq : @dist X m.toDist a c = @dist X m.toDist a d * Real.sin δ / Real.sin β' := by
        change @dist X m.toDist a d / Real.sin β' = @dist X m.toDist a c / Real.sin δ at hs_acd2
        field_simp [hsinδ.ne', hsinβ'.ne'] at hs_acd2 ⊢; linarith
      have hsinα_eq : Real.sin α = Real.sin α' := by
        rw [had_eq, hcd_eq] at hs_acd1
        field_simp [hsinβ.ne', hsinβ'.ne'] at hs_acd1
        linarith
      have hsum_ac := hdist_ac_of_comp m hm
      rw [hac_eq, had_eq, hab_eq, hbc_eq] at hsum_ac
      have htrig_rel : Real.sin α * Real.sin δ =
          Real.sin γ * Real.sin β' + Real.sin γ' * Real.sin β := by
        field_simp [hsinβ.ne', hsinβ'.ne'] at hsum_ac
        linarith
      have hγ_sin : Real.sin γ = Real.sin α * Real.cos β + Real.cos α * Real.sin β := by
        have h1 : γ = Real.pi - (α + β) := by linarith
        rw [h1, Real.sin_pi_sub, Real.sin_add]
      have hγ'_sin : Real.sin γ' = Real.sin α * Real.cos β' + Real.cos α' * Real.sin β' := by
        have h1 : γ' = Real.pi - (α' + β') := by linarith
        rw [h1, Real.sin_pi_sub, Real.sin_add, ← hsinα_eq]
      have hδ_sin : Real.sin δ = Real.sin β * Real.cos β' + Real.cos β * Real.sin β' := by
        have h1 : δ = Real.pi - (β + β') := by linarith
        rw [h1, Real.sin_pi_sub, Real.sin_add]
      have hcos_sum : Real.cos α + Real.cos α' = 0 := by
        have hmul : (Real.sin β * Real.sin β') * (Real.cos α + Real.cos α') = 0 := by
          rw [hγ_sin, hγ'_sin, hδ_sin] at htrig_rel; linarith
        exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
      have hα_pi : α + α' = Real.pi := by
        have hcos_eq : Real.cos α' = Real.cos (Real.pi - α) := by rw [Real.cos_pi_sub]; linarith
        have h1 := Real.injOn_cos ⟨hf.nonneg hbc.symm hdb, hf.le_pi hbc.symm hdb⟩
          ⟨by linarith [hf.le_pi hab hdb], by linarith [hf.nonneg hab hdb]⟩ hcos_eq
        linarith
      exact ⟨by linarith, hα_pi⟩
    · rintro ⟨hδ_eq, hα_eq⟩
      exact sacTetragonEmbed_isEuclideanCompatible hcard S heuc habc hda hdb hdc
        hnd_ab hnd_ac hnd_bc hδ_eq hα_eq
  refine ⟨hiff, ?_⟩
  intro m₁ m₂ hm₁ hm₂
  let k : ℝ := @dist X m₂.toDist b d / @dist X m₁.toDist b d
  have hbd₁ : 0 < @dist X m₁.toDist b d := (@dist_pos X m₁).mpr hdb.symm
  have hbd₂ : 0 < @dist X m₂.toDist b d := (@dist_pos X m₂).mpr hdb.symm
  refine ⟨k, div_pos hbd₂ hbd₁, ?_⟩
  have hk_bd : @dist X m₂.toDist b d = k * @dist X m₁.toDist b d := by
    dsimp only [k]; rw [div_mul_cancel₀ _ hbd₁.ne']
  obtain ⟨hk_ad, hk_ab⟩ := dist_scale_of_trigon hm₁ hm₂ hab hdb.symm hda.symm hnd_ab hk_bd
  obtain ⟨hk_cd, hk_cb⟩ := dist_scale_of_trigon hm₁ hm₂ hbc.symm hdb.symm hdc.symm
    (fun h ↦ hnd_bc h.perm_213) hk_bd
  have hk_bc : @dist X m₂.toDist b c = k * @dist X m₁.toDist b c := by
    rwa [@dist_comm X m₂.toPseudoMetricSpace c b,
      @dist_comm X m₁.toPseudoMetricSpace c b] at hk_cb
  have hk_ac : @dist X m₂.toDist a c = k * @dist X m₁.toDist a c := by
    rw [hdist_ac_of_comp m₁ hm₁, hdist_ac_of_comp m₂ hm₂, hk_ab, hk_bc]; ring
  exact dist_eq_mul_of_four_points hcard hab hac hda.symm hbc hdb.symm hdc.symm m₁ m₂ k
    hk_ab hk_ac hk_ad hk_bc hk_bd hk_cd

/-- **Four-point degenerate subset metrizability**: inside any Euclidean angle space `S`
satisfying `SatisfiesSecondAxiomOfCollinearity S`, the pullback angle space on any four-point
configuration `{a, b, c, d}` with `S.between a b c` and `d` off the line admits a unique
Euclidean-compatible metric up to positive scaling. -/
theorem exists_unique_metric_fin4_of_degenerate {X : Type*} {S : Metric.AngleSpace X}
    (heuc : S.IsEuclidean) (hsac : SatisfiesSecondAxiomOfCollinearity S)
    {a b c d : X} (habc : S.between a b c)
    (hnd_ab : ¬ S.Collinear a b d) (hnd_ac : ¬ S.Collinear a c d)
    (hnd_bc : ¬ S.Collinear b c d)
    (hinj : Function.Injective (![a, b, c, d] : Fin 4 → X)) :
    (∃ m : MetricSpace (Fin 4),
      (S.pullback (![a, b, c, d] : Fin 4 → X) hinj).IsEuclideanCompatibleMetric m) ∧
    ∀ m₁ m₂ : MetricSpace (Fin 4),
      (S.pullback (![a, b, c, d] : Fin 4 → X) hinj).IsEuclideanCompatibleMetric m₁ →
      (S.pullback (![a, b, c, d] : Fin 4 → X) hinj).IsEuclideanCompatibleMetric m₂ →
        ∃ k : ℝ, 0 < k ∧
          ∀ i j : Fin 4, @dist (Fin 4) m₂.toDist i j = k * @dist (Fin 4) m₁.toDist i j := by
  have heuc4 : (S.pullback (![a, b, c, d] : Fin 4 → X) hinj).IsEuclidean :=
    AngleSpace.isEuclidean_pullback heuc _ hinj
  have hsac4 : SatisfiesSecondAxiomOfCollinearity (S.pullback (![a, b, c, d] : Fin 4 → X) hinj) :=
    satisfiesSecondAxiomOfCollinearity_pullback hsac _ hinj
  have h012 : (S.pullback (![a, b, c, d] : Fin 4 → X) hinj).between 0 1 2 :=
    (AngleSpace.pullback_between S _ hinj 0 1 2).mpr habc
  have hres := exists_euclideanCompatible_metric_degenerate_tetragon_iff_sac
    (Fintype.card_fin 4) (S.pullback (![a, b, c, d] : Fin 4 → X) hinj) heuc4
    h012 (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1) (by decide : (3 : Fin 4) ≠ 2)
    (fun h ↦ hnd_ab ((AngleSpace.pullback_collinear_iff hinj).mp h))
    (fun h ↦ hnd_ac ((AngleSpace.pullback_collinear_iff hinj).mp h))
    (fun h ↦ hnd_bc ((AngleSpace.pullback_collinear_iff hinj).mp h))
  exact ⟨hres.1.mpr hsac4, hres.2⟩

/-- Non-vacuous joint-hypothesis witness for `SatisfiesSecondAxiomOfCollinearity`,
`exists_euclideanCompatible_metric_degenerate_tetragon_iff_sac`, and
`exists_unique_metric_fin4_of_degenerate`. -/
theorem degenerateTetragon_witness_euclideanTwo :
    ∃ S : Metric.AngleSpace (Fin 4), S.IsEuclidean ∧ SatisfiesSecondAxiomOfCollinearity S ∧
      S.between 0 1 2 ∧ ¬ S.Collinear 0 1 3 ∧ ¬ S.Collinear 0 2 3 ∧ ¬ S.Collinear 1 2 3 := by
  let z : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e2Pt (-3) 0, e2Pt 0 0, e2Pt 3 0, e2Pt 0 4]
  have hd : ∀ {i j : Fin 4} {x₁ y₁ x₂ y₂ r : ℝ}, z i = e2Pt x₁ y₁ → z j = e2Pt x₂ y₂ →
      0 ≤ r → (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = r ^ 2 → dist (z i) (z j) = r :=
    fun hi hj hr h ↦ by rw [hi, hj, e2Pt_dist, h, Real.sqrt_sq hr]
  have d01 : dist (z 0) (z 1) = 3 := hd rfl rfl (by norm_num) (by norm_num)
  have d12 : dist (z 1) (z 2) = 3 := hd rfl rfl (by norm_num) (by norm_num)
  have d02 : dist (z 0) (z 2) = 6 := hd rfl rfl (by norm_num) (by norm_num)
  have d03 : dist (z 0) (z 3) = 5 := hd rfl rfl (by norm_num) (by norm_num)
  have d13 : dist (z 1) (z 3) = 4 := hd rfl rfl (by norm_num) (by norm_num)
  have d23 : dist (z 2) (z 3) = 5 := hd rfl rfl (by norm_num) (by norm_num)
  have h4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have hinj : Function.Injective z := fun i j hij ↦ by
    have h0 : dist (z i) (z j) = 0 := by rw [hij, dist_self]
    rcases h4 i with rfl | rfl | rfl | rfl <;> rcases h4 j with rfl | rfl | rfl | rfl <;>
      first | rfl | linarith only [h0, d01, d12, d02, d03, d13, d23] |
        (rw [dist_comm] at h0; linarith only [h0, d01, d12, d02, d03, d13, d23])
  let S := (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))).pullback z hinj
  have heuc := AngleSpace.isEuclidean_pullback (isEuclidean_ofInnerProductSpace _) z hinj
  have h012 : S.between 0 1 2 := (AngleSpace.pullback_between _ z hinj 0 1 2).mpr (by
    rw [AngleSpace.ofInnerProductSpace_between]
    exact ⟨hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide), by linarith⟩)
  have hncol : ∀ a b c : Fin 4, dist (z a) (z b) + dist (z a) (z c) ≠ dist (z b) (z c) →
      dist (z a) (z b) + dist (z b) (z c) ≠ dist (z a) (z c) →
      dist (z a) (z c) + dist (z b) (z c) ≠ dist (z a) (z b) → ¬ S.Collinear a b c :=
    fun a b c h1 h2 h3 hc ↦ by
      rw [AngleSpace.pullback_collinear_iff, AngleSpace.collinear_iff,
        AngleSpace.ofInnerProductSpace_between] at hc
      rcases hc with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;>
        first | exact h1 (by rwa [dist_comm (z a) (z b)]) | exact h2 h |
          exact h3 (by rwa [dist_comm (z b) (z c)])
  have h013 := hncol 0 1 3 (by linarith) (by linarith) (by linarith)
  have h023 := hncol 0 2 3 (by linarith) (by linarith) (by linarith)
  have h123 := hncol 1 2 3 (by linarith) (by linarith) (by linarith)
  refine ⟨S, heuc, (exists_euclideanCompatible_metric_degenerate_tetragon_iff_sac
    (Fintype.card_fin 4) S heuc h012 (by decide) (by decide) (by decide) h013 h023 h123).1.mp
    ⟨MetricSpace.induced z hinj inferInstance, AngleSpace.isEuclideanCompatibleMetric_pullback
      (isEuclideanCompatibleMetric_ofInnerProductSpace _) z hinj⟩, h012, h013, h023, h123⟩

end DegenerateTetragons

end Papers.arxiv_2011_12152

end
