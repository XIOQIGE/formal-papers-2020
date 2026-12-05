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
public import Papers.arxiv_2011_12152.TetragonDegenerate
public import Mathlib.Data.Fin.Basic

/-!
# Section 3 (Part IIb): Metrizability Condition for Non-Degenerate Tetragons (`EC3`)

Formalization of condition `(EC3)` from Proposition part `(c)` (`manuscript.tex:627-633`) of
Prieto-Martínez (`arXiv:2011.12152v3`), plus uniform four-point subset metrizability for any
four-point configuration containing at least one non-collinear triple, using standard Lean axioms:

1. **Vertex sine-product condition (`(EC3)`, `manuscript.tex:631-633`)**:
   `TetragonVertexCondition`, `SatisfiesTetragonMetrizability`, and pullback invariance
   `satisfiesTetragonMetrizability_pullback`.
2. **Non-degenerate tetragon compatibility**: `exists_euclideanCompatible_metric_tetragon_iff`
   proves existence of a Euclidean-compatible metric on any non-degenerate Euclidean tetragon iff
   `SatisfiesTetragonMetrizability` holds, together with uniqueness up to positive scalar factor.
3. **Four-point subset metrizability**: `exists_unique_metric_fin4_of_nondegenerate` and the
   unified `exists_unique_metric_fin4_of_not_all_collinear` (handling both non-degenerate and
   single-collinear-triple four-point configurations via `IsStrongBetweenness.strong_trans`).
-/

public section

namespace Papers.arxiv_2011_12152

open Metric

section Helpers

private lemma mem_four_of_card_eq_four' {X : Type*} [Fintype X] (hcard : Fintype.card X = 4)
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

private lemma triple_mem_four_faces' {X : Type*} {a b c d x y z : X}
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

private lemma dist_eq_mul_of_four_points' {X : Type*} [Fintype X] (hcard : Fintype.card X = 4)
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
  rcases mem_four_of_card_eq_four' hcard hab hac had hbc hbd hcd x with
    rfl | rfl | rfl | rfl <;>
    rcases mem_four_of_card_eq_four' hcard hab hac had hbc hbd hcd y with
      rfl | rfl | rfl | rfl <;>
    first
    | rw [@dist_self X m₁.toPseudoMetricSpace, @dist_self X m₂.toPseudoMetricSpace, mul_zero]
    | exact hk_ab
    | exact hk_ac
    | exact hk_ad
    | exact hk_bc
    | exact hk_bd
    | exact hk_cd
    | (rwa [@dist_comm X m₂.toPseudoMetricSpace, @dist_comm X m₁.toPseudoMetricSpace])

private def fin4SymmVal {α : Type*} (v01 v02 v03 v12 v13 v23 z : α) (i j : Fin 4) : α :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => v01
  | 0, 2 | 2, 0 => v02
  | 0, 3 | 3, 0 => v03
  | 1, 2 | 2, 1 => v12
  | 1, 3 | 3, 1 => v13
  | 2, 3 | 3, 2 => v23
  | _, _ => z

end Helpers

/-! ### Tetragon Metrizability Conditions (`(EC3)`, `manuscript.tex:631-633`) -/

section NonDegenerateTetragons

/-- **Tetragon Vertex Sine-Product Condition** (`(EC3)`, `manuscript.tex:631-633`): around vertex
`d` of a tetragon `{a, b, c, d}`, the cyclic sine product condition
`sin(∠bad) · sin(∠cbd) · sin(∠acd) = sin(∠cad) · sin(∠abd) · sin(∠bcd)`. -/
def TetragonVertexCondition {X : Type*} (S : Metric.AngleSpace X) (a b c d : X) : Prop :=
  Real.sin (S.angle b a d) * Real.sin (S.angle c b d) * Real.sin (S.angle a c d) =
    Real.sin (S.angle c a d) * Real.sin (S.angle a b d) * Real.sin (S.angle b c d)

/-- Unfolding characterization of `TetragonVertexCondition`. -/
theorem tetragonVertexCondition_def {X : Type*} (S : Metric.AngleSpace X) (a b c d : X) :
    TetragonVertexCondition S a b c d ↔
      Real.sin (S.angle b a d) * Real.sin (S.angle c b d) * Real.sin (S.angle a c d) =
        Real.sin (S.angle c a d) * Real.sin (S.angle a b d) * Real.sin (S.angle b c d) :=
  Iff.rfl

/-- Simplification equivalence for `TetragonVertexCondition`. -/
@[simp, grind =]
theorem tetragonVertexCondition_iff {X : Type*} {S : Metric.AngleSpace X} {a b c d : X} :
    TetragonVertexCondition S a b c d ↔
      Real.sin (S.angle b a d) * Real.sin (S.angle c b d) * Real.sin (S.angle a c d) =
        Real.sin (S.angle c a d) * Real.sin (S.angle a b d) * Real.sin (S.angle b c d) :=
  Iff.rfl

/-- **Tetragon Metrizability Conditions (`(EC3)`, `manuscript.tex:631-633`)**: on every
non-degenerate tetragon `{a, b, c, d}` in `S`, the sine-product condition `TetragonVertexCondition`
holds around each of the four vertices `a`, `b`, `c`, and `d`. -/
def SatisfiesTetragonMetrizability {X : Type*} (S : Metric.AngleSpace X) : Prop :=
  ∀ a b c d : X, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬ S.Collinear a b c → ¬ S.Collinear a b d → ¬ S.Collinear a c d → ¬ S.Collinear b c d →
    TetragonVertexCondition S b c d a ∧
    TetragonVertexCondition S a c d b ∧
    TetragonVertexCondition S a b d c ∧
    TetragonVertexCondition S a b c d

/-- Unfolding characterization of `SatisfiesTetragonMetrizability`. -/
theorem satisfiesTetragonMetrizability_def {X : Type*} (S : Metric.AngleSpace X) :
    SatisfiesTetragonMetrizability S ↔
      ∀ a b c d : X, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ¬ S.Collinear a b c → ¬ S.Collinear a b d → ¬ S.Collinear a c d → ¬ S.Collinear b c d →
        TetragonVertexCondition S b c d a ∧
        TetragonVertexCondition S a c d b ∧
        TetragonVertexCondition S a b d c ∧
        TetragonVertexCondition S a b c d :=
  Iff.rfl

/-- Simplification equivalence for `SatisfiesTetragonMetrizability`. -/
@[simp, grind =]
theorem satisfiesTetragonMetrizability_iff {X : Type*} {S : Metric.AngleSpace X} :
    SatisfiesTetragonMetrizability S ↔
      ∀ a b c d : X, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ¬ S.Collinear a b c → ¬ S.Collinear a b d → ¬ S.Collinear a c d → ¬ S.Collinear b c d →
        TetragonVertexCondition S b c d a ∧
        TetragonVertexCondition S a c d b ∧
        TetragonVertexCondition S a b d c ∧
        TetragonVertexCondition S a b c d :=
  Iff.rfl

/-- Pulling back an angle space along an injection preserves `SatisfiesTetragonMetrizability`. -/
theorem satisfiesTetragonMetrizability_pullback {V W : Type*} {S : Metric.AngleSpace W}
    (hmet : SatisfiesTetragonMetrizability S) (ι : V → W) (hι : Function.Injective ι) :
    SatisfiesTetragonMetrizability (S.pullback ι hι) := by
  intro a b c d hab hac had hbc hbd hcd h1 h2 h3 h4
  have hres := hmet (ι a) (ι b) (ι c) (ι d) (hι.ne hab) (hι.ne hac) (hι.ne had)
    (hι.ne hbc) (hι.ne hbd) (hι.ne hcd)
    (fun h ↦ h1 ((AngleSpace.pullback_collinear_iff hι).mpr h))
    (fun h ↦ h2 ((AngleSpace.pullback_collinear_iff hι).mpr h))
    (fun h ↦ h3 ((AngleSpace.pullback_collinear_iff hι).mpr h))
    (fun h ↦ h4 ((AngleSpace.pullback_collinear_iff hι).mpr h))
  simpa only [tetragonVertexCondition_iff, AngleSpace.pullback_angle] using hres

/-- Necessity of `TetragonVertexCondition` whenever `{a, b, d}`, `{b, c, d}`, and `{a, c, d}`
are non-collinear and `m` is Euclidean-compatible with `S`. -/
theorem tetragonVertexCondition_of_isEuclideanCompatible {X : Type*}
    {S : Metric.AngleSpace X} {m : MetricSpace X} (hm : S.IsEuclideanCompatibleMetric m)
    {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hnd_abd : ¬ S.Collinear a b d) (hnd_bcd : ¬ S.Collinear b c d)
    (hnd_acd : ¬ S.Collinear a c d) :
    TetragonVertexCondition S a b c d := by
  have hf := S.isAngleFunction
  obtain ⟨hs_abd, _⟩ := law_of_sines_trigon hm hab hbd had hnd_abd
  obtain ⟨hs_bcd, _⟩ := law_of_sines_trigon hm hbc hcd hbd hnd_bcd
  obtain ⟨hs_acd, _⟩ := law_of_sines_trigon hm hac hcd had hnd_acd
  have hsin_bad := sin_angle_pos_of_not_collinear hab.symm had.symm hbd
    (fun h ↦ hnd_abd h.perm_213)
  have hsin_abd := sin_angle_pos_of_not_collinear hab hbd.symm had hnd_abd
  have hsin_cbd := sin_angle_pos_of_not_collinear hbc.symm hbd.symm hcd
    (fun h ↦ hnd_bcd h.perm_213)
  have hsin_bcd := sin_angle_pos_of_not_collinear hbc hcd.symm hbd hnd_bcd
  have hsin_cad := sin_angle_pos_of_not_collinear hac.symm had.symm hcd
    (fun h ↦ hnd_acd h.perm_213)
  have hsin_acd := sin_angle_pos_of_not_collinear hac hcd.symm had hnd_acd
  rw [hf.comm had.symm hab.symm] at hs_abd
  rw [hf.comm hbd.symm hbc.symm] at hs_bcd
  rw [hf.comm had.symm hac.symm] at hs_acd
  have heq1 := (div_eq_div_iff hsin_bad.ne' hsin_abd.ne').mp hs_abd
  have heq2 := (div_eq_div_iff hsin_cbd.ne' hsin_bcd.ne').mp hs_bcd
  have heq3 := (div_eq_div_iff hsin_cad.ne' hsin_acd.ne').mp hs_acd
  have had_pos : 0 < @dist X m.toDist a d := (@dist_pos X m).mpr had
  have hbd_pos : 0 < @dist X m.toDist b d := (@dist_pos X m).mpr hbd
  have hcd_pos : 0 < @dist X m.toDist c d := (@dist_pos X m).mpr hcd
  rw [tetragonVertexCondition_iff]
  have hmul : (@dist X m.toDist a d * @dist X m.toDist b d * @dist X m.toDist c d) *
      (Real.sin (S.angle b a d) * Real.sin (S.angle c b d) * Real.sin (S.angle a c d)) =
      (@dist X m.toDist a d * @dist X m.toDist b d * @dist X m.toDist c d) *
      (Real.sin (S.angle c a d) * Real.sin (S.angle a b d) * Real.sin (S.angle b c d)) := by
    calc (@dist X m.toDist a d * @dist X m.toDist b d * @dist X m.toDist c d) *
          (Real.sin (S.angle b a d) * Real.sin (S.angle c b d) * Real.sin (S.angle a c d))
        = (@dist X m.toDist a d * Real.sin (S.angle b a d)) *
            (@dist X m.toDist b d * Real.sin (S.angle c b d)) *
            (@dist X m.toDist c d * Real.sin (S.angle a c d)) := by ring
      _ = (@dist X m.toDist b d * Real.sin (S.angle a b d)) *
            (@dist X m.toDist c d * Real.sin (S.angle b c d)) *
            (@dist X m.toDist a d * Real.sin (S.angle c a d)) := by rw [heq1, heq2, heq3]
      _ = (@dist X m.toDist a d * @dist X m.toDist b d * @dist X m.toDist c d) *
            (Real.sin (S.angle c a d) * Real.sin (S.angle a b d) * Real.sin (S.angle b c d)) := by
          ring
  exact mul_left_cancel₀ (by positivity) hmul

/-- **Metrizability Condition for Non-Degenerate Tetragons (`(EC3)`, `manuscript.tex:627-633`)**:
a four-element non-degenerate Euclidean angle space `S` admits a Euclidean-compatible metric if and
only if `SatisfiesTetragonMetrizability S` holds, and any two compatible metrics differ by a
positive scalar factor. -/
theorem exists_euclideanCompatible_metric_tetragon_iff {X : Type*} [Fintype X]
    (hcard : Fintype.card X = 4) (S : Metric.AngleSpace X) (heuc : S.IsEuclidean)
    (hnontriv : ∀ a b c : X, a ≠ b → b ≠ c → a ≠ c → ¬ S.Collinear a b c) :
    ((∃ m : MetricSpace X, S.IsEuclideanCompatibleMetric m) ↔
      SatisfiesTetragonMetrizability S) ∧
    ∀ m₁ m₂ : MetricSpace X,
      S.IsEuclideanCompatibleMetric m₁ → S.IsEuclideanCompatibleMetric m₂ →
        ∃ k : ℝ, 0 < k ∧ ∀ x y : X, @dist X m₂.toDist x y = k * @dist X m₁.toDist x y := by
  let e : Fin 4 ≃ X := (Fintype.equivFinOfCardEq hcard).symm
  let a : X := e 0
  let b : X := e 1
  let c : X := e 2
  let d : X := e 3
  have hab : a ≠ b := e.injective.ne (by decide)
  have hac : a ≠ c := e.injective.ne (by decide)
  have had : a ≠ d := e.injective.ne (by decide)
  have hbc : b ≠ c := e.injective.ne (by decide)
  have hbd : b ≠ d := e.injective.ne (by decide)
  have hcd : c ≠ d := e.injective.ne (by decide)
  have hnd_abc := hnontriv a b c hab hbc hac
  have hnd_abd := hnontriv a b d hab hbd had
  have hnd_acd := hnontriv a c d hac hcd had
  have hnd_bcd := hnontriv b c d hbc hcd hbd
  have hf := S.isAngleFunction
  have hiff : (∃ m : MetricSpace X, S.IsEuclideanCompatibleMetric m) ↔
      SatisfiesTetragonMetrizability S := by
    constructor
    · rintro ⟨m, hm⟩
      rw [satisfiesTetragonMetrizability_iff]
      intro a' b' c' d' ha'b' ha'c' ha'd' hb'c' hb'd' hc'd' hnd1 hnd2 hnd3 hnd4
      exact ⟨tetragonVertexCondition_of_isEuclideanCompatible hm
          hb'c' hb'd' ha'b'.symm hc'd' ha'c'.symm ha'd'.symm
          (fun h ↦ hnd1 h.perm_312) (fun h ↦ hnd3 h.perm_312) (fun h ↦ hnd2 h.perm_312),
        tetragonVertexCondition_of_isEuclideanCompatible hm
          ha'c' ha'd' ha'b' hc'd' hb'c'.symm hb'd'.symm
          (fun h ↦ hnd1 h.perm_132) (fun h ↦ hnd4 h.perm_312) (fun h ↦ hnd2 h.perm_132),
        tetragonVertexCondition_of_isEuclideanCompatible hm
          ha'b' ha'd' ha'c' hb'd' hb'c' hc'd'.symm hnd1
          (fun h ↦ hnd4 h.perm_132) (fun h ↦ hnd3 h.perm_132),
        tetragonVertexCondition_of_isEuclideanCompatible hm
          ha'b' ha'c' ha'd' hb'c' hb'd' hc'd' hnd2 hnd4 hnd3⟩
    · intro hmet
      obtain ⟨hva, hvb, _, hvd⟩ := (satisfiesTetragonMetrizability_iff.mp hmet)
        a b c d hab hac had hbc hbd hcd hnd_abc hnd_abd hnd_acd hnd_bcd
      have pos_sin : ∀ x y z : X, x ≠ y → y ≠ z → x ≠ z → 0 < Real.sin (S.angle x y z) :=
        fun x y z h1 h2 h3 ↦
          sin_angle_pos_of_not_collinear h1 h2.symm h3 (hnontriv x y z h1 h2 h3)
      let dad : ℝ := 1
      let dbd : ℝ := Real.sin (S.angle b a d) / Real.sin (S.angle a b d)
      let dab : ℝ := Real.sin (S.angle a d b) / Real.sin (S.angle a b d)
      let dcd : ℝ := Real.sin (S.angle c a d) / Real.sin (S.angle a c d)
      let dac : ℝ := Real.sin (S.angle a d c) / Real.sin (S.angle a c d)
      let dbc : ℝ := dbd * Real.sin (S.angle b d c) / Real.sin (S.angle b c d)
      let f_dist : X → X → ℝ :=
        fun x y ↦ fin4SymmVal dab dac dad dbc dbd dcd 0 (e.symm x) (e.symm y)
      have hsin_bad := pos_sin b a d hab.symm had hbd
      have hsin_abd := pos_sin a b d hab hbd had
      have hsin_adb := pos_sin a d b had hbd.symm hab
      have hsin_cad := pos_sin c a d hac.symm had hcd
      have hsin_acd := pos_sin a c d hac hcd had
      have hsin_adc := pos_sin a d c had hcd.symm hac
      have hsin_cbd := pos_sin c b d hbc.symm hbd hcd
      have hsin_bcd := pos_sin b c d hbc hcd hbd
      have hsin_bdc := pos_sin b d c hbd hcd.symm hbc
      have hsin_bac := pos_sin b a c hab.symm hac hbc
      have hsin_abc := pos_sin a b c hab hbc hac
      have hsin_acb := pos_sin a c b hac hbc.symm hab
      have hdad_pos : 0 < dad := zero_lt_one
      have hdbd_pos : 0 < dbd := div_pos hsin_bad hsin_abd
      have hdab_pos : 0 < dab := div_pos hsin_adb hsin_abd
      have hdcd_pos : 0 < dcd := div_pos hsin_cad hsin_acd
      have hdac_pos : 0 < dac := div_pos hsin_adc hsin_acd
      have hdbc_pos : 0 < dbc := div_pos (mul_pos hdbd_pos hsin_bdc) hsin_bcd
      have h_ad : f_dist a d = dad ∧ f_dist d a = dad := by simp [f_dist, a, d, fin4SymmVal]
      have h_bd : f_dist b d = dbd ∧ f_dist d b = dbd := by simp [f_dist, b, d, fin4SymmVal]
      have h_cd : f_dist c d = dcd ∧ f_dist d c = dcd := by simp [f_dist, c, d, fin4SymmVal]
      have h_ab : f_dist a b = dab ∧ f_dist b a = dab := by simp [f_dist, a, b, fin4SymmVal]
      have h_ac : f_dist a c = dac ∧ f_dist c a = dac := by simp [f_dist, a, c, fin4SymmVal]
      have h_bc : f_dist b c = dbc ∧ f_dist c b = dbc := by simp [f_dist, b, c, fin4SymmVal]
      have h_bcd_ratio : dcd = dbd * Real.sin (S.angle c b d) / Real.sin (S.angle b c d) := by
        have hv := tetragonVertexCondition_iff.mp hvd
        dsimp only [dcd, dbd]
        field_simp [hsin_acd.ne', hsin_abd.ne', hsin_bcd.ne'] at hv ⊢; linarith
      have h_abc_ratio1 : dab * Real.sin (S.angle c b a) = dac * Real.sin (S.angle b c a) := by
        have hv := tetragonVertexCondition_iff.mp hva
        dsimp only [dab, dac]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hsin_abd.ne' hsin_acd.ne',
          hf.comm had hbd, hf.comm had hcd, hf.comm hab hbd.symm, hf.comm hac hcd.symm]
        linarith
      have h_abc_ratio2 : dab * Real.sin (S.angle b a c) = dbc * Real.sin (S.angle a c b) := by
        have hv := tetragonVertexCondition_iff.mp hvb
        dsimp only [dab, dbc, dbd]
        rw [hf.comm hab.symm had.symm, hf.comm hbd hcd, hf.comm hbc hcd.symm,
          hf.comm hab.symm hac.symm]
        have hsin_dcb : Real.sin (S.angle d c b) ≠ 0 := by
          rw [← hf.comm hbc hcd.symm]; exact hsin_bcd.ne'
        field_simp [hsin_abd.ne', hsin_dcb] at *; linarith
      obtain ⟨hcos_bad, hcos_abd, hcos_adb⟩ :=
        law_of_cosines_triple_of_sin_ratios heuc hab hbd had
          (1 / Real.sin (S.angle a b d)) dab dbd dad
          (by dsimp only [dbd]; ring) (by dsimp only [dad]; field_simp [hsin_abd.ne'])
          (by dsimp only [dab]; ring)
      obtain ⟨hcos_cad, hcos_acd, hcos_adc⟩ :=
        law_of_cosines_triple_of_sin_ratios heuc hac hcd had
          (1 / Real.sin (S.angle a c d)) dac dcd dad
          (by dsimp only [dcd]; ring) (by dsimp only [dad]; field_simp [hsin_acd.ne'])
          (by dsimp only [dac]; ring)
      obtain ⟨hcos_cbd, hcos_bcd, hcos_bdc⟩ :=
        law_of_cosines_triple_of_sin_ratios heuc hbc hcd hbd
          (dbd / Real.sin (S.angle b c d)) dbc dcd dbd
          (by rw [h_bcd_ratio]; ring) (by field_simp [hsin_bcd.ne'])
          (by dsimp only [dbc]; ring)
      have hR_abc_ab : dab = (dab / Real.sin (S.angle a c b)) * Real.sin (S.angle a c b) := by
        field_simp [hsin_acb.ne']
      have hR_abc_ac : dac = (dab / Real.sin (S.angle a c b)) * Real.sin (S.angle a b c) := by
        have h1 := h_abc_ratio1; rw [hf.comm hbc.symm hab, hf.comm hbc hac] at h1
        rw [div_mul_eq_mul_div, eq_div_iff hsin_acb.ne']; linarith
      have hR_abc_bc : dbc = (dab / Real.sin (S.angle a c b)) * Real.sin (S.angle b a c) := by
        rw [div_mul_eq_mul_div, eq_div_iff hsin_acb.ne']; linarith [h_abc_ratio2]
      obtain ⟨hcos_bac, hcos_abc, hcos_acb⟩ :=
        law_of_cosines_triple_of_sin_ratios heuc hab hbc hac
          (dab / Real.sin (S.angle a c b)) dab dbc dac hR_abc_bc hR_abc_ac hR_abc_ab
      have hdist_self : ∀ x : X, f_dist x x = 0 := fun x ↦ by
        obtain ⟨i, rfl⟩ := e.surjective x; fin_cases i <;> simp [f_dist, fin4SymmVal]
      have hdist_comm : ∀ x y : X, f_dist x y = f_dist y x := fun x y ↦ by
        obtain ⟨i, rfl⟩ := e.surjective x; obtain ⟨j, rfl⟩ := e.surjective y
        fin_cases i <;> fin_cases j <;> simp [f_dist, fin4SymmVal]
      have hdist_nonneg : ∀ x y : X, 0 ≤ f_dist x y := fun x y ↦ by
        obtain ⟨i, rfl⟩ := e.surjective x; obtain ⟨j, rfl⟩ := e.surjective y
        fin_cases i <;> fin_cases j <;>
          simp [f_dist, fin4SymmVal, hdad_pos.le, hdbd_pos.le, hdab_pos.le, hdcd_pos.le,
            hdac_pos.le, hdbc_pos.le]
      have hdist_tri : ∀ x y z : X, f_dist x z ≤ f_dist x y + f_dist y z := by
        intro x y z
        by_cases hxy : x = y
        · subst hxy; simp [hdist_self]
        by_cases hyz : y = z
        · subst hyz; simp [hdist_self]
        by_cases hxz : x = z
        · subst hxz; rw [hdist_self]; exact add_nonneg (hdist_nonneg _ _) (hdist_nonneg _ _)
        rcases triple_mem_four_faces'
          (mem_four_of_card_eq_four' hcard hab hac had hbc hbd hcd x)
          (mem_four_of_card_eq_four' hcard hab hac had hbc hbd hcd y)
          (mem_four_of_card_eq_four' hcard hab hac had hbc hbd hcd z) hxy hyz hxz with
          ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
        · exact triangle_ineq_on_triple f_dist hdist_comm hab hbc hac hnd_abc
            (by rw [h_ac.1]; exact hdac_pos) (by rw [h_ab.1]; exact hdab_pos)
            (by rw [h_bc.1]; exact hdbc_pos) (by rw [h_bc.1, h_ab.1, h_ac.1]; exact hcos_bac)
            (by rw [h_ac.1, h_ab.1, h_bc.1]; exact hcos_abc)
            (by rw [h_ab.1, h_ac.1, h_bc.1]; exact hcos_acb) hx hy hz hxy hyz hxz
        · exact triangle_ineq_on_triple f_dist hdist_comm hab hbd had hnd_abd
            (by rw [h_ad.1]; exact hdad_pos) (by rw [h_ab.1]; exact hdab_pos)
            (by rw [h_bd.1]; exact hdbd_pos) (by rw [h_bd.1, h_ab.1, h_ad.1]; exact hcos_bad)
            (by rw [h_ad.1, h_ab.1, h_bd.1]; exact hcos_abd)
            (by rw [h_ab.1, h_ad.1, h_bd.1]; exact hcos_adb) hx hy hz hxy hyz hxz
        · exact triangle_ineq_on_triple f_dist hdist_comm hac hcd had hnd_acd
            (by rw [h_ad.1]; exact hdad_pos) (by rw [h_ac.1]; exact hdac_pos)
            (by rw [h_cd.1]; exact hdcd_pos) (by rw [h_cd.1, h_ac.1, h_ad.1]; exact hcos_cad)
            (by rw [h_ad.1, h_ac.1, h_cd.1]; exact hcos_acd)
            (by rw [h_ac.1, h_ad.1, h_cd.1]; exact hcos_adc) hx hy hz hxy hyz hxz
        · exact triangle_ineq_on_triple f_dist hdist_comm hbc hcd hbd hnd_bcd
            (by rw [h_bd.1]; exact hdbd_pos) (by rw [h_bc.1]; exact hdbc_pos)
            (by rw [h_cd.1]; exact hdcd_pos) (by rw [h_cd.1, h_bc.1, h_bd.1]; exact hcos_cbd)
            (by rw [h_bd.1, h_bc.1, h_cd.1]; exact hcos_bcd)
            (by rw [h_bc.1, h_bd.1, h_cd.1]; exact hcos_bdc) hx hy hz hxy hyz hxz
      let m : MetricSpace X :=
        { dist := f_dist, dist_self := hdist_self, dist_comm := hdist_comm,
          dist_triangle := hdist_tri,
          eq_of_dist_eq_zero := by
            intro x y hxy
            obtain ⟨i, rfl⟩ := e.surjective x; obtain ⟨j, rfl⟩ := e.surjective y
            fin_cases i <;> fin_cases j <;> simp [f_dist, fin4SymmVal] at hxy <;>
              first | rfl | linarith }
      refine ⟨m, (AngleSpace.isEuclideanCompatibleMetric_iff (S := S) (m := m)).mpr ?_⟩
      intro u v w huv hwv
      change f_dist u w ^ 2 = f_dist v u ^ 2 + f_dist v w ^ 2 -
        2 * f_dist v u * f_dist v w * Real.cos (S.angle u v w)
      by_cases huw : u = w
      · subst huw; rw [(hf.eq_zero_iff huv huv).mpr (Or.inl rfl), Real.cos_zero, hdist_self]; ring
      · rcases triple_mem_four_faces'
          (mem_four_of_card_eq_four' hcard hab hac had hbc hbd hcd u)
          (mem_four_of_card_eq_four' hcard hab hac had hbc hbd hcd v)
          (mem_four_of_card_eq_four' hcard hab hac had hbc hbd hcd w)
          huv hwv.symm huw with
          ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩
        · exact euclidean_compat_on_triple f_dist hdist_comm hab hbc hac
            (by rw [h_bc.1, h_ab.1, h_ac.1]; exact hcos_bac)
            (by rw [h_ac.1, h_ab.1, h_bc.1]; exact hcos_abc)
            (by rw [h_ab.1, h_ac.1, h_bc.1]; exact hcos_acb) hu hv hw huv hwv huw
        · exact euclidean_compat_on_triple f_dist hdist_comm hab hbd had
            (by rw [h_bd.1, h_ab.1, h_ad.1]; exact hcos_bad)
            (by rw [h_ad.1, h_ab.1, h_bd.1]; exact hcos_abd)
            (by rw [h_ab.1, h_ad.1, h_bd.1]; exact hcos_adb) hu hv hw huv hwv huw
        · exact euclidean_compat_on_triple f_dist hdist_comm hac hcd had
            (by rw [h_cd.1, h_ac.1, h_ad.1]; exact hcos_cad)
            (by rw [h_ad.1, h_ac.1, h_cd.1]; exact hcos_acd)
            (by rw [h_ac.1, h_ad.1, h_cd.1]; exact hcos_adc) hu hv hw huv hwv huw
        · exact euclidean_compat_on_triple f_dist hdist_comm hbc hcd hbd
            (by rw [h_cd.1, h_bc.1, h_bd.1]; exact hcos_cbd)
            (by rw [h_bd.1, h_bc.1, h_cd.1]; exact hcos_bcd)
            (by rw [h_bc.1, h_bd.1, h_cd.1]; exact hcos_bdc) hu hv hw huv hwv huw
  refine ⟨hiff, ?_⟩
  intro m₁ m₂ hm₁ hm₂
  let k : ℝ := @dist X m₂.toDist a d / @dist X m₁.toDist a d
  have had₁ : 0 < @dist X m₁.toDist a d := (@dist_pos X m₁).mpr had
  have had₂ : 0 < @dist X m₂.toDist a d := (@dist_pos X m₂).mpr had
  refine ⟨k, div_pos had₂ had₁, ?_⟩
  have hk_ad : @dist X m₂.toDist a d = k * @dist X m₁.toDist a d := by
    dsimp only [k]; rw [div_mul_cancel₀ _ had₁.ne']
  obtain ⟨hk_bd, hk_ba⟩ := dist_scale_of_trigon hm₁ hm₂ hab.symm had hbd
    (fun h ↦ hnd_abd h.perm_213) hk_ad
  have hk_ab : @dist X m₂.toDist a b = k * @dist X m₁.toDist a b := by
    rwa [@dist_comm X m₂.toPseudoMetricSpace b a, @dist_comm X m₁.toPseudoMetricSpace b a] at hk_ba
  obtain ⟨hk_cd, hk_ca⟩ := dist_scale_of_trigon hm₁ hm₂ hac.symm had hcd
    (fun h ↦ hnd_acd h.perm_213) hk_ad
  have hk_ac : @dist X m₂.toDist a c = k * @dist X m₁.toDist a c := by
    rwa [@dist_comm X m₂.toPseudoMetricSpace c a, @dist_comm X m₁.toPseudoMetricSpace c a] at hk_ca
  obtain ⟨_, hk_bc⟩ := dist_scale_of_trigon hm₁ hm₂ hbc hcd hbd hnd_bcd hk_cd
  exact dist_eq_mul_of_four_points' hcard hab hac had hbc hbd hcd m₁ m₂ k
    hk_ab hk_ac hk_ad hk_bc hk_bd hk_cd

private lemma exists_unique_metric_fin4_of_equiv {X Y : Type*} (e : X ≃ Y)
    {S : Metric.AngleSpace X} {T : Metric.AngleSpace Y}
    (hang : ∀ x y z : X, x ≠ y → z ≠ y → T.angle (e x) (e y) (e z) = S.angle x y z)
    (hex : ∃ m : MetricSpace Y, T.IsEuclideanCompatibleMetric m)
    (huniq : ∀ m₁ m₂ : MetricSpace Y,
      T.IsEuclideanCompatibleMetric m₁ → T.IsEuclideanCompatibleMetric m₂ →
        ∃ k : ℝ, 0 < k ∧ ∀ u v : Y, @dist Y m₂.toDist u v = k * @dist Y m₁.toDist u v) :
    (∃ m : MetricSpace X, S.IsEuclideanCompatibleMetric m) ∧
    ∀ m₁ m₂ : MetricSpace X,
      S.IsEuclideanCompatibleMetric m₁ → S.IsEuclideanCompatibleMetric m₂ →
        ∃ k : ℝ, 0 < k ∧ ∀ x y : X, @dist X m₂.toDist x y = k * @dist X m₁.toDist x y := by
  refine ⟨?_, ?_⟩
  · obtain ⟨m, hm⟩ := hex
    refine ⟨MetricSpace.induced e e.injective m, ?_⟩
    rw [AngleSpace.isEuclideanCompatibleMetric_iff]
    intro b a c hba hca
    have h1 := (AngleSpace.isEuclideanCompatibleMetric_iff.mp hm)
      (e.injective.ne hba) (e.injective.ne hca)
    rw [hang b a c hba hca] at h1
    exact h1
  · intro m₁ m₂ hm₁ hm₂
    let m₁' : MetricSpace Y := MetricSpace.induced e.symm e.symm.injective m₁
    let m₂' : MetricSpace Y := MetricSpace.induced e.symm e.symm.injective m₂
    have hm₁' : T.IsEuclideanCompatibleMetric m₁' := by
      rw [AngleSpace.isEuclideanCompatibleMetric_iff]
      intro u v w huv hwv
      have h1 := (AngleSpace.isEuclideanCompatibleMetric_iff.mp hm₁)
        (e.symm.injective.ne huv) (e.symm.injective.ne hwv)
      have heq : T.angle u v w = S.angle (e.symm u) (e.symm v) (e.symm w) := by
        have h := hang (e.symm u) (e.symm v) (e.symm w)
          (e.symm.injective.ne huv) (e.symm.injective.ne hwv)
        simpa using h
      rw [heq]; exact h1
    have hm₂' : T.IsEuclideanCompatibleMetric m₂' := by
      rw [AngleSpace.isEuclideanCompatibleMetric_iff]
      intro u v w huv hwv
      have h1 := (AngleSpace.isEuclideanCompatibleMetric_iff.mp hm₂)
        (e.symm.injective.ne huv) (e.symm.injective.ne hwv)
      have heq : T.angle u v w = S.angle (e.symm u) (e.symm v) (e.symm w) := by
        have h := hang (e.symm u) (e.symm v) (e.symm w)
          (e.symm.injective.ne huv) (e.symm.injective.ne hwv)
        simpa using h
      rw [heq]; exact h1
    obtain ⟨k, hk_pos, hk_eq⟩ := huniq m₁' m₂' hm₁' hm₂'
    refine ⟨k, hk_pos, fun x y ↦ ?_⟩
    have h := hk_eq (e x) (e y)
    change @dist X m₂.toDist (e.symm (e x)) (e.symm (e y)) =
      k * @dist X m₁.toDist (e.symm (e x)) (e.symm (e y)) at h
    simpa only [Equiv.symm_apply_apply] using h

/-- **Four-point subset metrizability (non-degenerate case)**: inside any Euclidean angle space
`S` satisfying `SatisfiesTetragonMetrizability S`, the pullback on any four non-collinear points
admits a unique Euclidean-compatible metric up to positive scaling. -/
theorem exists_unique_metric_fin4_of_nondegenerate {X : Type*} {S : Metric.AngleSpace X}
    (heuc : S.IsEuclidean) (hmet : SatisfiesTetragonMetrizability S)
    {x : Fin 4 → X} (hinj : Function.Injective x)
    (hnd : ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → ¬ S.Collinear (x i) (x j) (x k)) :
    (∃ m : MetricSpace (Fin 4), (S.pullback x hinj).IsEuclideanCompatibleMetric m) ∧
    ∀ m₁ m₂ : MetricSpace (Fin 4),
      (S.pullback x hinj).IsEuclideanCompatibleMetric m₁ →
      (S.pullback x hinj).IsEuclideanCompatibleMetric m₂ →
        ∃ k : ℝ, 0 < k ∧
          ∀ i j : Fin 4, @dist (Fin 4) m₂.toDist i j = k * @dist (Fin 4) m₁.toDist i j := by
  have heuc4 := AngleSpace.isEuclidean_pullback heuc x hinj
  have hmet4 := satisfiesTetragonMetrizability_pullback hmet x hinj
  have hnd4 : ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → ¬ (S.pullback x hinj).Collinear i j k :=
    fun i j k hij hjk hik hcol ↦
      hnd i j k hij hjk hik ((AngleSpace.pullback_collinear_iff hinj).mp hcol)
  have hres := exists_euclideanCompatible_metric_tetragon_iff
    (Fintype.card_fin 4) (S.pullback x hinj) heuc4 hnd4
  exact ⟨hres.1.mpr hmet4, hres.2⟩

private lemma not_collinear_other_triples_of_not_all_collinear {X : Type*}
    {S : Metric.AngleSpace X} {x : Fin 4 → X} (hinj : Function.Injective x)
    (hnotall : ∃ i j k : Fin 4, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ¬ S.Collinear (x i) (x j) (x k))
    {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcol : S.Collinear (x a) (x b) (x c)) :
    ¬ S.Collinear (x a) (x b) (x d) ∧
    ¬ S.Collinear (x a) (x c) (x d) ∧
    ¬ S.Collinear (x b) (x c) (x d) := by
  obtain ⟨i, j, k, hij, hjk, hik, hnd_ijk⟩ := hnotall
  have hstrong : ∀ {u v w : Fin 4}, u ≠ v → v ≠ w → u ≠ w →
      S.Collinear (x a) (x b) (x c) → S.Collinear (x u) (x v) (x w) →
      ({u, v, w} : Set (Fin 4)) ≠ {a, b, c} → False := by
    intro u v w huv hvw huw hcol1 hcol2 hne
    have h4 : ∀ t : Fin 4, t = a ∨ t = b ∨ t = c ∨ t = d :=
      mem_four_of_card_eq_four' (Fintype.card_fin 4) hab hac had hbc hbd hcd
    have h4_ne_d : ∀ t : Fin 4, t ≠ d → t ∈ ({a, b, c} : Set (Fin 4)) := fun t htd ↦ by
      rcases h4 t with rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · exact absurd rfl htd
    have h_two : ∃ r s : Fin 4, r ≠ s ∧
        r ∈ ({a, b, c} : Set (Fin 4)) ∧ r ∈ ({u, v, w} : Set (Fin 4)) ∧
        s ∈ ({a, b, c} : Set (Fin 4)) ∧ s ∈ ({u, v, w} : Set (Fin 4)) := by
      by_cases hud : u = d
      · exact ⟨v, w, hvw, h4_ne_d v (fun h ↦ huv (hud.trans h.symm)), by simp,
          h4_ne_d w (fun h ↦ huw (hud.trans h.symm)), by simp⟩
      · by_cases hvd : v = d
        · exact ⟨u, w, huw, h4_ne_d u hud, by simp,
            h4_ne_d w (fun h ↦ hvw (hvd.trans h.symm)), by simp⟩
        · exact ⟨u, v, huv, h4_ne_d u hud, by simp, h4_ne_d v hvd, by simp⟩
    obtain ⟨r, s, hrs, hr1, hr2, hs1, hs2⟩ := h_two
    have extract_bet : ∀ {p q t : X}, S.Collinear p q t →
        ∃ r₁ r₂ r₃ : X, S.between r₁ r₂ r₃ ∧ ({r₁, r₂, r₃} : Set X) = {p, q, t} := by
      intro p q t hc
      rcases S.collinear_iff.mp hc with h | h | h
      · exact ⟨q, p, t, h, by ext z; simp; tauto⟩
      · exact ⟨p, q, t, h, rfl⟩
      · exact ⟨p, t, q, h, by ext z; simp; tauto⟩
    obtain ⟨p₁, p₂, p₃, hp, hpset⟩ := extract_bet hcol1
    obtain ⟨q₁, q₂, q₃, hq, hqset⟩ := extract_bet hcol2
    have hmem1 : ∀ t ∈ ({a, b, c} : Set (Fin 4)), x t ∈ ({p₁, p₂, p₃} : Set X) := by
      intro t ht; rw [hpset]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
      rcases ht with rfl | rfl | rfl <;> simp
    have hmem2 : ∀ t ∈ ({u, v, w} : Set (Fin 4)), x t ∈ ({q₁, q₂, q₃} : Set X) := by
      intro t ht; rw [hqset]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
      rcases ht with rfl | rfl | rfl <;> simp
    have hd_in_uvw : d ∈ ({u, v, w} : Set (Fin 4)) := by
      by_contra hdn
      apply hne
      have hu' : u ∈ ({a, b, c} : Finset (Fin 4)) := by
        simpa using h4_ne_d u (fun h ↦ hdn (h ▸ by simp))
      have hv' : v ∈ ({a, b, c} : Finset (Fin 4)) := by
        simpa using h4_ne_d v (fun h ↦ hdn (h ▸ by simp))
      have hw' : w ∈ ({a, b, c} : Finset (Fin 4)) := by
        simpa using h4_ne_d w (fun h ↦ hdn (h ▸ by simp))
      have hsub : ({u, v, w} : Finset (Fin 4)) ⊆ {a, b, c} := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hcard_uvw : ({u, v, w} : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
          simp [huv, huw, hvw]
      have hcard_abc : ({a, b, c} : Finset (Fin 4)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two))
      have hfeq := Finset.eq_of_subset_of_card_le hsub (by omega)
      ext z
      simpa using Finset.ext_iff.mp hfeq z
    have hmem_all : ∀ t : Fin 4, x t ∈ ({p₁, p₂, p₃, q₁, q₂, q₃} : Set X) := by
      intro t
      have lift1 : ∀ z, z ∈ ({p₁, p₂, p₃} : Set X) →
          z ∈ ({p₁, p₂, p₃, q₁, q₂, q₃} : Set X) := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
        rcases hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      have lift2 : ∀ z, z ∈ ({q₁, q₂, q₃} : Set X) →
          z ∈ ({p₁, p₂, p₃, q₁, q₂, q₃} : Set X) := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
        rcases hz with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      rcases h4 t with ht | ht | ht | ht
      · rw [ht]; exact lift1 _ (hmem1 a (by simp))
      · rw [ht]; exact lift1 _ (hmem1 b (by simp))
      · rw [ht]; exact lift1 _ (hmem1 c (by simp))
      · rw [ht]; exact lift2 _ (hmem2 d hd_in_uvw)
    exact hnd_ijk ((S.collinear_def _ _ _).mpr
      (S.isStrongBetweenness.strong_trans hp hq (x r) (x s) (hinj.ne hrs)
        (hmem1 r hr1) (hmem2 r hr2) (hmem1 s hs1) (hmem2 s hs2)
        (x i) (x j) (x k) (hinj.ne hij) (hinj.ne hjk) (hinj.ne hik)
        (hmem_all i) (hmem_all j) (hmem_all k)))
  refine ⟨fun h ↦ hstrong hab hbd had hcol h ?_, fun h ↦ hstrong hac hcd had hcol h ?_,
    fun h ↦ hstrong hbc hcd hbd hcol h ?_⟩ <;>
    intro hset
  · have hd : d ∈ ({a, b, c} : Set (Fin 4)) := hset ▸ by simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl <;> first | exact had rfl | exact hbd rfl | exact hcd rfl
  · have hd : d ∈ ({a, b, c} : Set (Fin 4)) := hset ▸ by simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl <;> first | exact had rfl | exact hbd rfl | exact hcd rfl
  · have hd : d ∈ ({a, b, c} : Set (Fin 4)) := hset ▸ by simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl <;> first | exact had rfl | exact hbd rfl | exact hcd rfl

private lemma fin4_equiv_of_distinct {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ e : Fin 4 ≃ Fin 4, e 0 = a ∧ e 1 = b ∧ e 2 = c ∧ e 3 = d := by
  let f : Fin 4 → Fin 4 := ![a, b, c, d]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij (by simpa [f] using hab) |
        exact absurd hij (by simpa [f] using hab.symm) |
        exact absurd hij (by simpa [f] using hac) |
        exact absurd hij (by simpa [f] using hac.symm) |
        exact absurd hij (by simpa [f] using had) |
        exact absurd hij (by simpa [f] using had.symm) |
        exact absurd hij (by simpa [f] using hbc) |
        exact absurd hij (by simpa [f] using hbc.symm) |
        exact absurd hij (by simpa [f] using hbd) |
        exact absurd hij (by simpa [f] using hbd.symm) |
        exact absurd hij (by simpa [f] using hcd) |
        exact absurd hij (by simpa [f] using hcd.symm)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl⟩

/-- **Unified four-point subset metrizability**: inside any Euclidean angle space `S` satisfying
`SatisfiesSecondAxiomOfCollinearity S` and `SatisfiesTetragonMetrizability S`, the pullback on any
four-point configuration `x : Fin 4 → X` containing at least one non-collinear triple admits a
unique Euclidean-compatible metric up to positive scaling. -/
theorem exists_unique_metric_fin4_of_not_all_collinear {X : Type*} {S : Metric.AngleSpace X}
    (heuc : S.IsEuclidean) (hsac : SatisfiesSecondAxiomOfCollinearity S)
    (hmet : SatisfiesTetragonMetrizability S) {x : Fin 4 → X} (hinj : Function.Injective x)
    (hnotall : ∃ i j k : Fin 4, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ¬ S.Collinear (x i) (x j) (x k)) :
    (∃ m : MetricSpace (Fin 4), (S.pullback x hinj).IsEuclideanCompatibleMetric m) ∧
    ∀ m₁ m₂ : MetricSpace (Fin 4),
      (S.pullback x hinj).IsEuclideanCompatibleMetric m₁ →
      (S.pullback x hinj).IsEuclideanCompatibleMetric m₂ →
        ∃ k : ℝ, 0 < k ∧
          ∀ i j : Fin 4, @dist (Fin 4) m₂.toDist i j = k * @dist (Fin 4) m₁.toDist i j := by
  by_cases hnd : ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → ¬ S.Collinear (x i) (x j) (x k)
  · exact exists_unique_metric_fin4_of_nondegenerate heuc hmet hinj hnd
  · push Not at hnd
    obtain ⟨i, j, k, hij, hjk, hik, hcol_ijk⟩ := hnd
    have hex_bet : ∃ a b c d : Fin 4, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        S.between (x a) (x b) (x c) := by
      have h4 : ∃ l : Fin 4, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
        fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
      obtain ⟨l, hli, hlj, hlk⟩ := h4
      rcases S.collinear_iff.mp hcol_ijk with h | h | h
      · exact ⟨j, i, k, l, hij.symm, hjk, hlj.symm, hik, hli.symm, hlk.symm, h⟩
      · exact ⟨i, j, k, l, hij, hik, hli.symm, hjk, hlj.symm, hlk.symm, h⟩
      · exact ⟨i, k, j, l, hik, hij, hli.symm, hjk.symm, hlk.symm, hlj.symm, h⟩
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, habc⟩ := hex_bet
    have hcol_abc : S.Collinear (x a) (x b) (x c) := S.collinear_iff.mpr (Or.inr (Or.inl habc))
    obtain ⟨hnd_abd, hnd_acd, hnd_bcd⟩ :=
      not_collinear_other_triples_of_not_all_collinear hinj hnotall hab hac had hbc hbd hcd hcol_abc
    obtain ⟨e, he0, he1, he2, he3⟩ := fin4_equiv_of_distinct hab hac had hbc hbd hcd
    let y : Fin 4 → X := ![x a, x b, x c, x d]
    have hyinj : Function.Injective y := by
      have hy_eq : y = x ∘ e := by
        ext t; fin_cases t <;> simp [y, he0, he1, he2, he3]
      rw [hy_eq]; exact hinj.comp e.injective
    have hdeg := exists_unique_metric_fin4_of_degenerate heuc hsac habc
      hnd_abd hnd_acd hnd_bcd hyinj
    refine exists_unique_metric_fin4_of_equiv e.symm (fun p q r _ _ ↦ ?_)
      hdeg.1 hdeg.2
    have hy_e : ∀ t : Fin 4, ![x a, x b, x c, x d] (e.symm t) = x t := by
      intro t
      have h1 : (![x a, x b, x c, x d] : Fin 4 → X) = x ∘ e := by
        ext s; fin_cases s <;> simp [he0, he1, he2, he3]
      rw [h1]; simp
    simp only [AngleSpace.pullback_angle]
    rw [hy_e, hy_e, hy_e]

end NonDegenerateTetragons

end Papers.arxiv_2011_12152

end
