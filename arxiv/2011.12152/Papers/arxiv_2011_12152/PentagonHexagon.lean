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
public import Papers.arxiv_2011_12152.TetragonMetrizability
public import Papers.arxiv_2011_12152.PropagatedDist
public import Mathlib.Data.Fin.Basic

/-!
# Section 3 (Part IIIb): Pentagon, Hexagon, and Gluing Prerequisites

Internal gluing primitives supporting the proof of Theorem  (`manuscript.tex:380`,
Claims 1–3 at `manuscript.tex:483-595`) of Prieto-Martínez (`arXiv:2011.12152v3`), using standard
Lean axioms:

1. **Global compatibility conditions**:
   - `PentagonCondition` and `HexagonCondition` (cyclic sine-ratio invariants on 5- and 6-point
     configurations).
   - `SatisfiesGlobalCompatibilityI` (global consistency of `propagatedDist`),
     `SatisfiesGlobalCompatibilityII`, and `SatisfiesGlobalCompatibility`, with pullback invariance.
2. **Metric scaling, triple gluing, and necessity**:
   - `scaleMetric` / `exists_rescaled_euclideanCompatibleMetric` and
     `metricSpace_of_local_triple_compat`: general gluing criterion from local 3-point
     Euclidean-compatible metrics.
   - `collinear_insert_of_collinear_pair`: extending collinearity lines across new points.
   - `pentagonCondition_of_isEuclideanCompatible` and `hexagonCondition_of_isEuclideanCompatible`:
     necessity of the pentagon and hexagon sine identities for any Euclidean-compatible metric.
   - Pullback and edge-matching helpers for finite metrizability proofs.
-/

public section

namespace Papers.arxiv_2011_12152

open Metric

/-! ### Pentagon, Hexagon, and Global Compatibility Definitions -/

section GlobalCompatibilityDefs

/-- **Pentagon Condition**:
`sin(∠DAE) · sin(∠ABD) · sin(∠ACB) · sin(∠ADC) · sin(∠CED) =`
`sin(∠CAD) · sin(∠ABC) · sin(∠DCE) · sin(∠ADB) · sin(∠AED)`. -/
def PentagonCondition {X : Type*} (S : Metric.AngleSpace X) (A B C D E : X) : Prop :=
  Real.sin (S.angle D A E) * Real.sin (S.angle A B D) * Real.sin (S.angle A C B) *
      Real.sin (S.angle A D C) * Real.sin (S.angle C E D) =
    Real.sin (S.angle C A D) * Real.sin (S.angle A B C) * Real.sin (S.angle D C E) *
      Real.sin (S.angle A D B) * Real.sin (S.angle A E D)

/-- Unfolding characterization of `PentagonCondition`. -/
theorem pentagonCondition_def {X : Type*} (S : Metric.AngleSpace X) (A B C D E : X) :
    PentagonCondition S A B C D E ↔
      Real.sin (S.angle D A E) * Real.sin (S.angle A B D) * Real.sin (S.angle A C B) *
          Real.sin (S.angle A D C) * Real.sin (S.angle C E D) =
        Real.sin (S.angle C A D) * Real.sin (S.angle A B C) * Real.sin (S.angle D C E) *
          Real.sin (S.angle A D B) * Real.sin (S.angle A E D) :=
  Iff.rfl

/-- Simplification equivalence for `PentagonCondition`. -/
@[simp, grind =]
theorem pentagonCondition_iff {X : Type*} {S : Metric.AngleSpace X} {A B C D E : X} :
    PentagonCondition S A B C D E ↔
      Real.sin (S.angle D A E) * Real.sin (S.angle A B D) * Real.sin (S.angle A C B) *
          Real.sin (S.angle A D C) * Real.sin (S.angle C E D) =
        Real.sin (S.angle C A D) * Real.sin (S.angle A B C) * Real.sin (S.angle D C E) *
          Real.sin (S.angle A D B) * Real.sin (S.angle A E D) :=
  Iff.rfl

/-- **Hexagon Condition**:
`sin(∠EAF) · sin(∠ABE) · sin(∠ACB) · sin(∠CDA) · sin(∠CED) · sin(∠EFC) =`
`sin(∠CAD) · sin(∠ABC) · sin(∠ECF) · sin(∠CDE) · sin(∠AEB) · sin(∠EFA)`. -/
def HexagonCondition {X : Type*} (S : Metric.AngleSpace X) (A B C D E F : X) : Prop :=
  Real.sin (S.angle E A F) * Real.sin (S.angle A B E) * Real.sin (S.angle A C B) *
      Real.sin (S.angle C D A) * Real.sin (S.angle C E D) * Real.sin (S.angle E F C) =
    Real.sin (S.angle C A D) * Real.sin (S.angle A B C) * Real.sin (S.angle E C F) *
      Real.sin (S.angle C D E) * Real.sin (S.angle A E B) * Real.sin (S.angle E F A)

/-- Unfolding characterization of `HexagonCondition`. -/
theorem hexagonCondition_def {X : Type*} (S : Metric.AngleSpace X) (A B C D E F : X) :
    HexagonCondition S A B C D E F ↔
      Real.sin (S.angle E A F) * Real.sin (S.angle A B E) * Real.sin (S.angle A C B) *
          Real.sin (S.angle C D A) * Real.sin (S.angle C E D) * Real.sin (S.angle E F C) =
        Real.sin (S.angle C A D) * Real.sin (S.angle A B C) * Real.sin (S.angle E C F) *
          Real.sin (S.angle C D E) * Real.sin (S.angle A E B) * Real.sin (S.angle E F A) :=
  Iff.rfl

/-- Simplification equivalence for `HexagonCondition`. -/
@[simp, grind =]
theorem hexagonCondition_iff {X : Type*} {S : Metric.AngleSpace X} {A B C D E F : X} :
    HexagonCondition S A B C D E F ↔
      Real.sin (S.angle E A F) * Real.sin (S.angle A B E) * Real.sin (S.angle A C B) *
          Real.sin (S.angle C D A) * Real.sin (S.angle C E D) * Real.sin (S.angle E F C) =
        Real.sin (S.angle C A D) * Real.sin (S.angle A B C) * Real.sin (S.angle E C F) *
          Real.sin (S.angle C D E) * Real.sin (S.angle A E B) * Real.sin (S.angle E F A) :=
  Iff.rfl

/-- **Global Compatibility Condition (Form (i))**:
for every `A ≠ B`, `A' ≠ B'`, and `C, D` such that `{A, B, C, D}`, `{A, B, A', B'}`, and
`{A', B', C, D}` each satisfy `NotAllCollinear4`, propagating `λ` from `(A, B)` to `(A', B')` and
then to `(C, D)` agrees with propagating directly from `(A, B)` to `(C, D)`. -/
def SatisfiesGlobalCompatibilityI {X : Type*} (S : Metric.AngleSpace X) : Prop :=
  ∀ (A B A' B' C D : X) (lam : ℝ),
    A ≠ B → A' ≠ B' →
    NotAllCollinear4 S A B C D →
    NotAllCollinear4 S A B A' B' →
    NotAllCollinear4 S A' B' C D →
    propagatedDist S A' B' (propagatedDist S A B lam A' B') C D =
      propagatedDist S A B lam C D

/-- Unfolding characterization of `SatisfiesGlobalCompatibilityI`. -/
theorem satisfiesGlobalCompatibilityI_def {X : Type*} (S : Metric.AngleSpace X) :
    SatisfiesGlobalCompatibilityI S ↔
      ∀ (A B A' B' C D : X) (lam : ℝ),
        A ≠ B → A' ≠ B' →
        NotAllCollinear4 S A B C D →
        NotAllCollinear4 S A B A' B' →
        NotAllCollinear4 S A' B' C D →
        propagatedDist S A' B' (propagatedDist S A B lam A' B') C D =
          propagatedDist S A B lam C D :=
  Iff.rfl

/-- Simplification equivalence for `SatisfiesGlobalCompatibilityI`. -/
@[simp, grind =]
theorem satisfiesGlobalCompatibilityI_iff {X : Type*} {S : Metric.AngleSpace X} :
    SatisfiesGlobalCompatibilityI S ↔
      ∀ (A B A' B' C D : X) (lam : ℝ),
        A ≠ B → A' ≠ B' →
        NotAllCollinear4 S A B C D →
        NotAllCollinear4 S A B A' B' →
        NotAllCollinear4 S A' B' C D →
        propagatedDist S A' B' (propagatedDist S A B lam A' B') C D =
          propagatedDist S A B lam C D :=
  Iff.rfl

/-- **Global Compatibility Condition (Form (ii))**:
`PentagonCondition` holds for every ordering of every non-degenerate pentagon in `S`, and
`HexagonCondition` holds for every ordering of every non-degenerate hexagon in `S`. -/
def SatisfiesGlobalCompatibilityII {X : Type*} (S : Metric.AngleSpace X) : Prop :=
  (∀ x : Fin 5 → X, S.IsNonDegeneratePolygon x →
    PentagonCondition S (x 0) (x 1) (x 2) (x 3) (x 4)) ∧
  (∀ x : Fin 6 → X, S.IsNonDegeneratePolygon x →
    HexagonCondition S (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))

/-- Unfolding characterization of `SatisfiesGlobalCompatibilityII`. -/
theorem satisfiesGlobalCompatibilityII_def {X : Type*} (S : Metric.AngleSpace X) :
    SatisfiesGlobalCompatibilityII S ↔
      (∀ x : Fin 5 → X, S.IsNonDegeneratePolygon x →
        PentagonCondition S (x 0) (x 1) (x 2) (x 3) (x 4)) ∧
      (∀ x : Fin 6 → X, S.IsNonDegeneratePolygon x →
        HexagonCondition S (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :=
  Iff.rfl

/-- Simplification equivalence for `SatisfiesGlobalCompatibilityII`. -/
@[simp, grind =]
theorem satisfiesGlobalCompatibilityII_iff {X : Type*} {S : Metric.AngleSpace X} :
    SatisfiesGlobalCompatibilityII S ↔
      (∀ x : Fin 5 → X, S.IsNonDegeneratePolygon x →
        PentagonCondition S (x 0) (x 1) (x 2) (x 3) (x 4)) ∧
      (∀ x : Fin 6 → X, S.IsNonDegeneratePolygon x →
        HexagonCondition S (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :=
  Iff.rfl

/-- **Global Compatibility Condition** supporting the gluing construction for .
-/
abbrev SatisfiesGlobalCompatibility {X : Type*} (S : Metric.AngleSpace X) : Prop :=
  SatisfiesGlobalCompatibilityII S

/-- Pullback invariance of `SatisfiesGlobalCompatibilityI`. -/
theorem satisfiesGlobalCompatibilityI_pullback {V W : Type*} {S : Metric.AngleSpace W}
    (hg : SatisfiesGlobalCompatibilityI S) (ι : V → W) (hι : Function.Injective ι) :
    SatisfiesGlobalCompatibilityI (S.pullback ι hι) := by
  intro A B A' B' C D lam hAB hA'B' h1 h2 h3
  simp only [propagatedDist_pullback]
  exact hg (ι A) (ι B) (ι A') (ι B') (ι C) (ι D) lam (hι.ne hAB) (hι.ne hA'B')
    ((notAllCollinear4_pullback_iff hι).mp h1) ((notAllCollinear4_pullback_iff hι).mp h2)
    ((notAllCollinear4_pullback_iff hι).mp h3)

/-- Pullback invariance of `SatisfiesGlobalCompatibilityII`. -/
theorem satisfiesGlobalCompatibilityII_pullback {V W : Type*} {S : Metric.AngleSpace W}
    (hg : SatisfiesGlobalCompatibilityII S) (ι : V → W) (hι : Function.Injective ι) :
    SatisfiesGlobalCompatibilityII (S.pullback ι hι) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx' : S.IsNonDegeneratePolygon (ι ∘ x) := by
      rw [AngleSpace.isNonDegeneratePolygon_def] at hx ⊢
      refine ⟨hι.comp hx.1, fun i j k hij hjk hik hcol ↦ ?_⟩
      exact hx.2 i j k hij hjk hik ((AngleSpace.pullback_collinear_iff hι).mpr hcol)
    simpa only [pentagonCondition_iff, AngleSpace.pullback_angle, Function.comp_apply] using
      hg.1 (ι ∘ x) hx'
  · have hx' : S.IsNonDegeneratePolygon (ι ∘ x) := by
      rw [AngleSpace.isNonDegeneratePolygon_def] at hx ⊢
      refine ⟨hι.comp hx.1, fun i j k hij hjk hik hcol ↦ ?_⟩
      exact hx.2 i j k hij hjk hik ((AngleSpace.pullback_collinear_iff hι).mpr hcol)
    simpa only [hexagonCondition_iff, AngleSpace.pullback_angle, Function.comp_apply] using
      hg.2 (ι ∘ x) hx'

end GlobalCompatibilityDefs

/-! ### Metric Scaling, Local-to-Global Gluing, Strong Transitivity, and Necessity -/

section GluingAndNecessity

/-- Positive rescaling of a metric space preserves Euclidean compatibility. -/
theorem exists_rescaled_euclideanCompatibleMetric {Y : Type*} {T : Metric.AngleSpace Y}
    {m : MetricSpace Y} (hm : T.IsEuclideanCompatibleMetric m) {c : ℝ} (hc : 0 < c) :
    ∃ m' : MetricSpace Y, T.IsEuclideanCompatibleMetric m' ∧
      ∀ x y : Y, @dist Y m'.toDist x y = c * @dist Y m.toDist x y := by
  let m' : MetricSpace Y :=
    { dist := fun x y ↦ c * @dist Y m.toDist x y
      dist_self := fun x ↦ by rw [@dist_self Y m.toPseudoMetricSpace, mul_zero]
      dist_comm := fun x y ↦ by rw [@dist_comm Y m.toPseudoMetricSpace]
      dist_triangle := fun x y z ↦ by
        have htri := @dist_triangle Y m.toPseudoMetricSpace x y z
        nlinarith [hc.le]
      eq_of_dist_eq_zero := fun {x y} h ↦
        (@eq_of_dist_eq_zero Y m) ((mul_eq_zero.mp h).resolve_left hc.ne') }
  refine ⟨m', ?_, fun _ _ ↦ rfl⟩
  rw [AngleSpace.isEuclideanCompatibleMetric_iff] at hm ⊢
  intro b a c' hba hca
  change (c * @dist Y m.toDist b c') ^ 2 = (c * @dist Y m.toDist a b) ^ 2 +
    (c * @dist Y m.toDist a c') ^ 2 -
    2 * (c * @dist Y m.toDist a b) * (c * @dist Y m.toDist a c') * Real.cos (T.angle b a c')
  linear_combination c ^ 2 * hm hba hca

/-- Pulling back a Euclidean-compatible metric along a factored injection `g₃ = g₂ ∘ g₁` yields a
Euclidean-compatible induced metric. -/
theorem isEuclideanCompatibleMetric_pullback_eq {A B C : Type*} {T : Metric.AngleSpace C}
    {g₁ : A → B} (hg₁ : Function.Injective g₁) {g₂ : B → C} (hg₂ : Function.Injective g₂)
    {g₃ : A → C} (hg₃ : Function.Injective g₃) (heq : g₂ ∘ g₁ = g₃) {m : MetricSpace B}
    (hm : (T.pullback g₂ hg₂).IsEuclideanCompatibleMetric m) :
    (T.pullback g₃ hg₃).IsEuclideanCompatibleMetric (MetricSpace.induced g₁ hg₁ m) := by
  rw [AngleSpace.isEuclideanCompatibleMetric_iff]
  intro u v r huv hrv
  have h := (AngleSpace.isEuclideanCompatibleMetric_iff.mp hm) (hg₁.ne huv) (hg₁.ne hrv)
  have hu : g₂ (g₁ u) = g₃ u := congrFun heq u
  have hv : g₂ (g₁ v) = g₃ v := congrFun heq v
  have hr : g₂ (g₁ r) = g₃ r := congrFun heq r
  simp only [AngleSpace.pullback_angle] at h ⊢
  rw [hu, hv, hr] at h
  exact h

/-- **Local-to-global triple gluing**: any symmetric positive function `d : Y → Y → ℝ` vanishing
on the diagonal that matches a Euclidean-compatible metric on every 3-element subset defines a
Euclidean-compatible `MetricSpace Y`. -/
theorem metricSpace_of_local_triple_compat {Y : Type*} {T : Metric.AngleSpace Y}
    (d : Y → Y → ℝ) (hd_self : ∀ x, d x x = 0)
    (hd_pos : ∀ x y, x ≠ y → 0 < d x y) (hd_comm : ∀ x y, d x y = d y x)
    (hd_triple : ∀ {x y z : Y}, x ≠ y → y ≠ z → x ≠ z →
      ∃ (m : MetricSpace (Fin 3)) (hinj : Function.Injective ![x, y, z]),
        (T.pullback ![x, y, z] hinj).IsEuclideanCompatibleMetric m ∧
        d x y = @dist (Fin 3) m.toDist 0 1 ∧
        d y z = @dist (Fin 3) m.toDist 1 2 ∧
        d x z = @dist (Fin 3) m.toDist 0 2) :
    ∃ m : MetricSpace Y, T.IsEuclideanCompatibleMetric m ∧ ∀ x y, @dist Y m.toDist x y = d x y := by
  let m : MetricSpace Y :=
    { dist := d
      dist_self := hd_self
      dist_comm := hd_comm
      dist_triangle := fun x y z ↦ by
        by_cases hxy : x = y; · subst hxy; rw [hd_self, zero_add]
        by_cases hyz : y = z; · subst hyz; rw [hd_self, add_zero]
        by_cases hxz : x = z
        · subst hxz; rw [hd_self]; exact add_nonneg (hd_pos _ _ hxy).le (hd_pos _ _ hyz).le
        obtain ⟨m3, _, _, h01, h12, h02⟩ := hd_triple hxy hyz hxz
        rw [h02, h01, h12]
        exact @dist_triangle (Fin 3) m3.toPseudoMetricSpace 0 1 2
      eq_of_dist_eq_zero := fun {x y} h ↦ by
        by_contra hne
        exact absurd h (hd_pos x y hne).ne' }
  refine ⟨m, (AngleSpace.isEuclideanCompatibleMetric_iff (S := T) (m := m)).mpr ?_, fun _ _ ↦ rfl⟩
  intro b a c hba hca
  change d b c ^ 2 = d a b ^ 2 + d a c ^ 2 - 2 * d a b * d a c * Real.cos (T.angle b a c)
  by_cases hbc : b = c
  · subst hbc
    rw [hd_self, (T.isAngleFunction.eq_zero_iff hba hba).mpr (Or.inl rfl), Real.cos_zero]
    ring
  · obtain ⟨m3, hinj, hm3, h01, h12, h02⟩ := hd_triple hba.symm hbc hca.symm
    have hlaw := (AngleSpace.isEuclideanCompatibleMetric_iff.mp hm3)
      (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0)
    have h01' : @dist (Fin 3) m3.toDist 0 1 = d a b := h01.symm
    have h02' : @dist (Fin 3) m3.toDist 0 2 = d a c := h02.symm
    have h12' : @dist (Fin 3) m3.toDist 1 2 = d b c := h12.symm
    simp only [AngleSpace.pullback_angle] at hlaw
    change @dist (Fin 3) m3.toDist 1 2 ^ 2 = @dist (Fin 3) m3.toDist 0 1 ^ 2 +
      @dist (Fin 3) m3.toDist 0 2 ^ 2 -
      2 * @dist (Fin 3) m3.toDist 0 1 * @dist (Fin 3) m3.toDist 0 2 *
        Real.cos (T.angle b a c) at hlaw
    rw [h12', h01', h02'] at hlaw
    exact hlaw

/-- Four-point strong transitivity of collinearity from two collinear triples sharing `a ≠ b`. -/
theorem strong_trans_four {Y : Type*} {T : Metric.AngleSpace Y}
    {a b c d : Y} (hab : a ≠ b)
    (h1 : T.Collinear a b c) (h2 : T.Collinear a b d) :
    ∀ u v w : Y, u ∈ ({a, b, c, d} : Set Y) → v ∈ ({a, b, c, d} : Set Y) →
      w ∈ ({a, b, c, d} : Set Y) → u ≠ v → v ≠ w → u ≠ w → T.Collinear u v w := by
  have extract_bet : ∀ {p q r : Y}, T.Collinear p q r →
      ∃ r₁ r₂ r₃ : Y, T.between r₁ r₂ r₃ ∧ ({r₁, r₂, r₃} : Set Y) = {p, q, r} := by
    intro p q r hc
    rcases T.collinear_iff.mp hc with h | h | h
    · exact ⟨q, p, r, h, by ext z; simp; tauto⟩
    · exact ⟨p, q, r, h, rfl⟩
    · exact ⟨p, r, q, h, by ext z; simp; tauto⟩
  obtain ⟨p₁, p₂, p₃, hp, hpset⟩ := extract_bet h1
  obtain ⟨q₁, q₂, q₃, hq, hqset⟩ := extract_bet h2
  have haP : a ∈ ({p₁, p₂, p₃} : Set Y) := hpset ▸ by simp
  have haQ : a ∈ ({q₁, q₂, q₃} : Set Y) := hqset ▸ by simp
  have hbP : b ∈ ({p₁, p₂, p₃} : Set Y) := hpset ▸ by simp
  have hbQ : b ∈ ({q₁, q₂, q₃} : Set Y) := hqset ▸ by simp
  have lift : ∀ t ∈ ({a, b, c, d} : Set Y), t ∈ ({p₁, p₂, p₃, q₁, q₂, q₃} : Set Y) := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    have ht' : t ∈ ({p₁, p₂, p₃} : Set Y) ∨ t ∈ ({q₁, q₂, q₃} : Set Y) := by
      rw [hpset, hqset]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rcases ht' with htP | htQ
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at htP ⊢; tauto
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at htQ ⊢; tauto
  intro u v w hu hv hw huv hvw huw
  exact (T.collinear_def u v w).mpr
    (T.isStrongBetweenness.strong_trans hp hq a b hab haP haQ hbP hbQ u v w huv hvw huw
      (lift u hu) (lift v hv) (lift w hw))

/-- Extending collinearity across a subset `L` when a new point `e` is collinear with two distinct
points of `L`. -/
theorem collinear_insert_of_collinear_pair {Y : Type*} {T : Metric.AngleSpace Y} {L : Set Y}
    (hL : ∀ x y z : Y, x ∈ L → y ∈ L → z ∈ L → x ≠ y → y ≠ z → x ≠ z → T.Collinear x y z)
    {u v : Y} (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v)
    {e : Y} (hcol : T.Collinear u v e) :
    ∀ x y z : Y, x ∈ insert e L → y ∈ insert e L → z ∈ insert e L →
      x ≠ y → y ≠ z → x ≠ z → T.Collinear x y z := by
  have heu : ∀ p : Y, p ∈ L → p ≠ u → p ≠ v → p ≠ e → T.Collinear u p e := by
    intro p hp hpu hpv hpe
    exact strong_trans_four huv (hL u v p hu hv hp huv hpv.symm hpu.symm) hcol u p e
      (by simp) (by simp) (by simp) hpu.symm hpe hcol.pairwise_ne.2.2
  have hev : ∀ p : Y, p ∈ L → p ≠ u → p ≠ v → p ≠ e → T.Collinear v p e := by
    intro p hp hpu hpv hpe
    exact strong_trans_four huv (hL u v p hu hv hp huv hpv.symm hpu.symm) hcol v p e
      (by simp) (by simp) (by simp) hpv.symm hpe hcol.pairwise_ne.2.1
  have he_pair : ∀ x y : Y, x ∈ L → y ∈ L → x ≠ y → x ≠ e → y ≠ e → T.Collinear x y e := by
    intro x y hx hy hxy hxe hye
    by_cases hxu : x = u
    · subst hxu
      by_cases hyv : y = v; · subst hyv; exact hcol
      · exact heu y hy hxy.symm hyv hye
    by_cases hxv : x = v
    · subst hxv
      by_cases hyu : y = u; · subst hyu; exact hcol.perm_213
      · exact hev y hy hyu hxy.symm hye
    by_cases hyu : y = u
    · subst hyu; exact (heu x hx hxu hxv hxe).perm_213
    by_cases hyv : y = v
    · subst hyv; exact (hev x hx hxu hxv hxe).perm_213
    have huxy := hL u x y hu hx hy (Ne.symm hxu) hxy (Ne.symm hyu)
    have huxe := heu x hx hxu hxv hxe
    exact strong_trans_four (Ne.symm hxu) huxy huxe x y e
      (by simp) (by simp) (by simp) hxy hye hxe
  intro x y z hx hy hz hxy hyz hxz
  rcases hx with rfl | hxL <;> rcases hy with rfl | hyL <;> rcases hz with rfl | hzL
  · exact absurd rfl hxy
  · exact absurd rfl hxy
  · exact absurd rfl hxz
  · exact (he_pair y z hyL hzL hyz hxy.symm hxz.symm).perm_312
  · exact absurd rfl hyz
  · exact (he_pair x z hxL hzL hxz hxy hyz.symm).perm_132
  · exact he_pair x y hxL hyL hxy hxz hyz
  · exact hL x y z hxL hyL hzL hxy hyz hxz

private lemma sin_ratio_trigon_side {X : Type*} {S : Metric.AngleSpace X} {m : MetricSpace X}
    (hm : S.IsEuclideanCompatibleMetric m) {p q r : X}
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (hnd : ¬ S.Collinear p q r) :
    @dist X m.toDist p r * Real.sin (S.angle p r q) =
      @dist X m.toDist p q * Real.sin (S.angle p q r) := by
  have hsq := sin_angle_pos_of_not_collinear hpq hqr.symm hpr hnd
  have hsr := sin_angle_pos_of_not_collinear hpr hqr hpq (fun h ↦ hnd h.perm_132)
  obtain ⟨_, hs2⟩ := law_of_sines_trigon hm hpq hqr hpr hnd
  rw [S.isAngleFunction.comm hqr hpr] at hs2
  exact (div_eq_div_iff hsq.ne' hsr.ne').mp hs2

/-- **Necessity of `PentagonCondition`**: every non-degenerate pentagon admitting a
Euclidean-compatible metric satisfies `PentagonCondition`. -/
theorem pentagonCondition_of_isEuclideanCompatible {X : Type*} {S : Metric.AngleSpace X}
    {m : MetricSpace X} (hm : S.IsEuclideanCompatibleMetric m)
    {x : Fin 5 → X} (hx : S.IsNonDegeneratePolygon x) :
    PentagonCondition S (x 0) (x 1) (x 2) (x 3) (x 4) := by
  rw [AngleSpace.isNonDegeneratePolygon_def] at hx
  obtain ⟨hinj, hnd⟩ := hx
  let A := x 0; let B := x 1; let C := x 2; let D := x 3; let E := x 4
  have ne_ij : ∀ {i j : Fin 5}, i ≠ j → x i ≠ x j := fun h ↦ hinj.ne h
  have nd_ijk : ∀ {i j k : Fin 5}, i ≠ j → j ≠ k → i ≠ k → ¬ S.Collinear (x i) (x j) (x k) :=
    fun {_ _ _} ↦ hnd _ _ _
  have hf := S.isAngleFunction
  have h1 := sin_ratio_trigon_side hm (ne_ij (by decide : (0 : Fin 5) ≠ 1))
    (ne_ij (by decide : (1 : Fin 5) ≠ 2)) (ne_ij (by decide : (0 : Fin 5) ≠ 2))
    (nd_ijk (by decide) (by decide) (by decide))
  have h2' : @dist X m.toDist C D * Real.sin (S.angle A D C) =
      @dist X m.toDist A C * Real.sin (S.angle C A D) := by
    have := sin_ratio_trigon_side hm (ne_ij (by decide : (2 : Fin 5) ≠ 0))
      (ne_ij (by decide : (0 : Fin 5) ≠ 3)) (ne_ij (by decide : (2 : Fin 5) ≠ 3))
      (nd_ijk (by decide) (by decide) (by decide))
    rw [@dist_comm X m.toPseudoMetricSpace C A] at this
    rw [hf.comm (ne_ij (by decide : (2 : Fin 5) ≠ 3))
      (ne_ij (by decide : (0 : Fin 5) ≠ 3))] at this
    exact this
  have h3' : @dist X m.toDist D E * Real.sin (S.angle C E D) =
      @dist X m.toDist C D * Real.sin (S.angle D C E) := by
    have := sin_ratio_trigon_side hm (ne_ij (by decide : (3 : Fin 5) ≠ 2))
      (ne_ij (by decide : (2 : Fin 5) ≠ 4)) (ne_ij (by decide : (3 : Fin 5) ≠ 4))
      (nd_ijk (by decide) (by decide) (by decide))
    rw [@dist_comm X m.toPseudoMetricSpace D C] at this
    rw [hf.comm (ne_ij (by decide : (3 : Fin 5) ≠ 4))
      (ne_ij (by decide : (2 : Fin 5) ≠ 4))] at this
    exact this
  have h4 := sin_ratio_trigon_side hm (ne_ij (by decide : (0 : Fin 5) ≠ 1))
    (ne_ij (by decide : (1 : Fin 5) ≠ 3)) (ne_ij (by decide : (0 : Fin 5) ≠ 3))
    (nd_ijk (by decide) (by decide) (by decide))
  have h5' : @dist X m.toDist D E * Real.sin (S.angle A E D) =
      @dist X m.toDist A D * Real.sin (S.angle D A E) := by
    have := sin_ratio_trigon_side hm (ne_ij (by decide : (3 : Fin 5) ≠ 0))
      (ne_ij (by decide : (0 : Fin 5) ≠ 4)) (ne_ij (by decide : (3 : Fin 5) ≠ 4))
      (nd_ijk (by decide) (by decide) (by decide))
    rw [@dist_comm X m.toPseudoMetricSpace D A] at this
    rw [hf.comm (ne_ij (by decide : (3 : Fin 5) ≠ 4))
      (ne_ij (by decide : (0 : Fin 5) ≠ 4))] at this
    exact this
  have pAB : @dist X m.toDist A B ≠ 0 := ((@dist_pos X m).mpr (ne_ij (by decide))).ne'
  have pAC : @dist X m.toDist A C ≠ 0 := ((@dist_pos X m).mpr (ne_ij (by decide))).ne'
  have pAD : @dist X m.toDist A D ≠ 0 := ((@dist_pos X m).mpr (ne_ij (by decide))).ne'
  have pCD : @dist X m.toDist C D ≠ 0 := ((@dist_pos X m).mpr (ne_ij (by decide))).ne'
  have pDE : @dist X m.toDist D E ≠ 0 := ((@dist_pos X m).mpr (ne_ij (by decide))).ne'
  have hprod : (@dist X m.toDist A B * @dist X m.toDist A C * @dist X m.toDist C D *
      @dist X m.toDist A D * @dist X m.toDist D E) *
      (Real.sin (S.angle D A E) * Real.sin (S.angle A B D) * Real.sin (S.angle A C B) *
        Real.sin (S.angle A D C) * Real.sin (S.angle C E D)) =
      (@dist X m.toDist A B * @dist X m.toDist A C * @dist X m.toDist C D *
        @dist X m.toDist A D * @dist X m.toDist D E) *
      (Real.sin (S.angle C A D) * Real.sin (S.angle A B C) * Real.sin (S.angle D C E) *
        Real.sin (S.angle A D B) * Real.sin (S.angle A E D)) := by
    calc (@dist X m.toDist A B * @dist X m.toDist A C * @dist X m.toDist C D *
          @dist X m.toDist A D * @dist X m.toDist D E) *
          (Real.sin (S.angle D A E) * Real.sin (S.angle A B D) * Real.sin (S.angle A C B) *
            Real.sin (S.angle A D C) * Real.sin (S.angle C E D))
      _ = (@dist X m.toDist A D * Real.sin (S.angle D A E)) *
            (@dist X m.toDist A B * Real.sin (S.angle A B D)) *
            (@dist X m.toDist A C * Real.sin (S.angle A C B)) *
            (@dist X m.toDist C D * Real.sin (S.angle A D C)) *
            (@dist X m.toDist D E * Real.sin (S.angle C E D)) := by ring
      _ = (@dist X m.toDist D E * Real.sin (S.angle A E D)) *
            (@dist X m.toDist A D * Real.sin (S.angle A D B)) *
            (@dist X m.toDist A B * Real.sin (S.angle A B C)) *
            (@dist X m.toDist A C * Real.sin (S.angle C A D)) *
            (@dist X m.toDist C D * Real.sin (S.angle D C E)) := by
          rw [h5', h4, h1, h2', h3']
      _ = (@dist X m.toDist A B * @dist X m.toDist A C * @dist X m.toDist C D *
          @dist X m.toDist A D * @dist X m.toDist D E) *
          (Real.sin (S.angle C A D) * Real.sin (S.angle A B C) * Real.sin (S.angle D C E) *
            Real.sin (S.angle A D B) * Real.sin (S.angle A E D)) := by ring
  rw [pentagonCondition_iff]
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero pAB pAC) pCD) pAD) pDE)
    hprod

/-- **Necessity of `HexagonCondition`**: every non-degenerate hexagon admitting a
Euclidean-compatible metric satisfies `HexagonCondition`. -/
theorem hexagonCondition_of_isEuclideanCompatible {X : Type*} {S : Metric.AngleSpace X}
    {m : MetricSpace X} (hm : S.IsEuclideanCompatibleMetric m)
    {x : Fin 6 → X} (hx : S.IsNonDegeneratePolygon x) :
    HexagonCondition S (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  rw [AngleSpace.isNonDegeneratePolygon_def] at hx
  obtain ⟨hinj, hnd⟩ := hx
  let A := x 0; let B := x 1; let C := x 2; let D := x 3; let E := x 4; let F := x 5
  have ne_ij : ∀ {i j : Fin 6}, i ≠ j → x i ≠ x j := fun h ↦ hinj.ne h
  have nd_ijk : ∀ {i j k : Fin 6}, i ≠ j → j ≠ k → i ≠ k → ¬ S.Collinear (x i) (x j) (x k) :=
    fun {_ _ _} ↦ hnd _ _ _
  have hf := S.isAngleFunction
  have h1 := sin_ratio_trigon_side hm (ne_ij (by decide : (0 : Fin 6) ≠ 1))
    (ne_ij (by decide : (1 : Fin 6) ≠ 2)) (ne_ij (by decide : (0 : Fin 6) ≠ 2))
    (nd_ijk (by decide) (by decide) (by decide))
  have h2 : @dist X m.toDist C D * Real.sin (S.angle C D A) =
      @dist X m.toDist A C * Real.sin (S.angle C A D) := by
    have := sin_ratio_trigon_side hm (ne_ij (by decide : (2 : Fin 6) ≠ 0))
      (ne_ij (by decide : (0 : Fin 6) ≠ 3)) (ne_ij (by decide : (2 : Fin 6) ≠ 3))
      (nd_ijk (by decide) (by decide) (by decide))
    rw [@dist_comm X m.toPseudoMetricSpace C A] at this
    exact this
  have h3 : @dist X m.toDist C E * Real.sin (S.angle C E D) =
      @dist X m.toDist C D * Real.sin (S.angle C D E) := by
    have := sin_ratio_trigon_side hm (ne_ij (by decide : (2 : Fin 6) ≠ 3))
      (ne_ij (by decide : (3 : Fin 6) ≠ 4)) (ne_ij (by decide : (2 : Fin 6) ≠ 4))
      (nd_ijk (by decide) (by decide) (by decide))
    exact this
  have h4 : @dist X m.toDist E F * Real.sin (S.angle E F C) =
      @dist X m.toDist C E * Real.sin (S.angle E C F) := by
    have := sin_ratio_trigon_side hm (ne_ij (by decide : (4 : Fin 6) ≠ 2))
      (ne_ij (by decide : (2 : Fin 6) ≠ 5)) (ne_ij (by decide : (4 : Fin 6) ≠ 5))
      (nd_ijk (by decide) (by decide) (by decide))
    rw [@dist_comm X m.toPseudoMetricSpace E C] at this
    exact this
  have h5 := sin_ratio_trigon_side hm (ne_ij (by decide : (0 : Fin 6) ≠ 1))
    (ne_ij (by decide : (1 : Fin 6) ≠ 4)) (ne_ij (by decide : (0 : Fin 6) ≠ 4))
    (nd_ijk (by decide) (by decide) (by decide))
  have h6 : @dist X m.toDist E F * Real.sin (S.angle E F A) =
      @dist X m.toDist A E * Real.sin (S.angle E A F) := by
    have := sin_ratio_trigon_side hm (ne_ij (by decide : (4 : Fin 6) ≠ 0))
      (ne_ij (by decide : (0 : Fin 6) ≠ 5)) (ne_ij (by decide : (4 : Fin 6) ≠ 5))
      (nd_ijk (by decide) (by decide) (by decide))
    rw [@dist_comm X m.toPseudoMetricSpace E A] at this
    exact this
  have pAB : @dist X m.toDist A B ≠ 0 := ((@dist_pos X m).mpr (ne_ij (by decide))).ne'
  have pAC : @dist X m.toDist A C ≠ 0 := ((@dist_pos X m).mpr (ne_ij (by decide))).ne'
  have pCD : @dist X m.toDist C D ≠ 0 := ((@dist_pos X m).mpr (ne_ij (by decide))).ne'
  have pCE : @dist X m.toDist C E ≠ 0 := ((@dist_pos X m).mpr (ne_ij (by decide))).ne'
  have pAE : @dist X m.toDist A E ≠ 0 := ((@dist_pos X m).mpr (ne_ij (by decide))).ne'
  have pEF : @dist X m.toDist E F ≠ 0 := ((@dist_pos X m).mpr (ne_ij (by decide))).ne'
  have hprod : (@dist X m.toDist A B * @dist X m.toDist A C * @dist X m.toDist C D *
      @dist X m.toDist C E * @dist X m.toDist A E * @dist X m.toDist E F) *
      (Real.sin (S.angle E A F) * Real.sin (S.angle A B E) * Real.sin (S.angle A C B) *
        Real.sin (S.angle C D A) * Real.sin (S.angle C E D) * Real.sin (S.angle E F C)) =
      (@dist X m.toDist A B * @dist X m.toDist A C * @dist X m.toDist C D *
        @dist X m.toDist C E * @dist X m.toDist A E * @dist X m.toDist E F) *
      (Real.sin (S.angle C A D) * Real.sin (S.angle A B C) * Real.sin (S.angle E C F) *
        Real.sin (S.angle C D E) * Real.sin (S.angle A E B) * Real.sin (S.angle E F A)) := by
    calc (@dist X m.toDist A B * @dist X m.toDist A C * @dist X m.toDist C D *
          @dist X m.toDist C E * @dist X m.toDist A E * @dist X m.toDist E F) *
          (Real.sin (S.angle E A F) * Real.sin (S.angle A B E) * Real.sin (S.angle A C B) *
            Real.sin (S.angle C D A) * Real.sin (S.angle C E D) * Real.sin (S.angle E F C))
      _ = (@dist X m.toDist A E * Real.sin (S.angle E A F)) *
            (@dist X m.toDist A B * Real.sin (S.angle A B E)) *
            (@dist X m.toDist A C * Real.sin (S.angle A C B)) *
            (@dist X m.toDist C D * Real.sin (S.angle C D A)) *
            (@dist X m.toDist C E * Real.sin (S.angle C E D)) *
            (@dist X m.toDist E F * Real.sin (S.angle E F C)) := by ring
      _ = (@dist X m.toDist E F * Real.sin (S.angle E F A)) *
            (@dist X m.toDist A E * Real.sin (S.angle A E B)) *
            (@dist X m.toDist A B * Real.sin (S.angle A B C)) *
            (@dist X m.toDist A C * Real.sin (S.angle C A D)) *
            (@dist X m.toDist C D * Real.sin (S.angle C D E)) *
            (@dist X m.toDist C E * Real.sin (S.angle E C F)) := by
          rw [h6, h5, h1, h2, h3, h4]
      _ = (@dist X m.toDist A B * @dist X m.toDist A C * @dist X m.toDist C D *
          @dist X m.toDist C E * @dist X m.toDist A E * @dist X m.toDist E F) *
          (Real.sin (S.angle C A D) * Real.sin (S.angle A B C) * Real.sin (S.angle E C F) *
            Real.sin (S.angle C D E) * Real.sin (S.angle A E B) * Real.sin (S.angle E F A)) := by
          ring
  rw [hexagonCondition_iff]
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero pAB pAC) pCD) pCE) pAE) pEF) hprod

private lemma sin_prod_of_tetragon {X : Type*} {S : Metric.AngleSpace X}
    (heuc : S.IsEuclidean) (hmet : SatisfiesTetragonMetrizability S)
    {n : ℕ} {x : Fin n → X} (hx : S.IsNonDegeneratePolygon x)
    (i₀ i₁ i₂ i₃ : Fin n) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    Real.sin (S.angle (x i₀) (x i₂) (x i₁)) * Real.sin (S.angle (x i₀) (x i₃) (x i₂)) *
        Real.sin (S.angle (x i₀) (x i₁) (x i₃)) =
      Real.sin (S.angle (x i₀) (x i₁) (x i₂)) * Real.sin (S.angle (x i₀) (x i₂) (x i₃)) *
        Real.sin (S.angle (x i₀) (x i₃) (x i₁)) := by
  rw [AngleSpace.isNonDegeneratePolygon_def] at hx
  let f : Fin 4 → Fin n := ![i₀, i₁, i₂, i₃]
  have hf0 : f 0 = i₀ := rfl; have hf1 : f 1 = i₁ := rfl
  have hf2 : f 2 = i₂ := rfl; have hf3 : f 3 = i₃ := rfl
  have hf : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab h01 | exact absurd hab h01.symm |
        exact absurd hab h02 | exact absurd hab h02.symm | exact absurd hab h03 |
        exact absurd hab h03.symm | exact absurd hab h12 | exact absurd hab h12.symm |
        exact absurd hab h13 | exact absurd hab h13.symm | exact absurd hab h23 |
        exact absurd hab h23.symm
  have hy_inj : Function.Injective (x ∘ f) := hx.1.comp hf
  have hy_nd : ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c →
      ¬ S.Collinear ((x ∘ f) a) ((x ∘ f) b) ((x ∘ f) c) :=
    fun a b c hab hbc hac ↦ hx.2 _ _ _ (hf.ne hab) (hf.ne hbc) (hf.ne hac)
  obtain ⟨m, hm⟩ := (exists_unique_metric_fin4_of_nondegenerate heuc hmet hy_inj hy_nd).1
  have sr : ∀ (a b c : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c),
      @dist (Fin 4) m.toDist a c * Real.sin ((S.pullback (x ∘ f) hy_inj).angle a c b) =
        @dist (Fin 4) m.toDist a b * Real.sin ((S.pullback (x ∘ f) hy_inj).angle a b c) :=
    fun a b c hab hbc hac ↦ sin_ratio_trigon_side hm hab hbc hac
      fun hc ↦ hy_nd a b c hab hbc hac ((AngleSpace.pullback_collinear_iff hy_inj).mp hc)
  have h1 := sr 0 1 2 (by decide) (by decide) (by decide)
  have h2 := sr 0 2 3 (by decide) (by decide) (by decide)
  have h3 := sr 0 3 1 (by decide) (by decide) (by decide)
  simp only [AngleSpace.pullback_angle, Function.comp_apply, hf0, hf1, hf2, hf3] at h1 h2 h3
  have dp : ∀ (a b : Fin 4), a ≠ b → @dist (Fin 4) m.toDist a b ≠ 0 :=
    fun _ _ h ↦ ((@dist_pos (Fin 4) m).mpr h).ne'
  have hmul := congrArg₂ (· * ·) (congrArg₂ (· * ·) h1 h2) h3
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (dp 0 1 (by decide)) (dp 0 2 (by decide)))
    (dp 0 3 (by decide))) (by linear_combination hmul)

/-- **Pentagon condition from `(EC1)` and `(EC3)`**: in any Euclidean angle space satisfying
`SatisfiesTetragonMetrizability S`, every non-degenerate pentagon satisfies `PentagonCondition`. -/
theorem pentagonCondition_of_tetragonMetrizability {X : Type*} {S : Metric.AngleSpace X}
    (heuc : S.IsEuclidean) (hmet : SatisfiesTetragonMetrizability S)
    {x : Fin 5 → X} (hx : S.IsNonDegeneratePolygon x) :
    PentagonCondition S (x 0) (x 1) (x 2) (x 3) (x 4) := by
  have hx' := (AngleSpace.isNonDegeneratePolygon_def _ _).mp hx
  have hf := S.isAngleFunction
  have ht1 := sin_prod_of_tetragon heuc hmet hx 0 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ht2 := sin_prod_of_tetragon heuc hmet hx 3 0 2 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hf.comm (hx'.1.ne (by decide : (3 : Fin 5) ≠ 2)) (hx'.1.ne (by decide : (0 : Fin 5) ≠ 2)),
    hf.comm (hx'.1.ne (by decide : (3 : Fin 5) ≠ 4)) (hx'.1.ne (by decide : (2 : Fin 5) ≠ 4)),
    hf.comm (hx'.1.ne (by decide : (3 : Fin 5) ≠ 0)) (hx'.1.ne (by decide : (2 : Fin 5) ≠ 0)),
    hf.comm (hx'.1.ne (by decide : (3 : Fin 5) ≠ 4)) (hx'.1.ne (by decide : (0 : Fin 5) ≠ 4))]
    at ht2
  have hs023 := sin_angle_pos_of_not_collinear (hx'.1.ne (by decide : (0 : Fin 5) ≠ 2))
    (hx'.1.ne (by decide : (3 : Fin 5) ≠ 2)) (hx'.1.ne (by decide : (0 : Fin 5) ≠ 3))
    (hx'.2 0 2 3 (by decide) (by decide) (by decide))
  rw [pentagonCondition_iff]
  exact mul_left_cancel₀ hs023.ne' (by linear_combination congrArg₂ (· * ·) ht1 ht2)

/-- **Hexagon condition from `(EC1)` and `(EC3)`**: in any Euclidean angle space satisfying
`SatisfiesTetragonMetrizability S`, every non-degenerate hexagon satisfies `HexagonCondition`. -/
theorem hexagonCondition_of_tetragonMetrizability {X : Type*} {S : Metric.AngleSpace X}
    (heuc : S.IsEuclidean) (hmet : SatisfiesTetragonMetrizability S)
    {x : Fin 6 → X} (hx : S.IsNonDegeneratePolygon x) :
    HexagonCondition S (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  have hx' := (AngleSpace.isNonDegeneratePolygon_def _ _).mp hx
  have hf := S.isAngleFunction
  have ht1 := sin_prod_of_tetragon heuc hmet hx 0 1 2 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ht2 := sin_prod_of_tetragon heuc hmet hx 2 0 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ht3 := sin_prod_of_tetragon heuc hmet hx 4 2 5 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hf.comm (hx'.1.ne (by decide : (2 : Fin 6) ≠ 0)) (hx'.1.ne (by decide : (4 : Fin 6) ≠ 0)),
    hf.comm (hx'.1.ne (by decide : (2 : Fin 6) ≠ 4)) (hx'.1.ne (by decide : (0 : Fin 6) ≠ 4))]
    at ht2
  rw [hf.comm (hx'.1.ne (by decide : (4 : Fin 6) ≠ 2)) (hx'.1.ne (by decide : (0 : Fin 6) ≠ 2))]
    at ht3
  have sp : ∀ (i j k : Fin 6), i ≠ j → j ≠ k → i ≠ k → 0 < Real.sin (S.angle (x i) (x j) (x k)) :=
    fun _ _ _ hij hjk hik ↦ sin_angle_pos_of_not_collinear
      (hx'.1.ne hij) (hx'.1.ne hjk.symm) (hx'.1.ne hik) (hx'.2 _ _ _ hij hjk hik)
  have hpos := mul_pos (mul_pos (sp 0 4 2 (by decide) (by decide) (by decide))
    (sp 4 0 2 (by decide) (by decide) (by decide)))
    (sp 0 2 4 (by decide) (by decide) (by decide))
  rw [hexagonCondition_iff]
  exact mul_left_cancel₀ hpos.ne'
    (by linear_combination congrArg₂ (· * ·) (congrArg₂ (· * ·) ht1 ht2) ht3)

/-- **Global compatibility `(ii)` from `(EC1)` and `(EC3)`**: every Euclidean angle space
satisfying `SatisfiesTetragonMetrizability` satisfies `SatisfiesGlobalCompatibilityII`. -/
theorem satisfiesGlobalCompatibilityII_of_ec {X : Type*} {S : Metric.AngleSpace X}
    (heuc : S.IsEuclidean) (hmet : SatisfiesTetragonMetrizability S) :
    SatisfiesGlobalCompatibilityII S :=
  satisfiesGlobalCompatibilityII_iff.mpr
    ⟨fun _ hx ↦ pentagonCondition_of_tetragonMetrizability heuc hmet hx,
      fun _ hx ↦ hexagonCondition_of_tetragonMetrizability heuc hmet hx⟩

/-- Normalize a compatible metric on an injective finite tuple `z : Fin k → Y` so edge `(p, q)`
has length `1`. -/
theorem pullback_metric_unit_edge {Y : Type*} {T : Metric.AngleSpace Y}
    {k : ℕ} {z : Fin k → Y} (hz : Function.Injective z)
    (hex : ∃ m : MetricSpace (Fin k), (T.pullback z hz).IsEuclideanCompatibleMetric m)
    (p q : Fin k) (hpq : p ≠ q) :
    ∃ m : MetricSpace (Fin k), (T.pullback z hz).IsEuclideanCompatibleMetric m ∧
      @dist (Fin k) m.toDist p q = 1 := by
  obtain ⟨m, hm⟩ := hex
  have hpos : 0 < @dist (Fin k) m.toDist p q := (@dist_pos (Fin k) m).mpr hpq
  obtain ⟨m', hm', hdist⟩ := exists_rescaled_euclideanCompatibleMetric hm (inv_pos.mpr hpos)
  refine ⟨m', hm', ?_⟩
  rw [hdist, inv_mul_cancel₀ hpos.ne']

/-- Rescale a compatible metric on an injective finite tuple `z : Fin k → Y` so edge `(p, q)` has
length `target > 0`. -/
theorem pullback_metric_match_edge {Y : Type*} {T : Metric.AngleSpace Y}
    {k : ℕ} {z : Fin k → Y} (hz : Function.Injective z)
    (hex : ∃ m : MetricSpace (Fin k), (T.pullback z hz).IsEuclideanCompatibleMetric m)
    (p q : Fin k) (hpq : p ≠ q) {target : ℝ} (htarg : 0 < target) :
    ∃ m : MetricSpace (Fin k), (T.pullback z hz).IsEuclideanCompatibleMetric m ∧
      @dist (Fin k) m.toDist p q = target := by
  obtain ⟨m, hm⟩ := hex
  have hpos : 0 < @dist (Fin k) m.toDist p q := (@dist_pos (Fin k) m).mpr hpq
  obtain ⟨m', hm', hdist⟩ := exists_rescaled_euclideanCompatibleMetric hm (div_pos htarg hpos)
  refine ⟨m', hm', ?_⟩
  rw [hdist, div_mul_cancel₀ _ hpos.ne']

/-- Agreement on a common non-collinear triangle of two Euclidean-compatible 4-point metrics
normalized to share one side length. -/
theorem fin4_pullback_agree_of_triple {Y : Type*} {U : Metric.AngleSpace Y}
    {z₁ z₂ : Fin 4 → Y} {hz₁ : Function.Injective z₁} {hz₂ : Function.Injective z₂}
    {m₁ m₂ : MetricSpace (Fin 4)}
    (hm₁ : (U.pullback z₁ hz₁).IsEuclideanCompatibleMetric m₁)
    (hm₂ : (U.pullback z₂ hz₂).IsEuclideanCompatibleMetric m₂)
    {a₁ b₁ c₁ a₂ b₂ c₂ : Fin 4}
    (ha : z₁ a₁ = z₂ a₂) (hb : z₁ b₁ = z₂ b₂) (hc : z₁ c₁ = z₂ c₂)
    (hab : a₁ ≠ b₁) (hbc : b₁ ≠ c₁) (hac : a₁ ≠ c₁)
    (hnd : ¬ U.Collinear (z₁ a₁) (z₁ b₁) (z₁ c₁))
    (heq : @dist (Fin 4) m₁.toDist a₁ b₁ = @dist (Fin 4) m₂.toDist a₂ b₂) :
    @dist (Fin 4) m₁.toDist a₁ c₁ = @dist (Fin 4) m₂.toDist a₂ c₂ ∧
      @dist (Fin 4) m₁.toDist b₁ c₁ = @dist (Fin 4) m₂.toDist b₂ c₂ := by
  have hab₂ : a₂ ≠ b₂ := fun h ↦ hab (hz₁ (ha.trans ((congrArg z₂ h).trans hb.symm)))
  have hbc₂ : b₂ ≠ c₂ := fun h ↦ hbc (hz₁ (hb.trans ((congrArg z₂ h).trans hc.symm)))
  have hac₂ : a₂ ≠ c₂ := fun h ↦ hac (hz₁ (ha.trans ((congrArg z₂ h).trans hc.symm)))
  let f₁ : Fin 3 → Fin 4 := ![a₁, b₁, c₁]
  let f₂ : Fin 3 → Fin 4 := ![a₂, b₂, c₂]
  have hf₁ : Function.Injective f₁ := by
    intro p q hpq; fin_cases p <;> fin_cases q <;>
      first | rfl | exact absurd hpq hab | exact absurd hpq hab.symm |
        exact absurd hpq hac | exact absurd hpq hac.symm |
        exact absurd hpq hbc | exact absurd hpq hbc.symm
  have hf₂ : Function.Injective f₂ := by
    intro p q hpq; fin_cases p <;> fin_cases q <;>
      first | rfl | exact absurd hpq hab₂ | exact absurd hpq hab₂.symm |
        exact absurd hpq hac₂ | exact absurd hpq hac₂.symm |
        exact absurd hpq hbc₂ | exact absurd hpq hbc₂.symm
  have hcomp_eq : z₂ ∘ f₂ = z₁ ∘ f₁ := by
    ext p; fin_cases p <;> simp [f₁, f₂, ha, hb, hc]
  have hz3 : Function.Injective (z₁ ∘ f₁) := hz₁.comp hf₁
  let n₁ : MetricSpace (Fin 3) := MetricSpace.induced f₁ hf₁ m₁
  let n₂ : MetricSpace (Fin 3) := MetricSpace.induced f₂ hf₂ m₂
  have hn₁ : (U.pullback (z₁ ∘ f₁) hz3).IsEuclideanCompatibleMetric n₁ :=
    isEuclideanCompatibleMetric_pullback_eq hf₁ hz₁ hz3 rfl hm₁
  have hn₂ : (U.pullback (z₁ ∘ f₁) hz3).IsEuclideanCompatibleMetric n₂ :=
    isEuclideanCompatibleMetric_pullback_eq hf₂ hz₂ hz3 hcomp_eq hm₂
  have hnd3 : ¬ (U.pullback (z₁ ∘ f₁) hz3).Collinear 0 1 2 := fun h ↦
    hnd ((AngleSpace.pullback_collinear_iff hz3).mp h)
  have h01 : @dist (Fin 3) n₂.toDist 0 1 = 1 * @dist (Fin 3) n₁.toDist 0 1 := by
    rw [one_mul]; exact heq.symm
  have res := dist_scale_of_trigon hn₁ hn₂ (by decide : (2 : Fin 3) ≠ 0)
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1) (fun h ↦ hnd3 h.perm_231) h01
  change @dist (Fin 4) m₂.toDist c₂ b₂ = 1 * @dist (Fin 4) m₁.toDist c₁ b₁ ∧
    @dist (Fin 4) m₂.toDist c₂ a₂ = 1 * @dist (Fin 4) m₁.toDist c₁ a₁ at res
  simp only [one_mul, @dist_comm (Fin 4) m₂.toPseudoMetricSpace c₂ b₂,
    @dist_comm (Fin 4) m₁.toPseudoMetricSpace c₁ b₁,
    @dist_comm (Fin 4) m₂.toPseudoMetricSpace c₂ a₂,
    @dist_comm (Fin 4) m₁.toPseudoMetricSpace c₁ a₁] at res
  exact ⟨res.2.symm, res.1.symm⟩

/-- Extract a local 3-point compatible metric from a larger finite metric matching `d`. -/
theorem metric_pullback_from_fin {n : ℕ} {Y : Type*} {T : Metric.AngleSpace Y}
    {y : Fin n → Y} {hy : Function.Injective y} {mn : MetricSpace (Fin n)}
    (hmn : (T.pullback y hy).IsEuclideanCompatibleMetric mn)
    (d : Y → Y → ℝ) (hmatch : ∀ p q : Fin n, d (y p) (y q) = @dist (Fin n) mn.toDist p q)
    {i j k : Y} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (a b c : Fin n) (ha : y a = i) (hb : y b = j) (hc : y c = k) :
    ∃ (m3 : MetricSpace (Fin 3)) (hinj' : Function.Injective ![i, j, k]),
      (T.pullback ![i, j, k] hinj').IsEuclideanCompatibleMetric m3 ∧
      d i j = @dist (Fin 3) m3.toDist 0 1 ∧
      d j k = @dist (Fin 3) m3.toDist 1 2 ∧
      d i k = @dist (Fin 3) m3.toDist 0 2 := by
  subst ha hb hc
  have hab : a ≠ b := fun h ↦ hij (congrArg y h)
  have hbc : b ≠ c := fun h ↦ hjk (congrArg y h)
  have hac : a ≠ c := fun h ↦ hik (congrArg y h)
  let f3 : Fin 3 → Fin n := ![a, b, c]
  have hf3 : Function.Injective f3 := by
    intro p q hpq; fin_cases p <;> fin_cases q <;>
      first | rfl | exact absurd hpq hab | exact absurd hpq hab.symm |
        exact absurd hpq hac | exact absurd hpq hac.symm |
        exact absurd hpq hbc | exact absurd hpq hbc.symm
  have hinj' : Function.Injective ![y a, y b, y c] := by
    have heq : (![y a, y b, y c] : Fin 3 → Y) = y ∘ f3 := by
      ext p; fin_cases p <;> rfl
    rw [heq]; exact hy.comp hf3
  have hcomp : y ∘ f3 = ![y a, y b, y c] := by ext p; fin_cases p <;> rfl
  refine ⟨MetricSpace.induced f3 hf3 mn, hinj',
    isEuclideanCompatibleMetric_pullback_eq hf3 hy hinj' hcomp hmn,
    hmatch a b, hmatch b c, hmatch a c⟩

private lemma parabola_isNonDegeneratePolygon (n : ℕ) :
    (Metric.AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))).IsNonDegeneratePolygon
      (fun i : Fin n ↦ e2Pt (i : ℝ) ((i : ℝ) ^ 2)) := by
  let p : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ e2Pt t (t ^ 2)
  have hnb : ∀ {a b c : ℝ}, a ≠ b → b ≠ c → a ≠ c → ¬ StrictBetween (p a) (p b) (p c) := by
    intro a b c hab hbc hac ⟨_, _, _, h⟩
    have hsq : 4 * dist (p a) (p b) ^ 2 * dist (p b) (p c) ^ 2 -
        (dist (p a) (p c) ^ 2 - dist (p a) (p b) ^ 2 - dist (p b) (p c) ^ 2) ^ 2 =
        4 * ((a - b) * (b - c) * (c - a)) ^ 2 := by simp only [p, e2Pt_dist_sq]; ring
    have h0 : 4 * ((a - b) * (b - c) * (c - a)) ^ 2 = 0 := by rw [← hsq, ← h]; ring
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hbc))
      (sub_ne_zero.mpr hac.symm)) (by linarith)
  refine (AngleSpace.isNonDegeneratePolygon_def _ _).mpr ⟨fun i j hij ↦ ?_,
    fun i j k hij hjk hik hc ↦ ?_⟩
  · have h0 : dist (p (i : ℝ)) (p (j : ℝ)) ^ 2 = 0 := by
      change p (i : ℝ) = p (j : ℝ) at hij; rw [hij, dist_self, sq, mul_zero]
    simp only [p, e2Pt_dist_sq] at h0
    have hsub : ((i : ℝ) - (j : ℝ)) ^ 2 = 0 := by
      linarith [sq_nonneg ((i : ℝ) - (j : ℝ)), sq_nonneg ((i : ℝ) ^ 2 - (j : ℝ) ^ 2)]
    exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)))
  · have neR : ∀ {u v : Fin n}, u ≠ v → (u : ℝ) ≠ (v : ℝ) :=
      fun h e ↦ h (Fin.ext (Nat.cast_injective e))
    simp only [AngleSpace.collinear_iff, AngleSpace.ofInnerProductSpace_between] at hc
    rcases hc with hb | hb | hb
    · exact hnb (neR hij.symm) (neR hik) (neR hjk) hb
    · exact hnb (neR hij) (neR hjk) (neR hik) hb
    · exact hnb (neR hik) (neR hjk.symm) (neR hij) hb

/-- Unconditional non-degenerate joint-hypothesis witness for `PentagonCondition`,
`HexagonCondition`, and `SatisfiesGlobalCompatibilityII` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem pentagonHexagon_witness_euclideanTwo :
    let S := Metric.AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))
    S.IsEuclidean ∧ SatisfiesTetragonMetrizability S ∧ SatisfiesGlobalCompatibilityII S ∧
      ∃ (x5 : Fin 5 → EuclideanSpace ℝ (Fin 2)) (x6 : Fin 6 → EuclideanSpace ℝ (Fin 2)),
        S.IsNonDegeneratePolygon x5 ∧ S.IsNonDegeneratePolygon x6 ∧
        PentagonCondition S (x5 0) (x5 1) (x5 2) (x5 3) (x5 4) ∧
        HexagonCondition S (x6 0) (x6 1) (x6 2) (x6 3) (x6 4) (x6 5) := by
  intro S
  have heuc : S.IsEuclidean := Metric.isEuclidean_ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))
  have hm : S.IsEuclideanCompatibleMetric inferInstance :=
    Metric.isEuclideanCompatibleMetric_ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))
  have tv := @tetragonVertexCondition_of_isEuclideanCompatible _ S _ hm
  have hmet : SatisfiesTetragonMetrizability S :=
    satisfiesTetragonMetrizability_iff.mpr fun a b c d hab hac had hbc hbd hcd h1 h2 h3 h4 ↦
      ⟨tv hbc hbd hab.symm hcd hac.symm had.symm
          (fun h ↦ h1 h.perm_312) (fun h ↦ h3 h.perm_312) (fun h ↦ h2 h.perm_312),
        tv hac had hab hcd hbc.symm hbd.symm
          (fun h ↦ h1 h.perm_132) (fun h ↦ h4 h.perm_312) (fun h ↦ h2 h.perm_132),
        tv hab had hac hbd hbc hcd.symm h1 (fun h ↦ h4 h.perm_132) (fun h ↦ h3 h.perm_132),
        tv hab hac had hbc hbd hcd h2 h4 h3⟩
  let x5 : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun i ↦ e2Pt (i : ℝ) ((i : ℝ) ^ 2)
  let x6 : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun i ↦ e2Pt (i : ℝ) ((i : ℝ) ^ 2)
  have hx5 : S.IsNonDegeneratePolygon x5 := parabola_isNonDegeneratePolygon 5
  have hx6 : S.IsNonDegeneratePolygon x6 := parabola_isNonDegeneratePolygon 6
  refine ⟨heuc, hmet, satisfiesGlobalCompatibilityII_of_ec heuc hmet, x5, x6, hx5, hx6, ?_, ?_⟩
  · exact pentagonCondition_of_tetragonMetrizability heuc hmet hx5
  · exact hexagonCondition_of_tetragonMetrizability heuc hmet hx6

end GluingAndNecessity

end Papers.arxiv_2011_12152

end
