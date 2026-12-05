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
public import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Sections 2, 3, and 5: Axiomatic Angle Spaces, Trivial Spaces, and Stewart's Criterion

Formalization of Section 2 (, `manuscript.tex:193–254`), Section 3
(, `manuscript.tex:276`), and Section 5 (,
`manuscript.tex:873–874`) of L. Felipe Prieto-Martínez, *A solution to two old problems by Menger
concerning angle spaces* (`arXiv:2011.12152v3`):

1. **Section 2 definitions and bridges (, `manuscript.tex:198–245`)**:
   - The nondegenerate hinge domain `Papers.arxiv_2011_12152.X3Star` ($\mathcal X^{3*}$) and
     abbreviations connecting the paper's terminology (Euclidean-compatible metrics, Euclidean angle
     spaces, trivial/non-trivial angle spaces, non-degenerate polygons, conformal maps, and
     conformal embeddings) to `Metric.AngleSpace`.
   - `IsBetweennessV3` (Definition 3, `(B1)–(B4)` without assuming `menger`), together with
     `isPseudometricBetweenness_of_isBetweennessV3_of_isAngleFunction`,
     `isStrongBetweenness_of_isBetweennessV3_of_isAngleFunction`, and `angleSpaceOfV3Betweenness`
     bridging `v3` Definition 3 + Definition 4 to `Metric.AngleSpace`,
     alongside the pseudometric-betweenness bridge
     `isStrongBetweenness_of_isPseudometricBetweenness_of_isAngleFunction` and
     `angleSpaceOfPseudometricBetweenness`.
2. **Section 2–3 metric betweenness compatibility and trivial spaces (`manuscript.tex:152–153, 223,
   254, 276`)**: coincidence of axiomatic betweenness and `Metric.StrictBetween` for
   Euclidean-compatible metrics (`between_iff_strictBetween_of_isEuclideanCompatible`), and
   construction of a four-point trivial angle space admitting both a one-parameter scalar family of
   compatible metrics and two non-proportional compatible metrics
   (`trivialAngleSpace_exists_nonProportional_metrics`).
3. **Section 5 (, `manuscript.tex:873–874`): Stewart counterexample and
   characterizations**:
   - `stewartCounterexampleMetric` witnessing the assertion at `manuscript.tex:873` ("But this
     function may fail to satisfy the Axiom of Collinearity")
     (`not_exists_euclideanCompatible_angleSpace_stewartCounterexample`).
   - Characterization of metric spaces admitting a Euclidean-compatible angle space via Stewart's
     relation (`exists_euclideanCompatible_angleSpace_iff_unrestrictedStewart`), together with the
     non-collinear-triple variants (`SatisfiesStewartTriangleCondition`,
     `SatisfiesStewartCondition`, `satisfiesStewartTriangleCondition_fourCycleMetricSpace`,
     `not_exists_euclideanCompatible_angleSpace_fourCycleMetricSpace`,
     `exists_euclideanCompatible_angleSpace_iff_stewartTriangle_of_isStrongBetweenness`,
     `exists_euclideanCompatible_angleSpace_iff_stewart_of_isStrongBetweenness`, and
     `satisfiesStewartLiteralTypo_stewartCounterexample`).

All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2011_12152

/-! ### Section 2: Definitions and Abbreviations -/

section Definitions

/-- The set $\mathcal X^{3*} = \{(a, b, c) \in \mathcal X^3 : a \neq b \text{ and } c \neq b\}$
of nondegenerate hinges in `X` (`manuscript.tex:124`, Definition 4 ,
`manuscript.tex:227`). -/
@[expose] def X3Star (X : Type*) : Type _ :=
  {t : X × X × X // t.1 ≠ t.2.1 ∧ t.2.2 ≠ t.2.1}

/-- Unfolding characterization of `X3Star`. -/
theorem x3Star_def (X : Type*) :
    X3Star X = {t : X × X × X // t.1 ≠ t.2.1 ∧ t.2.2 ≠ t.2.1} := rfl

/-- Distinctness characterization for elements of `X3Star`. -/
theorem x3Star_property_iff {X : Type*} (t : X3Star X) :
    t.1.1 ≠ t.1.2.1 ∧ t.1.2.2 ≠ t.1.2.1 := t.2

/-- A metric `m` on `X` is Euclidean-compatible with an angle space `S` if the Euclidean law of
cosines holds on every nondegenerate hinge. -/
abbrev IsEuclideanCompatible {X : Type*} (S : Metric.AngleSpace X) (m : MetricSpace X) : Prop :=
  S.IsEuclideanCompatibleMetric m

/-- An angle space `S` is Euclidean if the interior angles of every nondegenerate triangle sum to
`π`. -/
abbrev IsEuclideanAngleSpace {X : Type*} (S : Metric.AngleSpace X) : Prop :=
  S.IsEuclidean

/-- An angle space `S` is trivial if every triple of pairwise distinct points is collinear. -/
abbrev IsTrivialAngleSpace {X : Type*} (S : Metric.AngleSpace X) : Prop :=
  S.IsTrivial

/-- An angle space `S` is non-trivial if it admits at least one non-collinear triple of pairwise
distinct points. -/
abbrev IsNonTrivialAngleSpace {X : Type*} (S : Metric.AngleSpace X) : Prop :=
  S.IsNonTrivial

/-- An `n`-tuple `x : Fin n → X` is a non-degenerate polygon in `S` if its vertices are pairwise
distinct and no three distinct vertices are collinear. -/
abbrev IsNonDegeneratePolygon {X : Type*} (S : Metric.AngleSpace X) {n : ℕ}
    (x : Fin n → X) : Prop :=
  S.IsNonDegeneratePolygon x

/-- A map between angle spaces is a conformal equivalence (`Metric.AngleSpace.IsConformalMap`,
`manuscript.tex:254`) if it is a bijective betweenness- and angle-preserving map (preserving all
nondegenerate angles). -/
abbrev IsConformal {X Y : Type*} (S₁ : Metric.AngleSpace X) (S₂ : Metric.AngleSpace Y)
    (f : X → Y) : Prop :=
  S₁.IsConformalMap S₂ f

/-- A map between angle spaces is a conformal embedding if it is injective and preserves
betweenness and all nondegenerate angles. -/
abbrev IsConformalEmbedding {X Y : Type*} (S₁ : Metric.AngleSpace X) (S₂ : Metric.AngleSpace Y)
    (f : X → Y) : Prop :=
  S₁.IsConformalEmbedding S₂ f

end Definitions

/-! ### Section 2: Betweenness Axioms and Angle Space Bridges -/

section BetweennessBridges

private lemma collinearBetween_of_mem_triple {X : Type*} {B : X → X → X → Prop}
    [Metric.IsPseudometricBetweenness B] {r₁ r₂ r₃ a b c : X} (hr : B r₁ r₂ r₃)
    (ha : a ∈ ({r₁, r₂, r₃} : Set X)) (hb : b ∈ ({r₁, r₂, r₃} : Set X))
    (hc : c ∈ ({r₁, r₂, r₃} : Set X)) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Metric.CollinearBetween B a b c := by
  rw [Metric.collinearBetween_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hbc
    | exact absurd rfl hac
    | exact Or.inr (Or.inl hr)
    | exact Or.inr (Or.inl (Metric.IsPseudometricBetweenness.symm hr))
    | exact Or.inl hr
    | exact Or.inl (Metric.IsPseudometricBetweenness.symm hr)
    | exact Or.inr (Or.inr hr)
    | exact Or.inr (Or.inr (Metric.IsPseudometricBetweenness.symm hr))

private lemma collinearBetween_on_ray_intersection_of_isAngleFunction {X : Type*}
    {B : X → X → X → Prop} [Metric.IsPseudometricBetweenness B] {ang : X → X → X → ℝ}
    (hang : Metric.IsAngleFunction B ang) {u v p q : X} (huv : u ≠ v) (hup : u ≠ p)
    (hvp : v ≠ p) (huq : u ≠ q) (hvq : v ≠ q) (hpq : p ≠ q)
    (hp_col : Metric.CollinearBetween B u p v) (hq_col : Metric.CollinearBetween B u q v) :
    Metric.CollinearBetween B u p q := by
  refine Metric.CollinearBetween.symm_left ?_
  rw [hang.first_collinearity hup.symm huq.symm hpq]
  have hp_ang := (hang.first_collinearity hup.symm huv.symm hvp.symm).mp hp_col.symm_left
  have hq_ang := (hang.first_collinearity huq.symm huv.symm hvq.symm).mp hq_col.symm_left
  rcases hp_ang with hp0 | hppi <;> rcases hq_ang with hq0 | hqpi
  · rcases (hang.eq_zero_iff hup.symm huv.symm).mp hp0 with rfl | hupv | huvp
    · exact absurd rfl hvp
    · exact Or.inl ((hang.comm hup.symm huq.symm).trans
        ((hang.ray_eq_right huq.symm hup.symm hupv).trans hq0))
    · exact Or.inl ((hang.comm hup.symm huq.symm).trans
        ((hang.ray_eq_right huq.symm huv.symm huvp).symm.trans hq0))
  · rcases (hang.eq_zero_iff hup.symm huv.symm).mp hp0 with rfl | hupv | huvp
    · exact absurd rfl hvp
    · exact Or.inr ((hang.comm hup.symm huq.symm).trans
        ((hang.ray_eq_right huq.symm hup.symm hupv).trans hqpi))
    · exact Or.inr ((hang.comm hup.symm huq.symm).trans
        ((hang.ray_eq_right huq.symm huv.symm huvp).symm.trans hqpi))
  · rcases (hang.eq_zero_iff huq.symm huv.symm).mp hq0 with rfl | huqv | huvq
    · exact absurd rfl hvq
    · exact Or.inr ((hang.ray_eq_right hup.symm huq.symm huqv).trans hppi)
    · exact Or.inr ((hang.ray_eq_right hup.symm huv.symm huvq).symm.trans hppi)
  · have hpuv : B p u v := (hang.eq_pi_iff hup.symm huv.symm).mp hppi
    have hquv : B q u v := (hang.eq_pi_iff huq.symm huv.symm).mp hqpi
    have hvup : B v u p := Metric.IsPseudometricBetweenness.symm hpuv
    have hvuq : B v u q := Metric.IsPseudometricBetweenness.symm hquv
    have hpvu0 : ang p v u = 0 :=
      (hang.eq_zero_iff hvp.symm huv).mpr (Or.inr (Or.inr hvup))
    have hpvq0 : ang p v q = 0 :=
      (hang.ray_eq_right hvp.symm huv hvuq).symm.trans hpvu0
    rcases (hang.eq_zero_iff hvp.symm hvq.symm).mp hpvq0 with rfl | hvpq | hvqp
    · exact absurd rfl hpq
    · exact (hang.first_collinearity hup.symm huq.symm hpq).mp
        ((Metric.collinearBetween_iff).mpr
          (Or.inl (Metric.IsPseudometricBetweenness.inner_left hvup hvpq).2))
    · exact (hang.first_collinearity hup.symm huq.symm hpq).mp
        ((Metric.collinearBetween_iff).mpr (Or.inr (Or.inr
          (Metric.IsPseudometricBetweenness.symm
            (Metric.IsPseudometricBetweenness.inner_left hvuq hvqp).2))))

/-- **Section 2 (, `manuscript.tex:198–245`)**: if a ternary relation `B` satisfies
the axioms of pseudometric betweenness and admits a compatible angle function `ang`, then `B`
satisfies strong transitivity (`Metric.IsStrongBetweenness B`). -/
theorem isStrongBetweenness_of_isPseudometricBetweenness_of_isAngleFunction {X : Type*}
    {B : X → X → X → Prop} [Metric.IsPseudometricBetweenness B] {ang : X → X → X → ℝ}
    (hang : Metric.IsAngleFunction B ang) :
    Metric.IsStrongBetweenness B where
  inner_trans {a b c d} habc hbcd := by
    obtain ⟨hab, hbc, _⟩ := Metric.IsPseudometricBetweenness.ne_of_rel habc
    obtain ⟨_, hcd, hbd⟩ := Metric.IsPseudometricBetweenness.ne_of_rel hbcd
    have habc_pi : ang a b c = Real.pi := (hang.eq_pi_iff hab hbc.symm).mpr habc
    have habd_pi : ang a b d = Real.pi :=
      (hang.ray_eq_right hab hbc.symm hbcd).symm.trans habc_pi
    have habd : B a b d := (hang.eq_pi_iff hab hbd.symm).mp habd_pi
    exact ⟨habd, (Metric.IsPseudometricBetweenness.inner_right habd hbcd).2⟩
  strong_trans {p₁ p₂ p₃ q₁ q₂ q₃} hp hq u v huv huP huQ hvP hvQ x y z hxy hyz hxz hx hy hz := by
    by_cases hxyzP : x ∈ ({p₁, p₂, p₃} : Set X) ∧ y ∈ ({p₁, p₂, p₃} : Set X) ∧
        z ∈ ({p₁, p₂, p₃} : Set X)
    · exact collinearBetween_of_mem_triple hp hxyzP.1 hxyzP.2.1 hxyzP.2.2 hxy hyz hxz
    by_cases hxyzQ : x ∈ ({q₁, q₂, q₃} : Set X) ∧ y ∈ ({q₁, q₂, q₃} : Set X) ∧
        z ∈ ({q₁, q₂, q₃} : Set X)
    · exact collinearBetween_of_mem_triple hq hxyzQ.1 hxyzQ.2.1 hxyzQ.2.2 hxy hyz hxz
    have extract_third : ∀ {r₁ r₂ r₃ : X}, r₁ ≠ r₂ → r₂ ≠ r₃ → r₁ ≠ r₃ →
        u ∈ ({r₁, r₂, r₃} : Set X) → v ∈ ({r₁, r₂, r₃} : Set X) →
        ∃ w ∈ ({r₁, r₂, r₃} : Set X), ∀ t ∈ ({r₁, r₂, r₃} : Set X), t = u ∨ t = v ∨ t = w := by
      intro r₁ r₂ r₃ _ _ _ huR hvR
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huR hvR ⊢
      rcases huR with rfl | rfl | rfl <;> rcases hvR with hvu | hvu | hvu <;>
        first
        | exact absurd hvu.symm huv
        | exact ⟨r₃, Or.inr (Or.inr rfl), fun t ht ↦ by grind⟩
        | exact ⟨r₂, Or.inr (Or.inl rfl), fun t ht ↦ by grind⟩
        | exact ⟨r₁, Or.inl rfl, fun t ht ↦ by grind⟩
    obtain ⟨hp12, hp23, hp13⟩ := Metric.IsPseudometricBetweenness.ne_of_rel hp
    obtain ⟨hq12, hq23, hq13⟩ := Metric.IsPseudometricBetweenness.ne_of_rel hq
    obtain ⟨p, hpP, hP_sub⟩ := extract_third hp12 hp23 hp13 huP hvP
    obtain ⟨q, hqQ, hQ_sub⟩ := extract_third hq12 hq23 hq13 huQ hvQ
    have hmem_union : ∀ t ∈ ({p₁, p₂, p₃, q₁, q₂, q₃} : Set X),
        t = u ∨ t = v ∨ t = p ∨ t = q := by
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind :
          t ∈ ({p₁, p₂, p₃} : Set X) ∨ t ∈ ({q₁, q₂, q₃} : Set X)) with htP | htQ
      · rcases hP_sub t htP with rfl | rfl | rfl <;> simp
      · rcases hQ_sub t htQ with rfl | rfl | rfl <;> simp
    have hx4 := hmem_union x hx; have hy4 := hmem_union y hy; have hz4 := hmem_union z hz
    have inP_of : ∀ {w : X}, w ∈ ({p₁, p₂, p₃} : Set X) → ∀ t,
        t = u ∨ t = v ∨ t = p ∨ t = w → t ∈ ({p₁, p₂, p₃} : Set X) := by
      rintro w hw t (rfl | rfl | rfl | rfl) <;> assumption
    have inQ_of : ∀ {w : X}, w ∈ ({q₁, q₂, q₃} : Set X) → ∀ t,
        t = u ∨ t = v ∨ t = w ∨ t = q → t ∈ ({q₁, q₂, q₃} : Set X) := by
      rintro w hw t (rfl | rfl | rfl | rfl) <;> assumption
    have hpq : p ≠ q :=
      fun e ↦ hxyzP ⟨inP_of hpP _ (e ▸ hx4), inP_of hpP _ (e ▸ hy4), inP_of hpP _ (e ▸ hz4)⟩
    have hpu : p ≠ u :=
      fun e ↦ hxyzQ ⟨inQ_of huQ _ (e ▸ hx4), inQ_of huQ _ (e ▸ hy4), inQ_of huQ _ (e ▸ hz4)⟩
    have hpv : p ≠ v :=
      fun e ↦ hxyzQ ⟨inQ_of hvQ _ (e ▸ hx4), inQ_of hvQ _ (e ▸ hy4), inQ_of hvQ _ (e ▸ hz4)⟩
    have hqu : q ≠ u :=
      fun e ↦ hxyzP ⟨inP_of huP _ (e ▸ hx4), inP_of huP _ (e ▸ hy4), inP_of huP _ (e ▸ hz4)⟩
    have hqv : q ≠ v :=
      fun e ↦ hxyzP ⟨inP_of hvP _ (e ▸ hx4), inP_of hvP _ (e ▸ hy4), inP_of hvP _ (e ▸ hz4)⟩
    have hupv : Metric.CollinearBetween B u p v :=
      collinearBetween_of_mem_triple hp huP hpP hvP hpu.symm hpv huv
    have huqv : Metric.CollinearBetween B u q v :=
      collinearBetween_of_mem_triple hq huQ hqQ hvQ hqu.symm hqv huv
    have hupq : Metric.CollinearBetween B u p q :=
      collinearBetween_on_ray_intersection_of_isAngleFunction hang huv hpu.symm hpv.symm
        hqu.symm hqv.symm hpq hupv huqv
    have hvpq : Metric.CollinearBetween B v p q :=
      collinearBetween_on_ray_intersection_of_isAngleFunction hang huv.symm hpv.symm hpu.symm
        hqv.symm hqu.symm hpq hupv.perm_321 huqv.perm_321
    have hcol4 : ∀ {a b c : X}, a ≠ b → b ≠ c → a ≠ c →
        a = u ∨ a = v ∨ a = p ∨ a = q → b = u ∨ b = v ∨ b = p ∨ b = q →
        c = u ∨ c = v ∨ c = p ∨ c = q → Metric.CollinearBetween B a b c := by
      intro a b c hab hbc hac ha hb hc
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac |
          exact hupv | exact hupv.perm_132 | exact hupv.perm_213 | exact hupv.perm_231 |
          exact hupv.perm_312 | exact hupv.perm_321 | exact huqv | exact huqv.perm_132 |
          exact huqv.perm_213 | exact huqv.perm_231 | exact huqv.perm_312 | exact huqv.perm_321 |
          exact hupq | exact hupq.perm_132 | exact hupq.perm_213 | exact hupq.perm_231 |
          exact hupq.perm_312 | exact hupq.perm_321 | exact hvpq | exact hvpq.perm_132 |
          exact hvpq.perm_213 | exact hvpq.perm_231 | exact hvpq.perm_312 | exact hvpq.perm_321
    exact hcol4 hxy hyz hxz hx4 hy4 hz4

/-- Constructor upgrading a pseudometric betweenness relation equipped with a compatible angle
function to a `Metric.AngleSpace`. -/
@[expose] def angleSpaceOfPseudometricBetweenness {X : Type*} {B : X → X → X → Prop}
    [Metric.IsPseudometricBetweenness B] {ang : X → X → X → ℝ}
    (hang : Metric.IsAngleFunction B ang) : Metric.AngleSpace X where
  between := B
  angle := ang
  isStrongBetweenness := isStrongBetweenness_of_isPseudometricBetweenness_of_isAngleFunction hang
  isAngleFunction := hang

@[simp]
theorem angleSpaceOfPseudometricBetweenness_between {X : Type*} {B : X → X → X → Prop}
    [Metric.IsPseudometricBetweenness B] {ang : X → X → X → ℝ}
    (hang : Metric.IsAngleFunction B ang) :
    (angleSpaceOfPseudometricBetweenness hang).between = B := rfl

@[simp]
theorem angleSpaceOfPseudometricBetweenness_angle {X : Type*} {B : X → X → X → Prop}
    [Metric.IsPseudometricBetweenness B] {ang : X → X → X → ℝ}
    (hang : Metric.IsAngleFunction B ang) :
    (angleSpaceOfPseudometricBetweenness hang).angle = ang := rfl

/-- **Section 2, Definition 3 (, `manuscript.tex:198–214`)**: axiomatic
betweenness relation `B` satisfying `(B1)` distinctness (`ne_of_rel`), `(B2)` endpoint symmetry
(`symm`), `(B3)` left-swap asymmetry (`not_swap_left`), and `(B4)` strong transitivity
(`strong_trans`), without assuming Menger's four-point transitivity `menger`. -/
class IsBetweennessV3 {V : Type*} (B : V → V → V → Prop) : Prop where
  /-- `(B1)`: any related triple consists of three pairwise distinct points. -/
  ne_of_rel {a b c : V} : B a b c → a ≠ b ∧ b ≠ c ∧ a ≠ c
  /-- `(B2)`: endpoint symmetry `B a b c → B c b a`. -/
  symm {a b c : V} : B a b c → B c b a
  /-- `(B3)`: left-swap asymmetry `B a b c → ¬ B b a c`. -/
  not_swap_left {a b c : V} : B a b c → ¬ B b a c
  /-- `(B4)`: strong transitivity across two collinear triples sharing two distinct points. -/
  strong_trans {p₁ p₂ p₃ q₁ q₂ q₃ : V} : B p₁ p₂ p₃ → B q₁ q₂ q₃ →
    ∀ u v, u ≠ v → u ∈ ({p₁, p₂, p₃} : Set V) → u ∈ ({q₁, q₂, q₃} : Set V) →
      v ∈ ({p₁, p₂, p₃} : Set V) → v ∈ ({q₁, q₂, q₃} : Set V) →
      ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
        x ∈ ({p₁, p₂, p₃, q₁, q₂, q₃} : Set V) →
        y ∈ ({p₁, p₂, p₃, q₁, q₂, q₃} : Set V) →
        z ∈ ({p₁, p₂, p₃, q₁, q₂, q₃} : Set V) →
        Metric.CollinearBetween B x y z

/-- **Section 2, Definitions 3–4 (, `manuscript.tex:198–245`)**: every `v3`
betweenness relation `B` (`(B1)–(B4)`) equipped with a compatible angle function `ang` satisfies
Menger's four-point transitivity `menger`, and hence is a `Metric.IsPseudometricBetweenness`. -/
theorem isPseudometricBetweenness_of_isBetweennessV3_of_isAngleFunction {X : Type*}
    {B : X → X → X → Prop} [IsBetweennessV3 B] {ang : X → X → X → ℝ}
    (hang : Metric.IsAngleFunction B ang) :
    Metric.IsPseudometricBetweenness B where
  ne_of_rel := IsBetweennessV3.ne_of_rel
  symm := IsBetweennessV3.symm
  not_swap_left := IsBetweennessV3.not_swap_left
  menger {a b c d} habc hacd := by
    obtain ⟨hab, hbc, hac⟩ := IsBetweennessV3.ne_of_rel habc
    obtain ⟨_, hcd, _⟩ := IsBetweennessV3.ne_of_rel hacd
    have hbd : b ≠ d := by
      intro h
      subst h
      exact IsBetweennessV3.not_swap_left (IsBetweennessV3.symm habc)
        (IsBetweennessV3.symm hacd)
    have hcb_pi : ang d c b = Real.pi := by
      rw [hang.ray_eq_right hcd.symm hbc (IsBetweennessV3.symm habc)]
      exact (hang.eq_pi_iff hcd.symm hac).mpr (IsBetweennessV3.symm hacd)
    have hbcd : B b c d :=
      IsBetweennessV3.symm ((hang.eq_pi_iff hcd.symm hbc).mp hcb_pi)
    have habd_pi : ang a b d = Real.pi := by
      rw [← hang.ray_eq_right hab hbc.symm hbcd]
      exact (hang.eq_pi_iff hab hbc.symm).mpr habc
    have habd : B a b d := (hang.eq_pi_iff hab hbd.symm).mp habd_pi
    exact ⟨habd, hbcd⟩

/-- **Section 2, Definitions 3–4 (, `manuscript.tex:198–245`)**: every `v3`
betweenness relation `B` equipped with a compatible angle function `ang` satisfies
`Metric.IsStrongBetweenness B`. -/
theorem isStrongBetweenness_of_isBetweennessV3_of_isAngleFunction {X : Type*}
    {B : X → X → X → Prop} [IsBetweennessV3 B] {ang : X → X → X → ℝ}
    (hang : Metric.IsAngleFunction B ang) :
    Metric.IsStrongBetweenness B :=
  let hp : Metric.IsPseudometricBetweenness B :=
    isPseudometricBetweenness_of_isBetweennessV3_of_isAngleFunction hang
  { toIsPseudometricBetweenness := hp
    inner_trans := fun {a b c d} habc hbcd ↦ by
      obtain ⟨hab, hbc, _⟩ := IsBetweennessV3.ne_of_rel habc
      obtain ⟨_, _, hbd⟩ := IsBetweennessV3.ne_of_rel hbcd
      have habd_pi : ang a b d = Real.pi := by
        rw [← hang.ray_eq_right hab hbc.symm hbcd]
        exact (hang.eq_pi_iff hab hbc.symm).mpr habc
      have habd : B a b d := (hang.eq_pi_iff hab hbd.symm).mp habd_pi
      exact ⟨habd, (@Metric.IsPseudometricBetweenness.inner_right X B hp a b c d habd hbcd).2⟩
    strong_trans := IsBetweennessV3.strong_trans }

/-- Constructor upgrading a `v3` betweenness relation (`IsBetweennessV3 B`) equipped with a
compatible angle function `ang` to a `Metric.AngleSpace` (Section 2, Definitions 3–4,
`manuscript.tex:198–245`). -/
@[expose] def angleSpaceOfV3Betweenness {X : Type*} {B : X → X → X → Prop} [IsBetweennessV3 B]
    {ang : X → X → X → ℝ} (hang : Metric.IsAngleFunction B ang) : Metric.AngleSpace X where
  between := B
  angle := ang
  isStrongBetweenness := isStrongBetweenness_of_isBetweennessV3_of_isAngleFunction hang
  isAngleFunction := hang

@[simp]
theorem angleSpaceOfV3Betweenness_between {X : Type*} {B : X → X → X → Prop} [IsBetweennessV3 B]
    {ang : X → X → X → ℝ} (hang : Metric.IsAngleFunction B ang) :
    (angleSpaceOfV3Betweenness hang).between = B := rfl

@[simp]
theorem angleSpaceOfV3Betweenness_angle {X : Type*} {B : X → X → X → Prop} [IsBetweennessV3 B]
    {ang : X → X → X → ℝ} (hang : Metric.IsAngleFunction B ang) :
    (angleSpaceOfV3Betweenness hang).angle = ang := rfl

private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (![x, y] : Fin 2 → ℝ)

private lemma pt2_dist (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_norm]
  refine ((Real.sqrt_eq_iff_mul_self_eq (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (norm_nonneg _)).mpr ?_).symm
  rw [← sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [pt2, Fin.sum_univ_two, sq]

private lemma pt2_d {x₁ y₁ x₂ y₂ r : ℝ} (h1 : 0 ≤ r) (h2 : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = r ^ 2) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) = r := by rw [pt2_dist, h2, Real.sqrt_sq h1]

/-- Non-degenerate witness for `IsBetweennessV3` and `angleSpaceOfV3Betweenness` on `ℝ²`. -/
theorem betweennessBridges_witness_euclideanTwo :
    ∃ (instV3 : IsBetweennessV3 (@Metric.StrictBetween (EuclideanSpace ℝ (Fin 2)) _))
      (ang : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → ℝ)
      (hang : Metric.IsAngleFunction (@Metric.StrictBetween (EuclideanSpace ℝ (Fin 2)) _) ang)
      (p q r s : EuclideanSpace ℝ (Fin 2)),
      let hp := @isPseudometricBetweenness_of_isBetweennessV3_of_isAngleFunction _ _ instV3 _ hang
      let S := @angleSpaceOfV3Betweenness _ _ instV3 _ hang
      S = @angleSpaceOfPseudometricBetweenness _ _ hp _ hang ∧
        Metric.StrictBetween p q r ∧ S.between p q r ∧
        p ≠ q ∧ q ≠ s ∧ p ≠ s ∧ ¬ S.Collinear p q s ∧ S.IsNonTrivial := by
  have instV3 : IsBetweennessV3 (@Metric.StrictBetween (EuclideanSpace ℝ (Fin 2)) _) :=
    ⟨Metric.IsPseudometricBetweenness.ne_of_rel, Metric.IsPseudometricBetweenness.symm,
      Metric.IsPseudometricBetweenness.not_swap_left, Metric.IsStrongBetweenness.strong_trans⟩
  let S₀ := Metric.AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))
  have hang : Metric.IsAngleFunction (@Metric.StrictBetween (EuclideanSpace ℝ (Fin 2)) _)
      S₀.angle := by
    have h := S₀.isAngleFunction
    rwa [Metric.AngleSpace.ofInnerProductSpace_between (EuclideanSpace ℝ (Fin 2))] at h
  have d1 : dist (pt2 0 0) (pt2 3 0) = 3 := pt2_d (by norm_num) (by norm_num)
  have d2 : dist (pt2 3 0) (pt2 6 0) = 3 := pt2_d (by norm_num) (by norm_num)
  have d3 : dist (pt2 0 0) (pt2 6 0) = 6 := pt2_d (by norm_num) (by norm_num)
  have d4 : dist (pt2 0 0) (pt2 0 4) = 4 := pt2_d (by norm_num) (by norm_num)
  have d5 : dist (pt2 3 0) (pt2 0 4) = 5 := pt2_d (by norm_num) (by norm_num)
  have hbet : Metric.StrictBetween (pt2 0 0) (pt2 3 0) (pt2 6 0) :=
    ⟨dist_pos.mp (by linarith), dist_pos.mp (by linarith), dist_pos.mp (by linarith), by linarith⟩
  have hncol : ¬ (@angleSpaceOfV3Betweenness _ _ instV3 _ hang).Collinear
      (pt2 0 0) (pt2 3 0) (pt2 0 4) := by
    rw [Metric.AngleSpace.collinear_def, angleSpaceOfV3Betweenness_between,
      Metric.collinearBetween_iff]
    rintro (⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩) <;>
      linarith [dist_comm (pt2 3 0) (pt2 0 0), dist_comm (pt2 0 4) (pt2 3 0)]
  refine ⟨instV3, _, hang, pt2 0 0, pt2 3 0, pt2 6 0, pt2 0 4, rfl, hbet, ?_,
    hbet.1, dist_pos.mp (by linarith), dist_pos.mp (by linarith), hncol,
    (Metric.AngleSpace.isNonTrivial_def _).mpr
      ⟨_, _, _, hbet.1, dist_pos.mp (by linarith), dist_pos.mp (by linarith), hncol⟩⟩
  rwa [angleSpaceOfV3Betweenness_between]

end BetweennessBridges

/-! ### Sections 2–3: Betweenness Compatibility and Trivial Angle Spaces -/

section CompatibilityAndTrivial

private lemma cos_angle_eq_comparisonCos_of_isEuclideanCompatible {X : Type*}
    {S : Metric.AngleSpace X} {m : MetricSpace X}
    (h : S.IsEuclideanCompatibleMetric m) {b a c : X} (hba : b ≠ a) (hca : c ≠ a) :
    Real.cos (S.angle b a c) = @Metric.comparisonCos X m.toPseudoMetricSpace a b c := by
  let : MetricSpace X := m
  have hcos := (Metric.AngleSpace.isEuclideanCompatibleMetric_iff.mp h) hba hca
  have hab_pos : 0 < dist a b := dist_pos.mpr hba.symm
  have hac_pos : 0 < dist a c := dist_pos.mpr hca.symm
  have hden : 2 * dist a b * dist a c ≠ 0 := by positivity
  rw [Metric.comparisonCos_def, eq_div_iff hden]
  linarith

private lemma angle_eq_comparisonAngle_of_isEuclideanCompatible {X : Type*}
    {S : Metric.AngleSpace X} {m : MetricSpace X}
    (h : S.IsEuclideanCompatibleMetric m) {b a c : X} (hba : b ≠ a) (hca : c ≠ a) :
    S.angle b a c = @Metric.comparisonAngle X m.toPseudoMetricSpace a b c := by
  let : MetricSpace X := m
  rw [Metric.comparisonAngle_def, ← cos_angle_eq_comparisonCos_of_isEuclideanCompatible h hba hca,
    Real.arccos_cos (S.isAngleFunction.nonneg hba hca) (S.isAngleFunction.le_pi hba hca)]

/-- **Section 2 (, `manuscript.tex:223, 254`, )**: if an angle
space `S` admits a Euclidean-compatible metric `m`, then `S.between` coincides with strict metric
betweenness `@Metric.StrictBetween X m.toDist`. -/
theorem between_iff_strictBetween_of_isEuclideanCompatible {X : Type*}
    {S : Metric.AngleSpace X} {m : MetricSpace X}
    (h : S.IsEuclideanCompatibleMetric m) (a b c : X) :
    S.between a b c ↔ @Metric.StrictBetween X m.toDist a b c := by
  let : MetricSpace X := m
  constructor
  · intro habc
    obtain ⟨hab, hbc, hac⟩ := Metric.IsPseudometricBetweenness.ne_of_rel habc
    have hpi : S.angle a b c = Real.pi :=
      (S.isAngleFunction.eq_pi_iff hab hbc.symm).mpr habc
    have hlaw := (Metric.AngleSpace.isEuclideanCompatibleMetric_iff.mp h) hab hbc.symm
    rw [hpi, Real.cos_pi, dist_comm b a] at hlaw
    have hsq : dist a c ^ 2 = (dist a b + dist b c) ^ 2 := by linarith
    have heq : dist a c = dist a b + dist b c := by
      nlinarith [dist_nonneg (x := a) (y := c), dist_nonneg (x := a) (y := b),
        dist_nonneg (x := b) (y := c)]
    exact ⟨hab, hbc, hac, heq.symm⟩
  · rintro ⟨hab, hbc, _, hd⟩
    rw [← S.isAngleFunction.eq_pi_iff hab hbc.symm,
      angle_eq_comparisonAngle_of_isEuclideanCompatible h hab hbc.symm,
      Metric.comparisonAngle_eq_pi_iff hab hbc.symm]
    exact hd.symm

private def linPos1 : Fin 4 → ℝ := fun i ↦ (i : ℝ)

private def linPos2 : Fin 4 → ℝ := ![0, 1, 2, 4]

private lemma linPos1_injective : Function.Injective linPos1 := by
  intro i j hij
  exact Fin.ext (Nat.cast_injective hij)

private lemma linPos2_injective : Function.Injective linPos2 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (dsimp [linPos2] at hij; norm_num at hij)

@[instance_reducible]
private noncomputable def linMetric1 : MetricSpace (Fin 4) :=
  MetricSpace.induced linPos1 linPos1_injective inferInstance

@[instance_reducible]
private noncomputable def linMetric2 : MetricSpace (Fin 4) :=
  MetricSpace.induced linPos2 linPos2_injective inferInstance

private lemma linPos1_strictBetween_iff (a b c : Fin 4) :
    @Metric.StrictBetween (Fin 4) linMetric1.toDist a b c ↔
      (a < b ∧ b < c) ∨ (c < b ∧ b < a) := by
  simp only [Metric.strictBetween_iff]
  change a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      dist (linPos1 a) (linPos1 b) + dist (linPos1 b) (linPos1 c) =
        dist (linPos1 a) (linPos1 c) ↔ _
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [linPos1, Real.dist_eq] <;> norm_num

private lemma linPos2_strictBetween_iff (a b c : Fin 4) :
    @Metric.StrictBetween (Fin 4) linMetric2.toDist a b c ↔
      (a < b ∧ b < c) ∨ (c < b ∧ b < a) := by
  simp only [Metric.strictBetween_iff]
  change a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      dist (linPos2 a) (linPos2 b) + dist (linPos2 b) (linPos2 c) =
        dist (linPos2 a) (linPos2 c) ↔ _
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [linPos2, Real.dist_eq] <;> norm_num

/-- **Section 3 (, `manuscript.tex:276`)**: there exists a trivial four-point
angle space ordered by `0 < 1 < 2 < 3` that admits both an infinite scalar family of
Euclidean-compatible metrics and two Euclidean-compatible metrics that are not positive scalar
multiples of each other. -/
theorem trivialAngleSpace_exists_nonProportional_metrics :
    ∃ (S : Metric.AngleSpace (Fin 4)) (m₁ m₂ : MetricSpace (Fin 4)),
      S.IsTrivial ∧
      (∀ i j k : Fin 4, i < j → j < k → S.between i j k) ∧
      S.IsEuclideanCompatibleMetric m₁ ∧
      S.IsEuclideanCompatibleMetric m₂ ∧
      (∀ c : ℝ, 0 < c →
        ∃ mc : MetricSpace (Fin 4),
          S.IsEuclideanCompatibleMetric mc ∧
          ∀ x y : Fin 4, @dist (Fin 4) mc.toDist x y = c * @dist (Fin 4) m₁.toDist x y) ∧
      (∀ c : ℝ, 0 < c →
        ∃ x y : Fin 4, @dist (Fin 4) m₂.toDist x y ≠ c * @dist (Fin 4) m₁.toDist x y) := by
  have hiso1 : @Isometry (Fin 4) ℝ linMetric1.toPseudoEMetricSpace inferInstance linPos1 :=
    @Isometry.of_dist_eq (Fin 4) ℝ linMetric1.toPseudoMetricSpace inferInstance linPos1
      fun _ _ ↦ rfl
  have hcol1 : ∀ a b c d : Fin 4, a ≠ b →
      @Metric.StrictBetween (Fin 4) linMetric1.toDist b c d →
      @Metric.comparisonAngle (Fin 4) linMetric1.toPseudoMetricSpace b a c =
        @Metric.comparisonAngle (Fin 4) linMetric1.toPseudoMetricSpace b a d := by
    intro a b c d hab hbcd
    rw [← @Isometry.comparisonAngle_eq (Fin 4) linMetric1.toPseudoMetricSpace ℝ inferInstance
        linPos1 hiso1 b a c,
      ← @Isometry.comparisonAngle_eq (Fin 4) linMetric1.toPseudoMetricSpace ℝ inferInstance
        linPos1 hiso1 b a d,
      ← Metric.AngleSpace.ofInnerProductSpace_angle,
      ← Metric.AngleSpace.ofInnerProductSpace_angle]
    refine (Metric.AngleSpace.ofInnerProductSpace ℝ).isAngleFunction.ray_eq_right
      (linPos1_injective.ne hab) (linPos1_injective.ne hbcd.1.symm) ?_
    rw [Metric.AngleSpace.ofInnerProductSpace_between]
    exact ⟨linPos1_injective.ne hbcd.1, linPos1_injective.ne hbcd.2.1,
      linPos1_injective.ne hbcd.2.2.1, hbcd.2.2.2⟩
  have hfin_col : ∀ x y z : Fin 4, x ≠ y → y ≠ z → x ≠ z →
      ((y < x ∧ x < z) ∨ (z < x ∧ x < y)) ∨
        ((x < y ∧ y < z) ∨ (z < y ∧ y < x)) ∨
        ((x < z ∧ z < y) ∨ (y < z ∧ z < x)) := by
    intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  let S : Metric.AngleSpace (Fin 4) := @Metric.AngleSpace.ofMetricSpace (Fin 4) linMetric1 hcol1
  refine ⟨S, linMetric1, linMetric2, ?_, ?_,
    @Metric.isEuclideanCompatibleMetric_ofMetricSpace (Fin 4) linMetric1 hcol1, ?_, ?_, ?_⟩
  · rw [Metric.AngleSpace.isTrivial_iff]
    intro a b c hab hbc hac
    simp only [S, Metric.AngleSpace.ofMetricSpace_between, linPos1_strictBetween_iff]
    exact hfin_col a b c hab hbc hac
  · intro i j k hij hjk
    simp only [S, Metric.AngleSpace.ofMetricSpace_between, linPos1_strictBetween_iff]
    exact Or.inl ⟨hij, hjk⟩
  · rw [Metric.AngleSpace.isEuclideanCompatibleMetric_iff]
    intro b a c hba hca
    let : MetricSpace (Fin 4) := linMetric2
    have hsb_iff : ∀ x y z : Fin 4, S.between x y z ↔ Metric.StrictBetween x y z := by
      intro x y z
      simp only [S, Metric.AngleSpace.ofMetricSpace_between, linPos1_strictBetween_iff,
        linPos2_strictBetween_iff]
    have hang_eq : S.angle b a c = Metric.comparisonAngle a b c := by
      by_cases hbc : b = c
      · subst hbc
        rw [(S.isAngleFunction.eq_zero_iff hba hba).mpr (Or.inl rfl),
          Metric.comparisonAngle_self hba]
      · have hcolS : S.Collinear b a c := by
          simp only [Metric.AngleSpace.collinear_iff, hsb_iff, linPos2_strictBetween_iff]
          exact hfin_col b a c hba hca.symm hbc
        rw [Metric.AngleSpace.collinear_iff] at hcolS
        rcases hcolS with habc | hbac | hbca
        · rw [(S.isAngleFunction.eq_zero_iff hba hca).mpr (Or.inr (Or.inl habc)),
            (Metric.comparisonAngle_eq_zero_iff hba hca).mpr]
          have hd := (hsb_iff a b c |>.mp habc).2.2.2
          have hsub : dist a b - dist a c = -dist b c := by linarith
          rw [hsub, abs_of_nonpos (by linarith [dist_nonneg (x := b) (y := c)]), neg_neg]
        · rw [(S.isAngleFunction.eq_pi_iff hba hca).mpr hbac,
            (Metric.comparisonAngle_eq_pi_iff hba hca).mpr]
          exact (hsb_iff b a c |>.mp hbac).2.2.2.symm
        · rw [(S.isAngleFunction.eq_zero_iff hba hca).mpr
              (Or.inr (Or.inr (Metric.IsPseudometricBetweenness.symm hbca))),
            (Metric.comparisonAngle_eq_zero_iff hba hca).mpr]
          have hd := (Metric.IsPseudometricBetweenness.symm (hsb_iff b c a |>.mp hbca)).2.2.2
          have hsub : dist a b - dist a c = dist b c := by rw [dist_comm b c]; linarith
          rw [hsub, abs_of_nonneg dist_nonneg]
    rw [hang_eq]
    exact Metric.dist_sq_eq_of_comparisonAngle a b c
  · intro c hc
    have hf : Function.Injective (fun i : Fin 4 ↦ c * linPos1 i) :=
      fun _ _ h ↦ linPos1_injective (mul_left_cancel₀ hc.ne' h)
    let mc : MetricSpace (Fin 4) := MetricSpace.induced (fun i ↦ c * linPos1 i) hf inferInstance
    refine ⟨mc, ?_, fun x y ↦ ?_⟩
    · rw [Metric.AngleSpace.isEuclideanCompatibleMetric_iff]
      intro b a d hba hda
      have hcompat1 := (Metric.AngleSpace.isEuclideanCompatibleMetric_iff.mp
        (@Metric.isEuclideanCompatibleMetric_ofMetricSpace (Fin 4) linMetric1 hcol1)) hba hda
      have hdist : ∀ u v : Fin 4,
          @dist (Fin 4) mc.toDist u v = c * @dist (Fin 4) linMetric1.toDist u v := by
        intro u v
        change dist (c * linPos1 u) (c * linPos1 v) = c * dist (linPos1 u) (linPos1 v)
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hc]
      rw [hdist b d, hdist a b, hdist a d]
      linear_combination c ^ 2 * hcompat1
    · change dist (c * linPos1 x) (c * linPos1 y) = c * dist (linPos1 x) (linPos1 y)
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hc]
  · intro c hc
    by_cases hc1 : c = 1
    · refine ⟨2, 3, ?_⟩
      subst hc1
      change dist (linPos2 2) (linPos2 3) ≠ 1 * dist (linPos1 2) (linPos1 3)
      simp only [linPos1, linPos2, Real.dist_eq]
      norm_num
    · refine ⟨0, 1, ?_⟩
      change dist (linPos2 0) (linPos2 1) ≠ c * dist (linPos1 0) (linPos1 1)
      simp only [linPos1, linPos2, Real.dist_eq]
      norm_num
      exact Ne.symm hc1

end CompatibilityAndTrivial

/-! ### Section 5 (,
  `manuscript.tex:873–874`): Stewart's Condition and Axiom of Collinearity -/

section StewartSection

/-- Four-point distance table (`manuscript.tex:873`) with `d(0, 1) = d(0, 2) = d(1, 2) = 4`,
`d(1, 3) = d(2, 3) = 2`, and `d(0, 3) = 5`. -/
def stewartCounterexampleDist : Fin 4 → Fin 4 → ℝ
  | 0, 0 => 0
  | 0, 1 => 4
  | 0, 2 => 4
  | 0, 3 => 5
  | 1, 0 => 4
  | 1, 1 => 0
  | 1, 2 => 4
  | 1, 3 => 2
  | 2, 0 => 4
  | 2, 1 => 4
  | 2, 2 => 0
  | 2, 3 => 2
  | 3, 0 => 5
  | 3, 1 => 2
  | 3, 2 => 2
  | 3, 3 => 0

/-- Four-point metric space witnessing the assertion at `manuscript.tex:873` ("But this function
may fail to satisfy the Axiom of Collinearity"): its Euclidean comparison angles violate the Axiom
of Collinearity. -/
@[expose, instance_reducible]
noncomputable def stewartCounterexampleMetric : MetricSpace (Fin 4) where
  dist := stewartCounterexampleDist
  dist_self x := by fin_cases x <;> rfl
  dist_comm x y := by fin_cases x <;> fin_cases y <;> rfl
  dist_triangle x y z := by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [stewartCounterexampleDist]
  eq_of_dist_eq_zero {x y} h := by
    fin_cases x <;> fin_cases y <;>
      first | rfl | (dsimp [stewartCounterexampleDist] at h; norm_num at h)

@[simp]
theorem stewartCounterexampleMetric_dist (x y : Fin 4) :
    @dist (Fin 4) stewartCounterexampleMetric.toDist x y = stewartCounterexampleDist x y := rfl

/-- In `stewartCounterexampleMetric`, point `3` lies metrically between `1` and `2`
(`d(1, 3) + d(3, 2) = 2 + 2 = 4 = d(1, 2)`). -/
theorem strictBetween_stewartCounterexample :
    @Metric.StrictBetween (Fin 4) stewartCounterexampleMetric.toDist 1 3 2 :=
  ⟨by decide, by decide, by decide, by norm_num [stewartCounterexampleDist]⟩

/-- In `stewartCounterexampleMetric`, the comparison angles at `1` to `(0, 2)` and `(0, 3)`
disagree (`cos = 1/2` versus `cos = -5/16`). -/
theorem comparisonAngle_ne_stewartCounterexample :
    @Metric.comparisonAngle (Fin 4) stewartCounterexampleMetric.toPseudoMetricSpace 1 0 2 ≠
      @Metric.comparisonAngle (Fin 4) stewartCounterexampleMetric.toPseudoMetricSpace 1 0 3 := by
  intro h
  have hcos := congrArg Real.cos h
  rw [@Metric.cos_comparisonAngle (Fin 4) stewartCounterexampleMetric.toPseudoMetricSpace,
    @Metric.cos_comparisonAngle (Fin 4) stewartCounterexampleMetric.toPseudoMetricSpace,
    @Metric.comparisonCos_def (Fin 4) stewartCounterexampleMetric.toPseudoMetricSpace,
    @Metric.comparisonCos_def (Fin 4) stewartCounterexampleMetric.toPseudoMetricSpace] at hcos
  simp only [stewartCounterexampleMetric_dist, stewartCounterexampleDist] at hcos
  norm_num at hcos

/-- **Section 5 witness (, `manuscript.tex:873`)**:
`stewartCounterexampleMetric` witnesses the assertion "But this function may fail to satisfy the
Axiom of Collinearity", admitting no Euclidean-compatible angle space structure. -/
theorem not_exists_euclideanCompatible_angleSpace_stewartCounterexample :
    ¬ ∃ S : Metric.AngleSpace (Fin 4),
      S.IsEuclideanCompatibleMetric stewartCounterexampleMetric := by
  rintro ⟨S, hS⟩
  have hbet : S.between 1 3 2 :=
    (between_iff_strictBetween_of_isEuclideanCompatible hS 1 3 2).mpr
      strictBetween_stewartCounterexample
  have hray : S.angle 0 1 3 = S.angle 0 1 2 :=
    S.isAngleFunction.ray_eq_right (by decide) (by decide) hbet
  rw [angle_eq_comparisonAngle_of_isEuclideanCompatible hS (by decide) (by decide),
    angle_eq_comparisonAngle_of_isEuclideanCompatible hS (by decide) (by decide)] at hray
  exact comparisonAngle_ne_stewartCounterexample hray.symm

/-- **Restricted Stewart condition** (quadruple non-collinearity guard; cf.
`manuscript.tex:873–874`): for every four pairwise distinct points `a, b, c, d` with `d`
metrically between `b` and `c` and `a` not metrically collinear with any pair in `{b, c, d}`,
Stewart's relation
`d(a, c)^2 * d(b, d) + d(a, b)^2 * d(c, d) = d(b, c) * (d(a, d)^2 + d(b, d) * d(c, d))` holds. -/
@[expose] def SatisfiesStewartCondition (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b c d : X,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    Metric.StrictBetween b d c →
    ¬ Metric.CollinearBetween Metric.StrictBetween a b c →
    ¬ Metric.CollinearBetween Metric.StrictBetween a b d →
    ¬ Metric.CollinearBetween Metric.StrictBetween a c d →
    dist a c ^ 2 * dist b d + dist a b ^ 2 * dist c d =
      dist b c * (dist a d ^ 2 + dist b d * dist c d)

/-- Unfolding characterization of `SatisfiesStewartCondition`. -/
theorem satisfiesStewartCondition_def (X : Type*) [MetricSpace X] :
    SatisfiesStewartCondition X ↔
      ∀ a b c d : X,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        Metric.StrictBetween b d c →
        ¬ Metric.CollinearBetween Metric.StrictBetween a b c →
        ¬ Metric.CollinearBetween Metric.StrictBetween a b d →
        ¬ Metric.CollinearBetween Metric.StrictBetween a c d →
        dist a c ^ 2 * dist b d + dist a b ^ 2 * dist c d =
          dist b c * (dist a d ^ 2 + dist b d * dist c d) := Iff.rfl

/-- Simplification equivalence for `SatisfiesStewartCondition`. -/
@[simp, grind =]
theorem satisfiesStewartCondition_iff {X : Type*} [MetricSpace X] :
    SatisfiesStewartCondition X ↔
      ∀ a b c d : X,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        Metric.StrictBetween b d c →
        ¬ Metric.CollinearBetween Metric.StrictBetween a b c →
        ¬ Metric.CollinearBetween Metric.StrictBetween a b d →
        ¬ Metric.CollinearBetween Metric.StrictBetween a c d →
        dist a c ^ 2 * dist b d + dist a b ^ 2 * dist c d =
          dist b c * (dist a d ^ 2 + dist b d * dist c d) := Iff.rfl

/-- **Unrestricted Stewart condition** (sharp characterization; cf. `manuscript.tex:873–874`): for
every four pairwise distinct points `a, b, c, d` with `d` metrically between `b` and `c`, Stewart's
relation `d(a, c)^2 * d(b, d) + d(a, b)^2 * d(c, d) = d(b, c) * (d(a, d)^2 + d(b, d) * d(c, d))`
holds. -/
@[expose] def SatisfiesUnrestrictedStewartCondition (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b c d : X,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    Metric.StrictBetween b d c →
    dist a c ^ 2 * dist b d + dist a b ^ 2 * dist c d =
      dist b c * (dist a d ^ 2 + dist b d * dist c d)

/-- Unfolding characterization of `SatisfiesUnrestrictedStewartCondition`. -/
theorem satisfiesUnrestrictedStewartCondition_def (X : Type*) [MetricSpace X] :
    SatisfiesUnrestrictedStewartCondition X ↔
      ∀ a b c d : X,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        Metric.StrictBetween b d c →
        dist a c ^ 2 * dist b d + dist a b ^ 2 * dist c d =
          dist b c * (dist a d ^ 2 + dist b d * dist c d) := Iff.rfl

/-- Simplification equivalence for `SatisfiesUnrestrictedStewartCondition`. -/
@[simp, grind =]
theorem satisfiesUnrestrictedStewartCondition_iff {X : Type*} [MetricSpace X] :
    SatisfiesUnrestrictedStewartCondition X ↔
      ∀ a b c d : X,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        Metric.StrictBetween b d c →
        dist a c ^ 2 * dist b d + dist a b ^ 2 * dist c d =
          dist b c * (dist a d ^ 2 + dist b d * dist c d) := Iff.rfl

private lemma comparisonCos_ray_eq_iff_stewart {X : Type*} [MetricSpace X]
    {a b c d : X} (hab : a ≠ b) (hbdc : Metric.StrictBetween b d c) :
    Metric.comparisonCos b a d = Metric.comparisonCos b a c ↔
      dist a c ^ 2 * dist b d + dist a b ^ 2 * dist c d =
        dist b c * (dist a d ^ 2 + dist b d * dist c d) := by
  obtain ⟨hbd, hdc, hbc, hd_bdc⟩ := hbdc
  have hab_pos : 0 < dist a b := dist_pos.mpr hab
  have hba_pos : 0 < dist b a := dist_pos.mpr hab.symm
  have hbd_pos : 0 < dist b d := dist_pos.mpr hbd
  have hbc_pos : 0 < dist b c := dist_pos.mpr hbc
  have hden1 : 2 * dist b a * dist b d ≠ 0 := by positivity
  have hden2 : 2 * dist b a * dist b c ≠ 0 := by positivity
  rw [Metric.comparisonCos_def, Metric.comparisonCos_def, div_eq_div_iff hden1 hden2,
    dist_comm b a]
  rw [dist_comm d c] at hd_bdc
  have h2ba : 2 * dist a b ≠ 0 := by positivity
  constructor
  · intro h
    have hmul : (2 * dist a b) *
        ((dist a c ^ 2 * dist b d + dist a b ^ 2 * dist c d) -
          dist b c * (dist a d ^ 2 + dist b d * dist c d)) = 0 := by
      linear_combination h - (2 * dist a b * (dist b d * dist b c - dist a b ^ 2)) * hd_bdc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2ba)
  · intro h
    linear_combination (2 * dist a b) * h +
      (2 * dist a b * (dist b d * dist b c - dist a b ^ 2)) * hd_bdc

private lemma comparisonAngle_ray_eq_of_unrestrictedStewart {X : Type*} [MetricSpace X]
    (hstewart : SatisfiesUnrestrictedStewartCondition X) (a b c d : X) (hab : a ≠ b)
    (hbcd : Metric.StrictBetween b c d) :
    Metric.comparisonAngle b a c = Metric.comparisonAngle b a d := by
  obtain ⟨hbc, hcd, hbd, hd_bcd⟩ := hbcd
  by_cases hac : a = c
  · rw [hac, Metric.comparisonAngle_self hbc.symm,
      (Metric.comparisonAngle_eq_zero_iff hbc.symm hbd.symm).mpr]
    have hsub : dist b c - dist b d = -dist c d := by linarith
    rw [hsub, abs_of_nonpos (by linarith [dist_nonneg (x := c) (y := d)]), neg_neg]
  · by_cases had : a = d
    · rw [had, Metric.comparisonAngle_self hbd.symm,
        (Metric.comparisonAngle_eq_zero_iff hbd.symm hbc.symm).mpr]
      have hsub : dist b d - dist b c = dist d c := by rw [dist_comm d c]; linarith
      rw [hsub, abs_of_nonneg dist_nonneg]
    · have hst := hstewart a b d c hab had hac hbd hbc hcd.symm ⟨hbc, hcd, hbd, hd_bcd⟩
      have hcos : Metric.comparisonCos b a c = Metric.comparisonCos b a d :=
        (comparisonCos_ray_eq_iff_stewart hab ⟨hbc, hcd, hbd, hd_bcd⟩).mpr hst
      rw [Metric.comparisonAngle_def, Metric.comparisonAngle_def, hcos]

/-- **Sharp characterization of metric spaces admitting a Euclidean-compatible angle space**
(repaired form of `manuscript.tex:873–874`): a metric space `(X, m)` admits a
Euclidean-compatible angle space if and only if Stewart's relation holds for every four pairwise
distinct points `a, b, c, d` with `d` metrically between `b` and `c`. -/
theorem exists_euclideanCompatible_angleSpace_iff_unrestrictedStewart (X : Type*)
    [m : MetricSpace X] :
    (∃ S : Metric.AngleSpace X, S.IsEuclideanCompatibleMetric m) ↔
      SatisfiesUnrestrictedStewartCondition X := by
  constructor
  · rintro ⟨S, hS⟩ a b c d hab _ _ _ _ _ hbdc
    have hbet : S.between b d c :=
      (between_iff_strictBetween_of_isEuclideanCompatible hS b d c).mpr hbdc
    have hray : S.angle a b d = S.angle a b c :=
      S.isAngleFunction.ray_eq_right hab hbdc.1.symm hbet
    rw [angle_eq_comparisonAngle_of_isEuclideanCompatible hS hab hbdc.1.symm,
      angle_eq_comparisonAngle_of_isEuclideanCompatible hS hab hbdc.2.2.1.symm] at hray
    have hcos : Metric.comparisonCos b a d = Metric.comparisonCos b a c := by
      rw [← Metric.cos_comparisonAngle, ← Metric.cos_comparisonAngle, hray]
    exact (comparisonCos_ray_eq_iff_stewart hab hbdc).mp hcos
  · intro hstewart
    exact ⟨Metric.AngleSpace.ofMetricSpace
        (comparisonAngle_ray_eq_of_unrestrictedStewart hstewart),
      Metric.isEuclideanCompatibleMetric_ofMetricSpace
        (comparisonAngle_ray_eq_of_unrestrictedStewart hstewart)⟩

/-- **Conditional characterization under strong metric betweenness** (cf. `manuscript.tex:873–874`):
when strict metric betweenness satisfies strong transitivity (`Metric.IsStrongBetweenness`),
`SatisfiesStewartCondition X` (requiring `a` not collinear with any pair in `{b, c, d}`) is
equivalent to the existence of a Euclidean-compatible angle space. -/
theorem exists_euclideanCompatible_angleSpace_iff_stewart_of_isStrongBetweenness (X : Type*)
    [m : MetricSpace X] [hstrong : Metric.IsStrongBetweenness (@Metric.StrictBetween X m.toDist)] :
    (∃ S : Metric.AngleSpace X, S.IsEuclideanCompatibleMetric m) ↔
      SatisfiesStewartCondition X := by
  rw [exists_euclideanCompatible_angleSpace_iff_unrestrictedStewart]
  refine ⟨fun hunr a b c d hab hac had hbc hbd hcd hbdc _ _ _ ↦
    hunr a b c d hab hac had hbc hbd hcd hbdc, fun hst a b c d hab hac had hbc hbd hcd hbdc ↦ ?_⟩
  by_cases hncol : ¬ Metric.CollinearBetween Metric.StrictBetween a b c ∧
      ¬ Metric.CollinearBetween Metric.StrictBetween a b d ∧
      ¬ Metric.CollinearBetween Metric.StrictBetween a c d
  · exact hst a b c d hab hac had hbc hbd hcd hbdc hncol.1 hncol.2.1 hncol.2.2
  · have hcol_any : Metric.CollinearBetween Metric.StrictBetween a b c ∨
        Metric.CollinearBetween Metric.StrictBetween a b d ∨
        Metric.CollinearBetween Metric.StrictBetween a c d := by
      rcases em (Metric.CollinearBetween Metric.StrictBetween a b c) with h1 | h1
      · exact Or.inl h1
      · rcases em (Metric.CollinearBetween Metric.StrictBetween a b d) with h2 | h2
        · exact Or.inr (Or.inl h2)
        · rcases em (Metric.CollinearBetween Metric.StrictBetween a c d) with h3 | h3
          · exact Or.inr (Or.inr h3)
          · exact absurd ⟨h1, h2, h3⟩ hncol
    have deg_of_col : ∀ {x y z : X}, x ≠ y → y ≠ z → x ≠ z →
        Metric.CollinearBetween Metric.StrictBetween x y z →
        Metric.IsDegenerateFor Metric.StrictBetween {x, y, z} := by
      intro x y z hxy hyz hxz hc
      rw [Metric.isDegenerateFor_triple_iff hxy hyz hxz, Metric.collinearBetween_iff] at *
      tauto
    have deg_of_pair : ∀ {u v : X}, u ∈ ({b, d, c} : Set X) → v ∈ ({b, d, c} : Set X) →
        u ≠ v → Metric.CollinearBetween Metric.StrictBetween a u v →
        Metric.IsDegenerateFor Metric.StrictBetween {b, d, a} ∧
          Metric.IsDegenerateFor Metric.StrictBetween {b, c, a} ∧
          Metric.IsDegenerateFor Metric.StrictBetween {d, c, a} := by
      intro u v hu hv huv hcol_uv
      rw [Metric.collinearBetween_iff] at hcol_uv
      obtain ⟨p₁, p₂, p₃, hp, hset⟩ : ∃ p₁ p₂ p₃ : X, Metric.StrictBetween p₁ p₂ p₃ ∧
          ({p₁, p₂, p₃} : Set X) = {a, u, v} := by
        rcases hcol_uv with h | h | h
        · exact ⟨u, a, v, h, by ext; simp; tauto⟩
        · exact ⟨a, u, v, h, rfl⟩
        · exact ⟨a, v, u, h, by ext; simp; tauto⟩
      have haP : a ∈ ({p₁, p₂, p₃} : Set X) := hset ▸ by simp
      have huP : u ∈ ({p₁, p₂, p₃} : Set X) := hset ▸ by simp
      have hvP : v ∈ ({p₁, p₂, p₃} : Set X) := hset ▸ by simp
      have haU : a ∈ ({p₁, p₂, p₃, b, d, c} : Set X) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at haP ⊢; tauto
      have hst_all := hstrong.strong_trans hp hbdc u v huv huP hu hvP hv
      refine ⟨deg_of_col hbd had.symm hab.symm
            (hst_all b d a hbd had.symm hab.symm (Or.inr (by simp)) (Or.inr (by simp)) haU),
        deg_of_col hbc hac.symm hab.symm
            (hst_all b c a hbc hac.symm hab.symm (Or.inr (by simp)) (Or.inr (by simp)) haU),
        deg_of_col hcd.symm hac.symm had.symm
            (hst_all d c a hcd.symm hac.symm had.symm (Or.inr (by simp)) (Or.inr (by simp)) haU)⟩
    have hall_deg := match hcol_any with
      | Or.inl h => deg_of_pair (by simp) (by simp) hbc h
      | Or.inr (Or.inl h) => deg_of_pair (by simp) (by simp) hbd h
      | Or.inr (Or.inr h) => deg_of_pair (by simp) (by simp) hcd h
    have hzero_ray : ∀ {x : X}, x ≠ b →
        (Metric.StrictBetween b a x ∨ Metric.StrictBetween b x a) →
        Metric.comparisonAngle b a x = 0 := by
      intro x hxb hray
      rw [Metric.comparisonAngle_eq_zero_iff hab hxb]
      rcases hray with hbax | hbxa
      · have hd : dist b a - dist b x = -dist a x := by linarith [hbax.2.2.2]
        rw [hd, abs_of_nonpos (by linarith [dist_nonneg (x := a) (y := x)]), neg_neg]
      · have hd : dist b a - dist b x = dist a x := by rw [dist_comm a x]; linarith [hbxa.2.2.2]
        rw [hd, abs_of_nonneg dist_nonneg]
    have hang_eq : Metric.comparisonAngle b a d = Metric.comparisonAngle b a c := by
      rcases Metric.isBetweennessFourChain_or_cycle_of_isDegenerateFor
          hbdc hab had hac hall_deg.1 hall_deg.2.1 hall_deg.2.2 with
        ⟨habd, habc, _, _⟩ | ⟨hbad, hbac, _, _⟩ | ⟨hbda, _, _, hdac⟩ | ⟨_, hbda, hbca, _⟩ | hcyc
      · rw [(Metric.comparisonAngle_eq_pi_iff hab hbd.symm).mpr habd.2.2.2.symm,
          (Metric.comparisonAngle_eq_pi_iff hab hbc.symm).mpr habc.2.2.2.symm]
      · rw [hzero_ray hbd.symm (Or.inl hbad), hzero_ray hbc.symm (Or.inl hbac)]
      · rw [hzero_ray hbd.symm (Or.inr hbda),
          hzero_ray hbc.symm (Or.inl (hstrong.inner_trans hbda hdac).2)]
      · rw [hzero_ray hbd.symm (Or.inr hbda), hzero_ray hbc.symm (Or.inr hbca)]
      · exact absurd hcyc hstrong.not_isBetweennessFourCycle
    have hcos : Metric.comparisonCos b a d = Metric.comparisonCos b a c := by
      rw [← Metric.cos_comparisonAngle, ← Metric.cos_comparisonAngle, hang_eq]
    exact (comparisonCos_ray_eq_iff_stewart hab hbdc).mp hcos

/-- **Counterexample for the non-collinearity-restricted Stewart condition** (cf.
`manuscript.tex:873–874`): on the four-point cycle metric space `Metric.fourCycleMetricSpace`,
every triple of distinct points is metrically collinear, so `SatisfiesStewartCondition` holds
vacuously. -/
theorem satisfiesStewartCondition_fourCycleMetricSpace :
    @SatisfiesStewartCondition (Fin 4) Metric.fourCycleMetricSpace := by
  let : MetricSpace (Fin 4) := Metric.fourCycleMetricSpace
  intro a b c d hab hac _ hbc _ _ _ hncol _ _
  exfalso
  apply hncol
  have hncard : ({a, b, c} : Set (Fin 4)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]) ((Set.finite_singleton c).insert b),
      Set.ncard_insert_of_notMem (by simp [hbc]) (Set.finite_singleton c), Set.ncard_singleton]
  have hdeg := Metric.forall_isDegenerateTriangle_fourCycleMetricSpace {a, b, c} hncard
  have htri := (Metric.isDegenerateTriangle_triple_iff hab hbc hac).mp hdeg
  rw [Metric.collinearBetween_iff]
  tauto

/-- **Counterexample for the non-collinearity-restricted Stewart condition** (cf.
`manuscript.tex:873–874`): `Metric.fourCycleMetricSpace` admits no Euclidean-compatible angle space
structure because `StrictBetween` forms a four-point betweenness cycle `(0, 1, 2, 3)`. -/
theorem not_exists_euclideanCompatible_angleSpace_fourCycleMetricSpace :
    ¬ ∃ S : Metric.AngleSpace (Fin 4),
      S.IsEuclideanCompatibleMetric Metric.fourCycleMetricSpace := by
  rintro ⟨S, hS⟩
  have hbet : ∀ x y z : Fin 4, x ≠ y → y ≠ z → x ≠ z →
      @dist (Fin 4) Metric.fourCycleMetricSpace.toDist x y +
        @dist (Fin 4) Metric.fourCycleMetricSpace.toDist y z =
        @dist (Fin 4) Metric.fourCycleMetricSpace.toDist x z →
      S.between x y z :=
    fun x y z hxy hyz hxz hd ↦
      (between_iff_strictBetween_of_isEuclideanCompatible hS x y z).mpr ⟨hxy, hyz, hxz, hd⟩
  have h012 : S.between 0 1 2 := hbet 0 1 2 (by decide) (by decide) (by decide) (by
    rw [Metric.fourCycleMetricSpace_dist_0_1, Metric.fourCycleMetricSpace_dist_1_2,
      Metric.fourCycleMetricSpace_dist_0_2]; norm_num)
  have h123 : S.between 1 2 3 := hbet 1 2 3 (by decide) (by decide) (by decide) (by
    rw [Metric.fourCycleMetricSpace_dist_1_2, Metric.fourCycleMetricSpace_dist_2_3,
      Metric.fourCycleMetricSpace_dist_1_3]; norm_num)
  have h230 : S.between 2 3 0 := hbet 2 3 0 (by decide) (by decide) (by decide) (by
    rw [Metric.fourCycleMetricSpace_dist_2_3, Metric.fourCycleMetricSpace_dist_3_0,
      @dist_comm (Fin 4) Metric.fourCycleMetricSpace.toPseudoMetricSpace 2 0,
      Metric.fourCycleMetricSpace_dist_0_2]; norm_num)
  have h301 : S.between 3 0 1 := hbet 3 0 1 (by decide) (by decide) (by decide) (by
    rw [Metric.fourCycleMetricSpace_dist_3_0, Metric.fourCycleMetricSpace_dist_0_1,
      @dist_comm (Fin 4) Metric.fourCycleMetricSpace.toPseudoMetricSpace 3 1,
      Metric.fourCycleMetricSpace_dist_1_3]; norm_num)
  exact S.isStrongBetweenness.not_isBetweennessFourCycle ⟨h012, h123, h230, h301⟩

/-- **Section 5 Stewart condition with single non-collinearity guard** (,
`manuscript.tex:873–874`): for every four pairwise distinct points `a, b, c, d` with `d`
metrically between `b` and `c` and `a, b, c` not metrically collinear, Stewart's relation
`d(a, c)^2 * d(b, d) + d(a, b)^2 * d(c, d) = d(b, c) * (d(a, d)^2 + d(b, d) * d(c, d))` holds. -/
@[expose] def SatisfiesStewartTriangleCondition (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b c d : X,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    Metric.StrictBetween b d c →
    ¬ Metric.CollinearBetween Metric.StrictBetween a b c →
    dist a c ^ 2 * dist b d + dist a b ^ 2 * dist c d =
      dist b c * (dist a d ^ 2 + dist b d * dist c d)

/-- Unfolding characterization of `SatisfiesStewartTriangleCondition`. -/
theorem satisfiesStewartTriangleCondition_def (X : Type*) [MetricSpace X] :
    SatisfiesStewartTriangleCondition X ↔
      ∀ a b c d : X,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        Metric.StrictBetween b d c →
        ¬ Metric.CollinearBetween Metric.StrictBetween a b c →
        dist a c ^ 2 * dist b d + dist a b ^ 2 * dist c d =
          dist b c * (dist a d ^ 2 + dist b d * dist c d) := Iff.rfl

/-- Simplification equivalence for `SatisfiesStewartTriangleCondition`. -/
@[simp, grind =]
theorem satisfiesStewartTriangleCondition_iff {X : Type*} [MetricSpace X] :
    SatisfiesStewartTriangleCondition X ↔
      ∀ a b c d : X,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        Metric.StrictBetween b d c →
        ¬ Metric.CollinearBetween Metric.StrictBetween a b c →
        dist a c ^ 2 * dist b d + dist a b ^ 2 * dist c d =
          dist b c * (dist a d ^ 2 + dist b d * dist c d) := Iff.rfl

/-- **Conditional characterization under strong metric betweenness** (,
`manuscript.tex:873–874`): when strict metric betweenness satisfies strong transitivity
(`Metric.IsStrongBetweenness`), `SatisfiesStewartTriangleCondition X` (using the single guard
`¬ CollinearBetween StrictBetween a b c`) is equivalent to the existence of a
Euclidean-compatible angle space. -/
theorem exists_euclideanCompatible_angleSpace_iff_stewartTriangle_of_isStrongBetweenness
    (X : Type*) [m : MetricSpace X]
    [Metric.IsStrongBetweenness (@Metric.StrictBetween X m.toDist)] :
    (∃ S : Metric.AngleSpace X, S.IsEuclideanCompatibleMetric m) ↔
      SatisfiesStewartTriangleCondition X := by
  constructor
  · intro h a b c d hab hac had hbc hbd hcd hbdc _
    exact (exists_euclideanCompatible_angleSpace_iff_unrestrictedStewart X).mp h
      a b c d hab hac had hbc hbd hcd hbdc
  · intro h
    refine (exists_euclideanCompatible_angleSpace_iff_stewart_of_isStrongBetweenness X).mpr ?_
    intro a b c d hab hac had hbc hbd hcd hbdc hncol _ _
    exact h a b c d hab hac had hbc hbd hcd hbdc hncol

/-- **Counterexample for `SatisfiesStewartTriangleCondition`** (,
`manuscript.tex:873–874`): on `Metric.fourCycleMetricSpace`, every triple of distinct points is
metrically collinear, so `SatisfiesStewartTriangleCondition` holds vacuously despite admitting no
Euclidean-compatible angle space. -/
theorem satisfiesStewartTriangleCondition_fourCycleMetricSpace :
    @SatisfiesStewartTriangleCondition (Fin 4) Metric.fourCycleMetricSpace := by
  let : MetricSpace (Fin 4) := Metric.fourCycleMetricSpace
  intro a b c d hab hac _ hbc _ _ _ hncol
  exfalso
  apply hncol
  have hncard : ({a, b, c} : Set (Fin 4)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]) ((Set.finite_singleton c).insert b),
      Set.ncard_insert_of_notMem (by simp [hbc]) (Set.finite_singleton c), Set.ncard_singleton]
  have hdeg := Metric.forall_isDegenerateTriangle_fourCycleMetricSpace {a, b, c} hncard
  have htri := (Metric.isDegenerateTriangle_triple_iff hab hbc hac).mp hdeg
  rw [Metric.collinearBetween_iff]
  tauto

/-- **Literal typographical witness (, `manuscript.tex:873`)**: the printed
clause `"D is between B, D"` (for `"B, C"`) is false by irreflexivity of `Metric.StrictBetween`,
so the literal implication holds vacuously even on `stewartCounterexampleMetric`. -/
theorem satisfiesStewartLiteralTypo_stewartCounterexample :
    ∀ a b c d : Fin 4,
      @Metric.StrictBetween (Fin 4) stewartCounterexampleMetric.toDist b d d →
      ¬ Metric.CollinearBetween
        (@Metric.StrictBetween (Fin 4) stewartCounterexampleMetric.toDist) a b c →
      @dist (Fin 4) stewartCounterexampleMetric.toDist a c ^ 2 *
          @dist (Fin 4) stewartCounterexampleMetric.toDist b d +
        @dist (Fin 4) stewartCounterexampleMetric.toDist a b ^ 2 *
          @dist (Fin 4) stewartCounterexampleMetric.toDist c d =
        @dist (Fin 4) stewartCounterexampleMetric.toDist b c *
          (@dist (Fin 4) stewartCounterexampleMetric.toDist a d ^ 2 +
            @dist (Fin 4) stewartCounterexampleMetric.toDist b d *
              @dist (Fin 4) stewartCounterexampleMetric.toDist c d) := by
  intro _ b _ d hbdd _
  exact absurd hbdd
    (@Metric.not_strictBetween_self_right (Fin 4) stewartCounterexampleMetric.toDist b d)

/-- Intended `SatisfiesStewartTriangleCondition` fails on `stewartCounterexampleMetric` at
`(a, b, c, d) = (0, 1, 2, 3)`. -/
theorem not_satisfiesStewartTriangleCondition_stewartCounterexample :
    ¬ @SatisfiesStewartTriangleCondition (Fin 4) stewartCounterexampleMetric := by
  let : MetricSpace (Fin 4) := stewartCounterexampleMetric
  intro h
  have hncol : ¬ Metric.CollinearBetween Metric.StrictBetween (0 : Fin 4) 1 2 := by
    rw [Metric.collinearBetween_iff]
    rintro (⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩) <;>
      · simp only [stewartCounterexampleMetric_dist, stewartCounterexampleDist] at hd
        norm_num at hd
  have hst := h 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    strictBetween_stewartCounterexample hncol
  simp only [stewartCounterexampleMetric_dist, stewartCounterexampleDist] at hst
  norm_num at hst

/-- Unconditional non-vacuous joint-hypothesis witness for `SatisfiesStewartTriangleCondition` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem satisfiesStewartTriangleCondition_euclideanTwo :
    SatisfiesStewartTriangleCondition (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ a b c d : EuclideanSpace ℝ (Fin 2),
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        Metric.StrictBetween b d c ∧
        ¬ Metric.CollinearBetween Metric.StrictBetween a b c := by
  refine ⟨(exists_euclideanCompatible_angleSpace_iff_stewartTriangle_of_isStrongBetweenness
      (EuclideanSpace ℝ (Fin 2))).mp
    ⟨Metric.AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2)),
      Metric.isEuclideanCompatibleMetric_ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))⟩, ?_⟩
  have dab : dist (pt2 0 4) (pt2 (-3) 0) = 5 := pt2_d (by norm_num) (by norm_num)
  have dac : dist (pt2 0 4) (pt2 3 0) = 5 := pt2_d (by norm_num) (by norm_num)
  have dad : dist (pt2 0 4) (pt2 0 0) = 4 := pt2_d (by norm_num) (by norm_num)
  have dbc : dist (pt2 (-3) 0) (pt2 3 0) = 6 := pt2_d (by norm_num) (by norm_num)
  have dbd : dist (pt2 (-3) 0) (pt2 0 0) = 3 := pt2_d (by norm_num) (by norm_num)
  have ddc : dist (pt2 0 0) (pt2 3 0) = 3 := pt2_d (by norm_num) (by norm_num)
  refine ⟨pt2 0 4, pt2 (-3) 0, pt2 3 0, pt2 0 0, dist_pos.mp (by linarith),
    dist_pos.mp (by linarith), dist_pos.mp (by linarith), dist_pos.mp (by linarith),
    dist_pos.mp (by linarith), dist_pos.mp (by rw [dist_comm]; linarith),
    ⟨dist_pos.mp (by linarith), dist_pos.mp (by linarith), dist_pos.mp (by linarith),
      by linarith⟩, ?_⟩
  rw [Metric.collinearBetween_iff]
  rintro (⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩) <;>
    linarith [hd, dist_comm (pt2 (-3) 0) (pt2 0 4), dist_comm (pt2 3 0) (pt2 (-3) 0)]

end StewartSection

end Papers.arxiv_2011_12152

end
