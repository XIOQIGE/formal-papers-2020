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
public import Mathlib.Data.Fin.Basic

/-!
# Section 3 ( and Proposition `(a)–(c)`): Three- and Four-Point Spaces

Formalization of the `arXiv:2011.12152v3` (`manuscript.tex`) updates to Lemma
(`manuscript.tex:284-300`) and the full Proposition characterizing 3-point and 4-point
metrizable angle spaces (`manuscript.tex:608-647`) by Prieto-Martínez:

1. **Lemma  (`manuscript.tex:284-300`)**:
   - `SatisfiesLawOfSinesOnNonTrivialTrigons`: the Law of Sines on all non-collinear triples.
   - `lemm_nec_lawOfSines_without_ec1_counterexample` and
     `lemm_nec_lawOfSines_collinear_counterexample`: standard-axiom counterexamples witnessing that
     the unguarded "Moreover..." equivalence at `manuscript.tex:296-297` fails both without `(EC1)`
     and when collinear triples exist without requiring compatibility with `S.between`.
   - `isEuclideanCompatibleMetric_iff_lawOfSines_of_isEuclidean_of_between_iff` and
     `isEuclideanCompatibleMetric_iff_lawOfSines_and_between_of_isEuclidean`: sharp repairs
     incorporating `S.IsEuclidean` and betweenness compatibility.
2. **Proposition parts `(a)` and `(b)` (`manuscript.tex:608-625`)**:
   - `exists_euclideanCompatible_metric_trigon_iff` (part `(a)`): a non-trivial 3-point angle
     space admits a Euclidean-compatible metric iff `S.IsEuclidean`.
   - `exists_euclideanCompatible_metric_degenerate_tetragon_iff` (part `(b)`): a 4-point angle
     space with three collinear points `S.between a b c` and a fourth point `d` off the line admits
     a Euclidean-compatible metric iff `S.IsEuclidean` and `(EC2)`
     (`SatisfiesSecondAxiomOfCollinearity S`) hold.
3. **Condition `(EC4)` and Proposition part `(c)` (`manuscript.tex:627-647`)**:
   - `TetragonEC4Condition`, `SatisfiesTetragonEC4`, and `satisfiesTetragonEC4_pullback`.
   - `tetragonEC4Condition_of_isEuclideanCompatible` and
     `satisfiesTetragonEC4_of_isEuclideanCompatible`.
   - `exists_euclideanCompatible_metric_tetragon_iff_ec1_ec3_ec4` (part `(c)`): a non-degenerate
     4-point angle space admits a Euclidean-compatible metric iff `(EC1)`, `(EC3)`, and `(EC4)`
     hold.

All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2011_12152

open Metric

/-! ### Lemma  (`manuscript.tex:284-300`): Law of Sines and Betweenness -/

section LawOfSinesLemma

/-- **Law of Sines on non-trivial trigons** (, `manuscript.tex:296-297`):
for every non-collinear triple of pairwise distinct points `{a, b, c}` in `S`, the metric `m`
satisfies `d(b, c) / sin ∠(b, a, c) = d(a, c) / sin ∠(a, b, c) = d(a, b) / sin ∠(a, c, b)`. -/
def SatisfiesLawOfSinesOnNonTrivialTrigons {X : Type*} (S : Metric.AngleSpace X)
    (m : MetricSpace X) : Prop :=
  ∀ a b c : X, a ≠ b → b ≠ c → a ≠ c → ¬ S.Collinear a b c →
    @dist X m.toDist b c / Real.sin (S.angle b a c) =
        @dist X m.toDist a c / Real.sin (S.angle a b c) ∧
      @dist X m.toDist a c / Real.sin (S.angle a b c) =
        @dist X m.toDist a b / Real.sin (S.angle a c b)

/-- Unfolding characterization of `SatisfiesLawOfSinesOnNonTrivialTrigons`. -/
theorem satisfiesLawOfSinesOnNonTrivialTrigons_def {X : Type*} (S : Metric.AngleSpace X)
    (m : MetricSpace X) :
    SatisfiesLawOfSinesOnNonTrivialTrigons S m ↔
      ∀ a b c : X, a ≠ b → b ≠ c → a ≠ c → ¬ S.Collinear a b c →
        @dist X m.toDist b c / Real.sin (S.angle b a c) =
            @dist X m.toDist a c / Real.sin (S.angle a b c) ∧
          @dist X m.toDist a c / Real.sin (S.angle a b c) =
            @dist X m.toDist a b / Real.sin (S.angle a c b) :=
  Iff.rfl

/-- Simplification equivalence for `SatisfiesLawOfSinesOnNonTrivialTrigons`. -/
@[simp, grind =]
theorem satisfiesLawOfSinesOnNonTrivialTrigons_iff {X : Type*} {S : Metric.AngleSpace X}
    {m : MetricSpace X} :
    SatisfiesLawOfSinesOnNonTrivialTrigons S m ↔
      ∀ a b c : X, a ≠ b → b ≠ c → a ≠ c → ¬ S.Collinear a b c →
        @dist X m.toDist b c / Real.sin (S.angle b a c) =
            @dist X m.toDist a c / Real.sin (S.angle a b c) ∧
          @dist X m.toDist a c / Real.sin (S.angle a b c) =
            @dist X m.toDist a b / Real.sin (S.angle a c b) :=
  Iff.rfl

private def discreteUnitDistFin3 (x y : Fin 3) : ℝ :=
  if x = y then 0 else 1

@[instance_reducible]
private noncomputable def discreteUnitMetricFin3 : MetricSpace (Fin 3) where
  dist := discreteUnitDistFin3
  dist_self x := by simp [discreteUnitDistFin3]
  dist_comm x y := by simp only [discreteUnitDistFin3, eq_comm]
  dist_triangle x y z := by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [discreteUnitDistFin3]
  eq_of_dist_eq_zero {x y} h := by
    fin_cases x <;> fin_cases y <;> simp [discreteUnitDistFin3] at h <;> rfl

private lemma discreteUnitMetricFin3_dist (x y : Fin 3) :
    @dist (Fin 3) discreteUnitMetricFin3.toDist x y = discreteUnitDistFin3 x y := rfl

private lemma isStrongBetweenness_false_fin3 :
    IsStrongBetweenness (fun _ _ _ : Fin 3 ↦ False) where
  ne_of_rel h := False.elim h
  symm h := False.elim h
  not_swap_left h := False.elim h
  menger h _ := False.elim h
  inner_trans h _ := False.elim h
  strong_trans h _ := False.elim h

private noncomputable def eqPiSixAngle (x _y z : Fin 3) : ℝ :=
  if x = z then 0 else Real.pi / 6

private lemma isAngleFunction_eqPiSix :
    IsAngleFunction (fun _ _ _ : Fin 3 ↦ False) eqPiSixAngle := by
  rw [Metric.isAngleFunction_iff]
  intro a b c _ _
  have hpi6_pos : 0 < Real.pi / 6 := by positivity
  have hpi6_lt : Real.pi / 6 < Real.pi := by linarith [Real.pi_pos]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, fun _ h ↦ False.elim h⟩
  · dsimp only [eqPiSixAngle]; split_ifs <;> linarith [Real.pi_pos]
  · dsimp only [eqPiSixAngle]; split_ifs <;> linarith [Real.pi_pos]
  · dsimp only [eqPiSixAngle]; simp only [@eq_comm (Fin 3) a c]
  · dsimp only [eqPiSixAngle]
    split_ifs with hac
    · simp [hac]
    · simp [hac, hpi6_pos.ne']
  · dsimp only [eqPiSixAngle]
    split_ifs with hac
    · simp [Real.pi_ne_zero.symm]
    · simp [hpi6_lt.ne]

private noncomputable def nonEuclideanEquilateralFin3 : AngleSpace (Fin 3) where
  between _ _ _ := False
  angle := eqPiSixAngle
  isStrongBetweenness := isStrongBetweenness_false_fin3
  isAngleFunction := isAngleFunction_eqPiSix

private lemma nonEuclideanEquilateralFin3_angle (x y z : Fin 3) :
    nonEuclideanEquilateralFin3.angle x y z = eqPiSixAngle x y z := rfl

private def fin3ToReal (i : Fin 3) : ℝ := (i : ℝ)

private lemma fin3ToReal_injective : Function.Injective fin3ToReal := by
  intro i j hij
  exact Fin.ext (Nat.cast_injective hij)

private noncomputable def trivialEuclideanFin3 : AngleSpace (Fin 3) :=
  (AngleSpace.ofInnerProductSpace ℝ).pullback fin3ToReal fin3ToReal_injective

private lemma trivialEuclideanFin3_between (a b c : Fin 3) :
    trivialEuclideanFin3.between a b c ↔
      (AngleSpace.ofInnerProductSpace ℝ).between (fin3ToReal a) (fin3ToReal b) (fin3ToReal c) :=
  AngleSpace.pullback_between _ fin3ToReal fin3ToReal_injective a b c

/-- **Counterexample 1 to the unguarded "Moreover..." iff in
(`manuscript.tex:296-297`)**: a 3-point non-trivial angle space on `Fin 3` (`between = False`, all
distinct-arm angles equal to `π / 6`) together with the discrete unit metric satisfies the Law of
Sines on every non-trivial trigon, yet violates `(EC1)` and admits no Euclidean-compatible metric
at all. -/
theorem lemm_nec_lawOfSines_without_ec1_counterexample :
    ∃ (S : Metric.AngleSpace (Fin 3)) (m : MetricSpace (Fin 3)),
      S.IsNonTrivial ∧
      SatisfiesLawOfSinesOnNonTrivialTrigons S m ∧
      ¬ S.IsEuclidean ∧
      ¬ S.IsEuclideanCompatibleMetric m ∧
      ¬ ∃ m' : MetricSpace (Fin 3), S.IsEuclideanCompatibleMetric m' := by
  have hncol012 : ¬ nonEuclideanEquilateralFin3.Collinear 0 1 2 := by
    rw [AngleSpace.collinear_iff]
    rintro (h | h | h) <;> exact h
  have hnontriv : nonEuclideanEquilateralFin3.IsNonTrivial := by
    rw [AngleSpace.isNonTrivial_def]
    exact ⟨0, 1, 2, by decide, by decide, by decide, hncol012⟩
  have hdist_one : ∀ {x y : Fin 3}, x ≠ y →
      @dist (Fin 3) discreteUnitMetricFin3.toDist x y = 1 := fun {x y} hxy ↦ by
    rw [discreteUnitMetricFin3_dist, discreteUnitDistFin3]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hxy
  have hang_pi6 : ∀ {x y z : Fin 3}, x ≠ z →
      nonEuclideanEquilateralFin3.angle x y z = Real.pi / 6 := fun {x _ z} hxz ↦ by
    rw [nonEuclideanEquilateralFin3_angle, eqPiSixAngle]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hxz
  have hlos : SatisfiesLawOfSinesOnNonTrivialTrigons
      nonEuclideanEquilateralFin3 discreteUnitMetricFin3 := by
    intro a b c hab hbc hac _
    rw [hdist_one hbc, hdist_one hac, hdist_one hab,
      hang_pi6 hbc, hang_pi6 hac, hang_pi6 hab]
    exact ⟨rfl, rfl⟩
  have hneuc : ¬ nonEuclideanEquilateralFin3.IsEuclidean := by
    intro heuc
    rw [AngleSpace.isEuclidean_iff] at heuc
    have hsum := heuc 0 1 2 (by decide) (by decide) (by decide)
    rw [hang_pi6 (by decide), hang_pi6 (by decide), hang_pi6 (by decide)] at hsum
    linarith [Real.pi_pos]
  have hno_m' : ¬ ∃ m' : MetricSpace (Fin 3),
      nonEuclideanEquilateralFin3.IsEuclideanCompatibleMetric m' := by
    rintro ⟨m', hm'⟩
    have hsum := angle_sum_eq_pi_of_isEuclideanCompatible_trigon hm'
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)
    rw [hang_pi6 (by decide), hang_pi6 (by decide), hang_pi6 (by decide)] at hsum
    linarith [Real.pi_pos]
  exact ⟨nonEuclideanEquilateralFin3, discreteUnitMetricFin3,
    hnontriv, hlos, hneuc, fun hm ↦ hno_m' ⟨discreteUnitMetricFin3, hm⟩, hno_m'⟩

/-- **Counterexample 2 to the unguarded "Moreover..." iff in
(`manuscript.tex:296-297`)**: a 3-point trivial Euclidean angle space on `Fin 3` together with the
discrete unit metric satisfies `S.IsEuclidean` and vacuously satisfies the Law of Sines on
non-trivial trigons, yet `m` is not Euclidean-compatible because it fails betweenness
compatibility (`1 + 1 ≠ 1`). -/
theorem lemm_nec_lawOfSines_collinear_counterexample :
    ∃ (S : Metric.AngleSpace (Fin 3)) (m : MetricSpace (Fin 3)),
      S.IsEuclidean ∧
      SatisfiesLawOfSinesOnNonTrivialTrigons S m ∧
      ¬ S.IsEuclideanCompatibleMetric m := by
  have heuc : trivialEuclideanFin3.IsEuclidean :=
    AngleSpace.isEuclidean_pullback (isEuclidean_ofInnerProductSpace ℝ)
      fin3ToReal fin3ToReal_injective
  have h012 : trivialEuclideanFin3.between 0 1 2 := by
    rw [trivialEuclideanFin3_between, AngleSpace.ofInnerProductSpace_between,
      Metric.strictBetween_iff]
    refine ⟨fin3ToReal_injective.ne (by decide), fin3ToReal_injective.ne (by decide),
      fin3ToReal_injective.ne (by decide), ?_⟩
    simp only [fin3ToReal, Real.dist_eq]
    norm_num
  have h210 : trivialEuclideanFin3.between 2 1 0 := IsPseudometricBetweenness.symm h012
  have hlos : SatisfiesLawOfSinesOnNonTrivialTrigons
      trivialEuclideanFin3 discreteUnitMetricFin3 := by
    intro a b c hab hbc hac hncol
    exfalso
    apply hncol
    rw [AngleSpace.collinear_iff]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first
      | exact absurd rfl hab
      | exact absurd rfl hbc
      | exact absurd rfl hac
      | exact Or.inl h012
      | exact Or.inl h210
      | exact Or.inr (Or.inl h012)
      | exact Or.inr (Or.inl h210)
      | exact Or.inr (Or.inr h012)
      | exact Or.inr (Or.inr h210)
  have hnot_comp : ¬ trivialEuclideanFin3.IsEuclideanCompatibleMetric discreteUnitMetricFin3 := by
    intro hm
    have hsb := (between_iff_strictBetween_of_isEuclideanCompatible hm 0 1 2).mp h012
    have hd : @dist (Fin 3) discreteUnitMetricFin3.toDist 0 1 +
        @dist (Fin 3) discreteUnitMetricFin3.toDist 1 2 =
        @dist (Fin 3) discreteUnitMetricFin3.toDist 0 2 := hsb.2.2.2
    change discreteUnitDistFin3 0 1 + discreteUnitDistFin3 1 2 = discreteUnitDistFin3 0 2 at hd
    norm_num [discreteUnitDistFin3] at hd
  exact ⟨trivialEuclideanFin3, discreteUnitMetricFin3, heuc, hlos, hnot_comp⟩

/-- **Sharp repair 1 of Lemma  (`manuscript.tex:296-298`)**: when `S` is
Euclidean and `S.between` coincides with strict metric betweenness for `m`, `m` is
Euclidean-compatible with `S` if and only if the Law of Sines holds on all non-trivial trigons. -/
theorem isEuclideanCompatibleMetric_iff_lawOfSines_of_isEuclidean_of_between_iff
    {X : Type*} {S : Metric.AngleSpace X} {m : MetricSpace X}
    (heuc : S.IsEuclidean)
    (hbet : ∀ a b c : X, S.between a b c ↔ @Metric.StrictBetween X m.toDist a b c) :
    S.IsEuclideanCompatibleMetric m ↔ SatisfiesLawOfSinesOnNonTrivialTrigons S m := by
  constructor
  · intro hm a b c hab hbc hac hncol
    obtain ⟨hs1, hs2⟩ := law_of_sines_trigon hm hab hbc hac hncol
    rw [S.isAngleFunction.comm hac.symm hab.symm] at hs1
    rw [S.isAngleFunction.comm hbc hac] at hs2
    exact ⟨hs1, hs2⟩
  · intro hlos
    rw [AngleSpace.isEuclideanCompatibleMetric_iff]
    intro b a c hba hca
    let : MetricSpace X := m
    by_cases hbc : b = c
    · subst hbc
      rw [(S.isAngleFunction.eq_zero_iff hba hba).mpr (Or.inl rfl), Real.cos_zero, dist_self]
      ring
    · by_cases hcol : S.Collinear b a c
      · rcases S.collinear_iff.mp hcol with habc | hbac | hbca
        · have hd := ((hbet a b c).mp habc).2.2.2
          have hang : S.angle b a c = 0 :=
            (S.isAngleFunction.eq_zero_iff hba hca).mpr (Or.inr (Or.inl habc))
          rw [hang, Real.cos_zero, show dist b c = dist a c - dist a b by linarith]
          ring
        · have hd := ((hbet b a c).mp hbac).2.2.2
          have hang : S.angle b a c = Real.pi :=
            (S.isAngleFunction.eq_pi_iff hba hca).mpr hbac
          rw [hang, Real.cos_pi, dist_comm b a] at *
          rw [show dist b c = dist a b + dist a c by linarith]
          ring
        · have hacb : S.between a c b := IsPseudometricBetweenness.symm hbca
          have hd := ((hbet b c a).mp hbca).2.2.2
          have hang : S.angle b a c = 0 :=
            (S.isAngleFunction.eq_zero_iff hba hca).mpr (Or.inr (Or.inr hacb))
          rw [hang, Real.cos_zero, dist_comm c a, dist_comm b a] at *
          rw [show dist b c = dist a b - dist a c by linarith]
          ring
      · have hncol' : ¬ S.Collinear a b c := fun h ↦ hcol h.perm_213
        obtain ⟨hr1, hr2⟩ := hlos a b c hba.symm hbc hca.symm hncol'
        have hsin_a : 0 < Real.sin (S.angle b a c) :=
          sin_angle_pos_of_not_collinear hba hca hbc hcol
        have hsin_b : 0 < Real.sin (S.angle a b c) :=
          sin_angle_pos_of_not_collinear hba.symm (Ne.symm hbc) hca.symm hncol'
        have hsin_c : 0 < Real.sin (S.angle a c b) :=
          sin_angle_pos_of_not_collinear hca.symm hbc hba.symm (fun h ↦ hncol' h.perm_132)
        let R : ℝ := dist a c / Real.sin (S.angle a b c)
        have h_bc : dist b c = R * Real.sin (S.angle b a c) := by
          dsimp only [R]; rw [← hr1, div_mul_cancel₀ _ hsin_a.ne']
        have h_ac : dist a c = R * Real.sin (S.angle a b c) := by
          dsimp only [R]; rw [div_mul_cancel₀ _ hsin_b.ne']
        have h_ab : dist a b = R * Real.sin (S.angle a c b) := by
          dsimp only [R]; rw [hr2, div_mul_cancel₀ _ hsin_c.ne']
        exact (law_of_cosines_triple_of_sin_ratios heuc hba.symm hbc hca.symm R
          (dist a b) (dist b c) (dist a c) h_bc h_ac h_ab).1

/-- **Sharp repair 2 of Lemma  (`manuscript.tex:296-298`)**: in a Euclidean
angle space `S`, a metric `m` is Euclidean-compatible with `S` if and only if `S.between`
coincides with strict metric betweenness for `m` and the Law of Sines holds on all non-trivial
trigons. -/
theorem isEuclideanCompatibleMetric_iff_lawOfSines_and_between_of_isEuclidean
    {X : Type*} {S : Metric.AngleSpace X} {m : MetricSpace X} (heuc : S.IsEuclidean) :
    S.IsEuclideanCompatibleMetric m ↔
      (∀ a b c : X, S.between a b c ↔ @Metric.StrictBetween X m.toDist a b c) ∧
        SatisfiesLawOfSinesOnNonTrivialTrigons S m := by
  constructor
  · intro hm
    have hbet := between_iff_strictBetween_of_isEuclideanCompatible hm
    exact ⟨hbet,
      (isEuclideanCompatibleMetric_iff_lawOfSines_of_isEuclidean_of_between_iff heuc hbet).mp hm⟩
  · rintro ⟨hbet, hlos⟩
    exact (isEuclideanCompatibleMetric_iff_lawOfSines_of_isEuclidean_of_between_iff heuc hbet).mpr
      hlos

end LawOfSinesLemma

/-! ### Proposition Parts `(a)` and `(b)` (`manuscript.tex:608-625`) -/

section PropositionPartsAB

private lemma isEuclidean_of_isEuclideanCompatible {X : Type*} {S : Metric.AngleSpace X}
    {m : MetricSpace X} (hm : S.IsEuclideanCompatibleMetric m) :
    S.IsEuclidean := by
  rw [AngleSpace.isEuclidean_iff]
  intro a b c hab hbc hac
  have hsum := angle_sum_eq_pi_of_isEuclideanCompatible_trigon hm hab hbc hac
  rw [S.isAngleFunction.comm hac.symm hab.symm, S.isAngleFunction.comm hbc hac]
  linarith

/-- **Proposition part `(a)` (`manuscript.tex:614`)**: a non-trivial three-point angle space `S`
admits a Euclidean-compatible metric if and only if `S.IsEuclidean` (`(EC1)`). -/
theorem exists_euclideanCompatible_metric_trigon_iff {X : Type*} [Fintype X]
    (hcard : Fintype.card X = 3) (S : Metric.AngleSpace X) (hnontriv : S.IsNonTrivial) :
    (∃ m : MetricSpace X, S.IsEuclideanCompatibleMetric m) ↔ S.IsEuclidean := by
  refine ⟨fun ⟨_, hm⟩ ↦ isEuclidean_of_isEuclideanCompatible hm, fun heuc ↦ ?_⟩
  exact (exists_unique_up_to_scale_metric_trigon hcard S heuc hnontriv).1

/-- **Proposition part `(b)` (`manuscript.tex:616-625`)**: a four-point angle space `S` with three
collinear points `S.between a b c` and a fourth point `d` non-collinear with each pair from
`{a, b, c}` admits a Euclidean-compatible metric if and only if `S.IsEuclidean` (`(EC1)`) and
`SatisfiesSecondAxiomOfCollinearity S` (`(EC2)`) hold. -/
theorem exists_euclideanCompatible_metric_degenerate_tetragon_iff {X : Type*} [Fintype X]
    (hcard : Fintype.card X = 4) (S : Metric.AngleSpace X) {a b c d : X}
    (habc : S.between a b c) (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    (hnd_ab : ¬ S.Collinear a b d) (hnd_ac : ¬ S.Collinear a c d)
    (hnd_bc : ¬ S.Collinear b c d) :
    (∃ m : MetricSpace X, S.IsEuclideanCompatibleMetric m) ↔
      S.IsEuclidean ∧ SatisfiesSecondAxiomOfCollinearity S := by
  constructor
  · rintro ⟨m, hm⟩
    have heuc := isEuclidean_of_isEuclideanCompatible hm
    have hsac := (exists_euclideanCompatible_metric_degenerate_tetragon_iff_sac
      hcard S heuc habc hda hdb hdc hnd_ab hnd_ac hnd_bc).1.mp ⟨m, hm⟩
    exact ⟨heuc, hsac⟩
  · rintro ⟨heuc, hsac⟩
    exact (exists_euclideanCompatible_metric_degenerate_tetragon_iff_sac
      hcard S heuc habc hda hdb hdc hnd_ab hnd_ac hnd_bc).1.mpr hsac

end PropositionPartsAB

/-! ### Condition `(EC4)` and Proposition Part `(c)` (`manuscript.tex:627-647`) -/

section PropositionPartC

/-- **Condition `(EC4)` on a non-degenerate quadruple (`manuscript.tex:637-640`)**: the four
Law-of-Sines expressions for the ratio `d(x₃, x₄) / d(x₁, x₂)` coincide. -/
def TetragonEC4Condition {X : Type*} (S : Metric.AngleSpace X) (x₁ x₂ x₃ x₄ : X) : Prop :=
  (Real.sin (S.angle x₁ x₂ x₃) / Real.sin (S.angle x₁ x₃ x₂)) *
      (Real.sin (S.angle x₃ x₁ x₄) / Real.sin (S.angle x₃ x₄ x₁)) =
    (Real.sin (S.angle x₁ x₂ x₄) / Real.sin (S.angle x₁ x₄ x₂)) *
      (Real.sin (S.angle x₄ x₁ x₃) / Real.sin (S.angle x₄ x₃ x₁)) ∧
  (Real.sin (S.angle x₁ x₂ x₄) / Real.sin (S.angle x₁ x₄ x₂)) *
      (Real.sin (S.angle x₄ x₁ x₃) / Real.sin (S.angle x₄ x₃ x₁)) =
    (Real.sin (S.angle x₂ x₁ x₃) / Real.sin (S.angle x₂ x₃ x₁)) *
      (Real.sin (S.angle x₃ x₂ x₄) / Real.sin (S.angle x₃ x₄ x₂)) ∧
  (Real.sin (S.angle x₂ x₁ x₃) / Real.sin (S.angle x₂ x₃ x₁)) *
      (Real.sin (S.angle x₃ x₂ x₄) / Real.sin (S.angle x₃ x₄ x₂)) =
    (Real.sin (S.angle x₂ x₁ x₄) / Real.sin (S.angle x₂ x₄ x₁)) *
      (Real.sin (S.angle x₄ x₂ x₃) / Real.sin (S.angle x₄ x₃ x₂))

/-- Unfolding characterization of `TetragonEC4Condition`. -/
theorem tetragonEC4Condition_def {X : Type*} (S : Metric.AngleSpace X) (x₁ x₂ x₃ x₄ : X) :
    TetragonEC4Condition S x₁ x₂ x₃ x₄ ↔
      (Real.sin (S.angle x₁ x₂ x₃) / Real.sin (S.angle x₁ x₃ x₂)) *
          (Real.sin (S.angle x₃ x₁ x₄) / Real.sin (S.angle x₃ x₄ x₁)) =
        (Real.sin (S.angle x₁ x₂ x₄) / Real.sin (S.angle x₁ x₄ x₂)) *
          (Real.sin (S.angle x₄ x₁ x₃) / Real.sin (S.angle x₄ x₃ x₁)) ∧
      (Real.sin (S.angle x₁ x₂ x₄) / Real.sin (S.angle x₁ x₄ x₂)) *
          (Real.sin (S.angle x₄ x₁ x₃) / Real.sin (S.angle x₄ x₃ x₁)) =
        (Real.sin (S.angle x₂ x₁ x₃) / Real.sin (S.angle x₂ x₃ x₁)) *
          (Real.sin (S.angle x₃ x₂ x₄) / Real.sin (S.angle x₃ x₄ x₂)) ∧
      (Real.sin (S.angle x₂ x₁ x₃) / Real.sin (S.angle x₂ x₃ x₁)) *
          (Real.sin (S.angle x₃ x₂ x₄) / Real.sin (S.angle x₃ x₄ x₂)) =
        (Real.sin (S.angle x₂ x₁ x₄) / Real.sin (S.angle x₂ x₄ x₁)) *
          (Real.sin (S.angle x₄ x₂ x₃) / Real.sin (S.angle x₄ x₃ x₂)) :=
  Iff.rfl

/-- Simplification equivalence for `TetragonEC4Condition`. -/
@[simp, grind =]
theorem tetragonEC4Condition_iff {X : Type*} {S : Metric.AngleSpace X} {x₁ x₂ x₃ x₄ : X} :
    TetragonEC4Condition S x₁ x₂ x₃ x₄ ↔
      (Real.sin (S.angle x₁ x₂ x₃) / Real.sin (S.angle x₁ x₃ x₂)) *
          (Real.sin (S.angle x₃ x₁ x₄) / Real.sin (S.angle x₃ x₄ x₁)) =
        (Real.sin (S.angle x₁ x₂ x₄) / Real.sin (S.angle x₁ x₄ x₂)) *
          (Real.sin (S.angle x₄ x₁ x₃) / Real.sin (S.angle x₄ x₃ x₁)) ∧
      (Real.sin (S.angle x₁ x₂ x₄) / Real.sin (S.angle x₁ x₄ x₂)) *
          (Real.sin (S.angle x₄ x₁ x₃) / Real.sin (S.angle x₄ x₃ x₁)) =
        (Real.sin (S.angle x₂ x₁ x₃) / Real.sin (S.angle x₂ x₃ x₁)) *
          (Real.sin (S.angle x₃ x₂ x₄) / Real.sin (S.angle x₃ x₄ x₂)) ∧
      (Real.sin (S.angle x₂ x₁ x₃) / Real.sin (S.angle x₂ x₃ x₁)) *
          (Real.sin (S.angle x₃ x₂ x₄) / Real.sin (S.angle x₃ x₄ x₂)) =
        (Real.sin (S.angle x₂ x₁ x₄) / Real.sin (S.angle x₂ x₄ x₁)) *
          (Real.sin (S.angle x₄ x₂ x₃) / Real.sin (S.angle x₄ x₃ x₂)) :=
  Iff.rfl

/-- **Tetragon `(EC4)` Consistency (`manuscript.tex:636-640`)**: `TetragonEC4Condition` holds
for every non-degenerate quadruple `x₁, x₂, x₃, x₄` (covering all index permutations). -/
def SatisfiesTetragonEC4 {X : Type*} (S : Metric.AngleSpace X) : Prop :=
  ∀ x₁ x₂ x₃ x₄ : X,
    x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₂ ≠ x₃ → x₂ ≠ x₄ → x₃ ≠ x₄ →
    ¬ S.Collinear x₁ x₂ x₃ → ¬ S.Collinear x₁ x₂ x₄ →
    ¬ S.Collinear x₁ x₃ x₄ → ¬ S.Collinear x₂ x₃ x₄ →
    TetragonEC4Condition S x₁ x₂ x₃ x₄

/-- Unfolding characterization of `SatisfiesTetragonEC4`. -/
theorem satisfiesTetragonEC4_def {X : Type*} (S : Metric.AngleSpace X) :
    SatisfiesTetragonEC4 S ↔
      ∀ x₁ x₂ x₃ x₄ : X,
        x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₂ ≠ x₃ → x₂ ≠ x₄ → x₃ ≠ x₄ →
        ¬ S.Collinear x₁ x₂ x₃ → ¬ S.Collinear x₁ x₂ x₄ →
        ¬ S.Collinear x₁ x₃ x₄ → ¬ S.Collinear x₂ x₃ x₄ →
        TetragonEC4Condition S x₁ x₂ x₃ x₄ :=
  Iff.rfl

/-- Simplification equivalence for `SatisfiesTetragonEC4`. -/
@[simp, grind =]
theorem satisfiesTetragonEC4_iff {X : Type*} {S : Metric.AngleSpace X} :
    SatisfiesTetragonEC4 S ↔
      ∀ x₁ x₂ x₃ x₄ : X,
        x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₂ ≠ x₃ → x₂ ≠ x₄ → x₃ ≠ x₄ →
        ¬ S.Collinear x₁ x₂ x₃ → ¬ S.Collinear x₁ x₂ x₄ →
        ¬ S.Collinear x₁ x₃ x₄ → ¬ S.Collinear x₂ x₃ x₄ →
        TetragonEC4Condition S x₁ x₂ x₃ x₄ :=
  Iff.rfl

/-- Pulling back an angle space along an injection preserves `SatisfiesTetragonEC4`. -/
theorem satisfiesTetragonEC4_pullback {V W : Type*} {S : Metric.AngleSpace W}
    (hec4 : SatisfiesTetragonEC4 S) (ι : V → W) (hι : Function.Injective ι) :
    SatisfiesTetragonEC4 (S.pullback ι hι) := by
  intro x₁ x₂ x₃ x₄ h12 h13 h14 h23 h24 h34 hc1 hc2 hc3 hc4
  have hres := hec4 (ι x₁) (ι x₂) (ι x₃) (ι x₄) (hι.ne h12) (hι.ne h13) (hι.ne h14)
    (hι.ne h23) (hι.ne h24) (hι.ne h34)
    (fun h ↦ hc1 ((AngleSpace.pullback_collinear_iff hι).mpr h))
    (fun h ↦ hc2 ((AngleSpace.pullback_collinear_iff hι).mpr h))
    (fun h ↦ hc3 ((AngleSpace.pullback_collinear_iff hι).mpr h))
    (fun h ↦ hc4 ((AngleSpace.pullback_collinear_iff hι).mpr h))
  simpa only [tetragonEC4Condition_iff, AngleSpace.pullback_angle] using hres

private lemma sin_ratio_eq_dist_ratio_of_trigon {X : Type*} {S : AngleSpace X}
    {m : MetricSpace X} (hm : S.IsEuclideanCompatibleMetric m)
    {u v w : X} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (hncol : ¬ S.Collinear u v w) :
    Real.sin (S.angle u v w) / Real.sin (S.angle u w v) =
      @dist X m.toDist u w / @dist X m.toDist u v := by
  obtain ⟨_, hs⟩ := law_of_sines_trigon hm huv hvw huw hncol
  rw [S.isAngleFunction.comm hvw huw] at hs
  have hduv : 0 < @dist X m.toDist u v := (@dist_pos X m).mpr huv
  have hsin_v : 0 < Real.sin (S.angle u v w) :=
    sin_angle_pos_of_not_collinear huv hvw.symm huw hncol
  have hsin_w : 0 < Real.sin (S.angle u w v) :=
    sin_angle_pos_of_not_collinear huw hvw huv (fun h ↦ hncol h.perm_132)
  rw [div_eq_div_iff hsin_v.ne' hsin_w.ne'] at hs
  rw [div_eq_div_iff hsin_w.ne' hduv.ne']
  linarith

/-- Necessity of `TetragonEC4Condition` on any non-degenerate quadruple admitting a
Euclidean-compatible metric `m`, proved by identifying each of the four ratios with
`d(x₃, x₄) / d(x₁, x₂)`. -/
theorem tetragonEC4Condition_of_isEuclideanCompatible {X : Type*}
    {S : Metric.AngleSpace X} {m : MetricSpace X} (hm : S.IsEuclideanCompatibleMetric m)
    {x₁ x₂ x₃ x₄ : X} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (hnd123 : ¬ S.Collinear x₁ x₂ x₃) (hnd124 : ¬ S.Collinear x₁ x₂ x₄)
    (hnd134 : ¬ S.Collinear x₁ x₃ x₄) (hnd234 : ¬ S.Collinear x₂ x₃ x₄) :
    TetragonEC4Condition S x₁ x₂ x₃ x₄ := by
  have hd13_pos : (@dist X m.toDist x₁ x₃) ≠ 0 := ((@dist_pos X m).mpr h13).ne'
  have hd14_pos : (@dist X m.toDist x₁ x₄) ≠ 0 := ((@dist_pos X m).mpr h14).ne'
  have hd23_pos : (@dist X m.toDist x₂ x₃) ≠ 0 := ((@dist_pos X m).mpr h23).ne'
  have hd24_pos : (@dist X m.toDist x₂ x₄) ≠ 0 := ((@dist_pos X m).mpr h24).ne'
  have hr1 : (Real.sin (S.angle x₁ x₂ x₃) / Real.sin (S.angle x₁ x₃ x₂)) *
      (Real.sin (S.angle x₃ x₁ x₄) / Real.sin (S.angle x₃ x₄ x₁)) =
      @dist X m.toDist x₃ x₄ / @dist X m.toDist x₁ x₂ := by
    rw [sin_ratio_eq_dist_ratio_of_trigon hm h12 h23 h13 hnd123,
      sin_ratio_eq_dist_ratio_of_trigon hm h13.symm h14 h34 (fun h ↦ hnd134 h.perm_213),
      @dist_comm X m.toPseudoMetricSpace x₃ x₁]
    field_simp [hd13_pos]
  have hr2 : (Real.sin (S.angle x₁ x₂ x₄) / Real.sin (S.angle x₁ x₄ x₂)) *
      (Real.sin (S.angle x₄ x₁ x₃) / Real.sin (S.angle x₄ x₃ x₁)) =
      @dist X m.toDist x₃ x₄ / @dist X m.toDist x₁ x₂ := by
    rw [sin_ratio_eq_dist_ratio_of_trigon hm h12 h24 h14 hnd124,
      sin_ratio_eq_dist_ratio_of_trigon hm h14.symm h13 h34.symm (fun h ↦ hnd134 h.perm_231),
      @dist_comm X m.toPseudoMetricSpace x₄ x₁, @dist_comm X m.toPseudoMetricSpace x₄ x₃]
    field_simp [hd14_pos]
  have hr3 : (Real.sin (S.angle x₂ x₁ x₃) / Real.sin (S.angle x₂ x₃ x₁)) *
      (Real.sin (S.angle x₃ x₂ x₄) / Real.sin (S.angle x₃ x₄ x₂)) =
      @dist X m.toDist x₃ x₄ / @dist X m.toDist x₁ x₂ := by
    rw [sin_ratio_eq_dist_ratio_of_trigon hm h12.symm h13 h23 (fun h ↦ hnd123 h.perm_213),
      sin_ratio_eq_dist_ratio_of_trigon hm h23.symm h24 h34 (fun h ↦ hnd234 h.perm_213),
      @dist_comm X m.toPseudoMetricSpace x₃ x₂, @dist_comm X m.toPseudoMetricSpace x₂ x₁]
    field_simp [hd23_pos]
  have hr4 : (Real.sin (S.angle x₂ x₁ x₄) / Real.sin (S.angle x₂ x₄ x₁)) *
      (Real.sin (S.angle x₄ x₂ x₃) / Real.sin (S.angle x₄ x₃ x₂)) =
      @dist X m.toDist x₃ x₄ / @dist X m.toDist x₁ x₂ := by
    rw [sin_ratio_eq_dist_ratio_of_trigon hm h12.symm h14 h24 (fun h ↦ hnd124 h.perm_213),
      sin_ratio_eq_dist_ratio_of_trigon hm h24.symm h23 h34.symm (fun h ↦ hnd234 h.perm_231),
      @dist_comm X m.toPseudoMetricSpace x₄ x₂, @dist_comm X m.toPseudoMetricSpace x₄ x₃,
      @dist_comm X m.toPseudoMetricSpace x₂ x₁]
    field_simp [hd24_pos]
  rw [tetragonEC4Condition_iff, hr1, hr2, hr3, hr4]
  exact ⟨rfl, rfl, rfl⟩

/-- Necessity of `SatisfiesTetragonEC4` for any angle space admitting a Euclidean-compatible metric
`m`. -/
theorem satisfiesTetragonEC4_of_isEuclideanCompatible {X : Type*}
    {S : Metric.AngleSpace X} {m : MetricSpace X} (hm : S.IsEuclideanCompatibleMetric m) :
    SatisfiesTetragonEC4 S :=
  fun _ _ _ _ h12 h13 h14 h23 h24 h34 hnd123 hnd124 hnd134 hnd234 ↦
    tetragonEC4Condition_of_isEuclideanCompatible hm h12 h13 h14 h23 h24 h34
      hnd123 hnd124 hnd134 hnd234

/-- **Proposition part `(c)` (`manuscript.tex:627-644`)**: a non-degenerate four-point angle
space `S` admits a Euclidean-compatible metric if and only if `(EC1)` (`S.IsEuclidean`), `(EC3)`
(`SatisfiesTetragonMetrizability S`), and `(EC4)` (`SatisfiesTetragonEC4 S`) hold. -/
theorem exists_euclideanCompatible_metric_tetragon_iff_ec1_ec3_ec4 {X : Type*} [Fintype X]
    (hcard : Fintype.card X = 4) (S : Metric.AngleSpace X)
    (hnontriv : ∀ a b c : X, a ≠ b → b ≠ c → a ≠ c → ¬ S.Collinear a b c) :
    (∃ m : MetricSpace X, S.IsEuclideanCompatibleMetric m) ↔
      S.IsEuclidean ∧ SatisfiesTetragonMetrizability S ∧ SatisfiesTetragonEC4 S := by
  constructor
  · rintro ⟨m, hm⟩
    have heuc : S.IsEuclidean := isEuclidean_of_isEuclideanCompatible hm
    have hmet : SatisfiesTetragonMetrizability S :=
      (exists_euclideanCompatible_metric_tetragon_iff hcard S heuc hnontriv).1.mp ⟨m, hm⟩
    exact ⟨heuc, hmet, satisfiesTetragonEC4_of_isEuclideanCompatible hm⟩
  · rintro ⟨heuc, hmet, _⟩
    exact (exists_euclideanCompatible_metric_tetragon_iff hcard S heuc hnontriv).1.mpr hmet

/-- Non-vacuous joint-hypothesis witness for `SatisfiesLawOfSinesOnNonTrivialTrigons`,
`SatisfiesTetragonMetrizability`, `SatisfiesTetragonEC4`, `TetragonEC4Condition`, and
`exists_euclideanCompatible_metric_tetragon_iff_ec1_ec3_ec4`, realized by the pullback of
`EuclideanSpace ℝ (Fin 2)` along `i ↦ (i, i^2)` on `Fin 4`. -/
theorem threeAndFourPoint_witness_euclideanTwo :
    ∃ (S : Metric.AngleSpace (Fin 4)) (m : MetricSpace (Fin 4)),
      S.IsNonTrivial ∧
      S.IsEuclidean ∧
      (∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c → ¬ S.Collinear a b c) ∧
      S.IsEuclideanCompatibleMetric m ∧
      SatisfiesLawOfSinesOnNonTrivialTrigons S m ∧
      SatisfiesTetragonMetrizability S ∧
      SatisfiesTetragonEC4 S ∧
      TetragonEC4Condition S 0 1 2 3 := by
  let z : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ e2Pt (i : ℝ) ((i : ℝ) ^ 2)
  have hinj : Function.Injective z := by
    intro i j hij
    have hsq : dist (z i) (z j) ^ 2 = 0 := by rw [hij, dist_self]; norm_num
    dsimp only [z] at hsq
    rw [e2Pt_dist_sq] at hsq
    have hsub : (i : ℝ) = (j : ℝ) := by
      nlinarith [sq_nonneg ((i : ℝ) - (j : ℝ)), sq_nonneg ((i : ℝ) ^ 2 - (j : ℝ) ^ 2)]
    exact Fin.ext (Nat.cast_injective hsub)
  let S : Metric.AngleSpace (Fin 4) :=
    (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))).pullback z hinj
  let m : MetricSpace (Fin 4) := MetricSpace.induced z hinj inferInstance
  have hnot_sb : ∀ {t₁ t₂ t₃ : ℝ}, t₁ ≠ t₂ → t₂ ≠ t₃ → t₁ ≠ t₃ →
      ¬ Metric.StrictBetween (e2Pt t₁ (t₁ ^ 2)) (e2Pt t₂ (t₂ ^ 2)) (e2Pt t₃ (t₃ ^ 2)) := by
    rintro t₁ t₂ t₃ h12 h23 h13 ⟨_, _, _, hd⟩
    have hsq : (dist (e2Pt t₁ (t₁ ^ 2)) (e2Pt t₃ (t₃ ^ 2)) ^ 2 -
        dist (e2Pt t₁ (t₁ ^ 2)) (e2Pt t₂ (t₂ ^ 2)) ^ 2 -
        dist (e2Pt t₂ (t₂ ^ 2)) (e2Pt t₃ (t₃ ^ 2)) ^ 2) ^ 2 -
        4 * dist (e2Pt t₁ (t₁ ^ 2)) (e2Pt t₂ (t₂ ^ 2)) ^ 2 *
          dist (e2Pt t₂ (t₂ ^ 2)) (e2Pt t₃ (t₃ ^ 2)) ^ 2 = 0 := by
      rw [← hd]
      ring
    rw [e2Pt_dist_sq, e2Pt_dist_sq, e2Pt_dist_sq] at hsq
    have hpoly : (((t₁ - t₃) ^ 2 + (t₁ ^ 2 - t₃ ^ 2) ^ 2 -
        ((t₁ - t₂) ^ 2 + (t₁ ^ 2 - t₂ ^ 2) ^ 2) -
        ((t₂ - t₃) ^ 2 + (t₂ ^ 2 - t₃ ^ 2) ^ 2)) ^ 2 -
        4 * ((t₁ - t₂) ^ 2 + (t₁ ^ 2 - t₂ ^ 2) ^ 2) *
          ((t₂ - t₃) ^ 2 + (t₂ ^ 2 - t₃ ^ 2) ^ 2)) =
        -4 * ((t₂ - t₁) * (t₃ - t₂) * (t₃ - t₁)) ^ 2 := by ring
    rw [hpoly] at hsq
    have hprod : (t₂ - t₁) * (t₃ - t₂) * (t₃ - t₁) = 0 := by nlinarith
    rcases mul_eq_zero.mp hprod with h123 | h13'
    · rcases mul_eq_zero.mp h123 with h | h
      · exact h12 (sub_eq_zero.mp h).symm
      · exact h23 (sub_eq_zero.mp h).symm
    · exact h13 (sub_eq_zero.mp h13').symm
  have hnontriv : ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c → ¬ S.Collinear a b c := by
    intro a b c hab hbc hac hc
    rw [AngleSpace.pullback_collinear_iff, AngleSpace.collinear_iff,
      AngleSpace.ofInnerProductSpace_between] at hc
    have ha : (a : ℝ) ≠ (b : ℝ) := fun h ↦ hab (Fin.ext (Nat.cast_injective h))
    have hb : (b : ℝ) ≠ (c : ℝ) := fun h ↦ hbc (Fin.ext (Nat.cast_injective h))
    have hc' : (a : ℝ) ≠ (c : ℝ) := fun h ↦ hac (Fin.ext (Nat.cast_injective h))
    rcases hc with h | h | h
    · exact hnot_sb ha.symm hc' hb h
    · exact hnot_sb ha hb hc' h
    · exact hnot_sb hc' hb.symm ha h
  have hsnt : S.IsNonTrivial := by
    rw [AngleSpace.isNonTrivial_def]
    exact ⟨0, 1, 2, by decide, by decide, by decide,
      hnontriv 0 1 2 (by decide) (by decide) (by decide)⟩
  have hm : S.IsEuclideanCompatibleMetric m :=
    AngleSpace.isEuclideanCompatibleMetric_pullback
      (isEuclideanCompatibleMetric_ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))) z hinj
  obtain ⟨heuc, hmet, hec4⟩ :=
    (exists_euclideanCompatible_metric_tetragon_iff_ec1_ec3_ec4
      (Fintype.card_fin 4) S hnontriv).mp ⟨m, hm⟩
  have hlos : SatisfiesLawOfSinesOnNonTrivialTrigons S m :=
    ((isEuclideanCompatibleMetric_iff_lawOfSines_and_between_of_isEuclidean heuc).mp hm).2
  have hec4_0123 : TetragonEC4Condition S 0 1 2 3 :=
    hec4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hnontriv 0 1 2 (by decide) (by decide) (by decide))
      (hnontriv 0 1 3 (by decide) (by decide) (by decide))
      (hnontriv 0 2 3 (by decide) (by decide) (by decide))
      (hnontriv 1 2 3 (by decide) (by decide) (by decide))
  exact ⟨S, m, hsnt, heuc, hnontriv, hm, hlos, hmet, hec4, hec4_0123⟩

end PropositionPartC

end Papers.arxiv_2011_12152

end
