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
public import Papers.arxiv_2011_12152.PentagonHexagon
public import Papers.arxiv_2011_12152.EuclideanCompatibility
public import Mathlib.Data.Fin.Basic

/-!
# Section 3 (Part IV): Four-Point Subspace Characterization (, Claims 1–3)

Formalization of the `v3` (`manuscript.tex`) four-point subspace formulation of Theorem
 (`manuscript.tex:380-383`) and its Claims 1–3 (`manuscript.tex:483-595`) from
Luis Felipe Prieto-Martínez, *A solution to two old problems by Menger concerning angle spaces*
(`arXiv:2011.12152v3`), using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Four-point subtype vs. pullback equivalence**:
   `exists_euclideanCompatible_fourPointSubtypes_iff_fin4Pullbacks` relates Euclidean-compatible
   metrics on all `4`-element subspaces `S.subtype T` (`T.ncard = 4`) to all injective pullbacks
   `S.pullback z hz` (`z : Fin 4 → X`).
2. **Claim 1 (`manuscript.tex:483`, 5-point metrizability)**:
   `exists_euclideanCompatible_metric_fin5_of_fourPointSubspaces` proves that any non-degenerate
   pentagon whose four-point subspaces admit Euclidean-compatible metrics admits a
   Euclidean-compatible metric on all five points, and
   `exists_euclideanCompatible_metric_fin5_all_of_fourPointSubspaces` proves the general 5-point
   version (including degenerate/collinear configurations) with prescribed edge length on `(0, 1)`.
3. **Claim 2 (`manuscript.tex:531`, 6-point metrizability)**:
   `exists_euclideanCompatible_metric_fin6_of_fourPointSubspaces` proves that any non-degenerate
   hexagon whose four-point subspaces admit Euclidean-compatible metrics admits a
   Euclidean-compatible metric on all six points, and
   `exists_euclideanCompatible_metric_fin6_all_of_fourPointSubspaces` proves the general 6-point
   version (including degenerate/collinear configurations) with prescribed edge length on `(0, 1)`.
4. **Claim 3, Theorem , and witness (`manuscript.tex:380-383, 576-595`)**:
   `exists_euclideanCompatible_metric_iff_of_fin4Pullbacks`,
   `exists_euclideanCompatible_metric_iff_of_fourPointSubspaces`, and
   `fourPointCharacterization_witness_euclideanTwo` establish that a non-trivial angle space with at
   least four points admits a Euclidean-compatible metric (unique up to positive scaling) if and
   only if every four-point subspace does, witnessed on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

namespace Papers.arxiv_2011_12152

open Metric

/-! ### Four-Point Subtype vs. `Fin 4` Pullback Bridge -/

section SubtypePullbackBridge

/-- Every four-element subtype `S.subtype T` (`T.ncard = 4`) of an angle space `S` admits a
Euclidean-compatible metric if and only if every injective pullback `S.pullback z hz` on `Fin 4`
does. -/
theorem exists_euclideanCompatible_fourPointSubtypes_iff_fin4Pullbacks {X : Type*}
    (S : Metric.AngleSpace X) :
    (∀ T : Set X, T.ncard = 4 →
      ∃ mT : MetricSpace T, (S.subtype T).IsEuclideanCompatibleMetric mT) ↔
    (∀ z : Fin 4 → X, ∀ hz : Function.Injective z,
      ∃ m4 : MetricSpace (Fin 4), (S.pullback z hz).IsEuclideanCompatibleMetric m4) := by
  constructor
  · intro hsub z hz
    let T : Set X := Set.range z
    let e : Fin 4 ≃ T := Equiv.ofInjective z hz
    have hT : T.ncard = 4 := by
      rw [Set.ncard_range_of_injective hz, Nat.card_fin]
    obtain ⟨mT, hmT⟩ := hsub T hT
    refine ⟨MetricSpace.induced e e.injective mT, ?_⟩
    rw [AngleSpace.isEuclideanCompatibleMetric_iff]
    intro b a c hba hca
    have h := (AngleSpace.isEuclideanCompatibleMetric_iff.mp hmT)
      (e.injective.ne hba) (e.injective.ne hca)
    have he : ∀ i : Fin 4, (e i).1 = z i := fun _ ↦ rfl
    simp only [AngleSpace.subtype_angle] at h
    simp only [AngleSpace.pullback_angle]
    rwa [he b, he a, he c] at h
  · intro hpull T hT
    have hfin : T.Finite := Set.finite_of_ncard_pos (by omega)
    let : Fintype T := hfin.fintype
    have hcard : Fintype.card T = 4 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact hT
    let e : T ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
    let z : Fin 4 → X := fun i ↦ (e.symm i).1
    have hz : Function.Injective z := Subtype.val_injective.comp e.symm.injective
    obtain ⟨m4, hm4⟩ := hpull z hz
    refine ⟨MetricSpace.induced e e.injective m4, ?_⟩
    rw [AngleSpace.isEuclideanCompatibleMetric_iff]
    intro b a c hba hca
    have h := (AngleSpace.isEuclideanCompatibleMetric_iff.mp hm4)
      (e.injective.ne hba) (e.injective.ne hca)
    simp only [AngleSpace.pullback_angle, AngleSpace.subtype_angle, z,
      Equiv.symm_apply_apply] at h ⊢
    exact h

end SubtypePullbackBridge

/-! ### Private Helpers for 5- and 6-Point Gluing -/

section GluingHelpers

private lemma fin6_triple_avoid_12345 (i j k : Fin 6) :
    (i ≠ 5 ∧ j ≠ 5 ∧ k ≠ 5) ∨ (i ≠ 4 ∧ j ≠ 4 ∧ k ≠ 4) ∨
      (i ≠ 3 ∧ j ≠ 3 ∧ k ≠ 3) ∨ (i ≠ 2 ∧ j ≠ 2 ∧ k ≠ 2) ∨
      (i ≠ 1 ∧ j ≠ 1 ∧ k ≠ 1) := by
  revert i j k
  decide

private def symmDist {n : ℕ} (upper : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else if i < j then upper i j else upper j i

private lemma symmDist_self {n : ℕ} (upper : Fin n → Fin n → ℝ) (i : Fin n) :
    symmDist upper i i = 0 := by
  simp [symmDist]

private lemma symmDist_comm {n : ℕ} (upper : Fin n → Fin n → ℝ) (i j : Fin n) :
    symmDist upper i j = symmDist upper j i := by
  simp only [symmDist]
  by_cases hij : i = j
  · subst hij; simp
  · rcases lt_trichotomy i j with h | h | h
    · simp [hij, h, Ne.symm hij, not_lt.mpr h.le]
    · exact absurd h hij
    · simp [hij, Ne.symm hij, h, not_lt.mpr h.le]

private lemma symmDist_pos {n : ℕ} {upper : Fin n → Fin n → ℝ}
    (hpos : ∀ i j : Fin n, i < j → 0 < upper i j) {i j : Fin n} (hij : i ≠ j) :
    0 < symmDist upper i j := by
  rcases lt_trichotomy i j with h | h | h
  · simp only [symmDist, hij, ↓reduceIte, h]; exact hpos i j h
  · exact absurd h hij
  · simp only [symmDist, hij, ↓reduceIte, not_lt.mpr h.le]; exact hpos j i h

private lemma symmDist_match_of_upper {n m : ℕ} {upper : Fin n → Fin n → ℝ}
    {v : Fin m → Fin n} (mt : MetricSpace (Fin m))
    (hup : ∀ a b : Fin m, a ≤ b → symmDist upper (v a) (v b) = @dist (Fin m) mt.toDist a b)
    (i j : Fin m) :
    symmDist upper (v i) (v j) = @dist (Fin m) mt.toDist i j := by
  rcases le_total i j with h | h
  · exact hup i j h
  · rw [symmDist_comm, @dist_comm (Fin m) mt.toPseudoMetricSpace]; exact hup j i h

private lemma metric_pullback_of_succAbove {n : ℕ} {T : Metric.AngleSpace (Fin (n + 1))}
    {w : Fin (n + 1)} {mn : MetricSpace (Fin n)}
    (hmn : (T.pullback w.succAbove Fin.succAbove_right_injective).IsEuclideanCompatibleMetric mn)
    (d : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hmatch : ∀ p q : Fin n, d (w.succAbove p) (w.succAbove q) = @dist (Fin n) mn.toDist p q)
    {i j k : Fin (n + 1)} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : i ≠ w) (hj : j ≠ w) (hk : k ≠ w) :
    ∃ (m3 : MetricSpace (Fin 3)) (hinj' : Function.Injective ![i, j, k]),
      (T.pullback ![i, j, k] hinj').IsEuclideanCompatibleMetric m3 ∧
      d i j = @dist (Fin 3) m3.toDist 0 1 ∧
      d j k = @dist (Fin 3) m3.toDist 1 2 ∧
      d i k = @dist (Fin 3) m3.toDist 0 2 := by
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hj
  obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq hk
  exact metric_pullback_from_fin hmn d hmatch hij hjk hik a b c ha hb hc

private lemma fin5_pullback_agree_of_triple {Y : Type*} {U : Metric.AngleSpace Y}
    {z₁ z₂ : Fin 5 → Y} {hz₁ : Function.Injective z₁} {hz₂ : Function.Injective z₂}
    {m₁ m₂ : MetricSpace (Fin 5)}
    (hm₁ : (U.pullback z₁ hz₁).IsEuclideanCompatibleMetric m₁)
    (hm₂ : (U.pullback z₂ hz₂).IsEuclideanCompatibleMetric m₂)
    {a₁ b₁ c₁ a₂ b₂ c₂ : Fin 5}
    (ha : z₁ a₁ = z₂ a₂) (hb : z₁ b₁ = z₂ b₂) (hc : z₁ c₁ = z₂ c₂)
    (hab : a₁ ≠ b₁) (hbc : b₁ ≠ c₁) (hac : a₁ ≠ c₁)
    (hnd : ¬ U.Collinear (z₁ a₁) (z₁ b₁) (z₁ c₁))
    (heq : @dist (Fin 5) m₁.toDist a₁ b₁ = @dist (Fin 5) m₂.toDist a₂ b₂) :
    @dist (Fin 5) m₁.toDist a₁ c₁ = @dist (Fin 5) m₂.toDist a₂ c₂ ∧
      @dist (Fin 5) m₁.toDist b₁ c₁ = @dist (Fin 5) m₂.toDist b₂ c₂ := by
  have hab₂ : a₂ ≠ b₂ := fun h ↦ hab (hz₁ (ha.trans ((congrArg z₂ h).trans hb.symm)))
  have hbc₂ : b₂ ≠ c₂ := fun h ↦ hbc (hz₁ (hb.trans ((congrArg z₂ h).trans hc.symm)))
  have hac₂ : a₂ ≠ c₂ := fun h ↦ hac (hz₁ (ha.trans ((congrArg z₂ h).trans hc.symm)))
  have inj3 : ∀ {u v w : Fin 5}, u ≠ v → v ≠ w → u ≠ w → Function.Injective ![u, v, w] := by
    intro u v w huv hvw huw p q hpq
    fin_cases p <;> fin_cases q <;>
      first
      | rfl | exact absurd hpq huv | exact absurd hpq huv.symm
      | exact absurd hpq huw | exact absurd hpq huw.symm
      | exact absurd hpq hvw | exact absurd hpq hvw.symm
  let f₁ : Fin 3 → Fin 5 := ![a₁, b₁, c₁]
  let f₂ : Fin 3 → Fin 5 := ![a₂, b₂, c₂]
  have hf₁ : Function.Injective f₁ := inj3 hab hbc hac
  have hf₂ : Function.Injective f₂ := inj3 hab₂ hbc₂ hac₂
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
  change @dist (Fin 5) m₂.toDist c₂ b₂ = 1 * @dist (Fin 5) m₁.toDist c₁ b₁ ∧
    @dist (Fin 5) m₂.toDist c₂ a₂ = 1 * @dist (Fin 5) m₁.toDist c₁ a₁ at res
  simp only [one_mul, @dist_comm (Fin 5) m₂.toPseudoMetricSpace c₂ b₂,
    @dist_comm (Fin 5) m₁.toPseudoMetricSpace c₁ b₁,
    @dist_comm (Fin 5) m₂.toPseudoMetricSpace c₂ a₂,
    @dist_comm (Fin 5) m₁.toPseudoMetricSpace c₁ a₁] at res
  exact ⟨res.2.symm, res.1.symm⟩

private lemma fin4_inj {X : Type*} {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective ![a, b, c, d] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl | exact absurd hij hab | exact absurd hij hab.symm
    | exact absurd hij hac | exact absurd hij hac.symm
    | exact absurd hij had | exact absurd hij had.symm
    | exact absurd hij hbc | exact absurd hij hbc.symm
    | exact absurd hij hbd | exact absurd hij hbd.symm
    | exact absurd hij hcd | exact absurd hij hcd.symm

private lemma exists_fourth_ne {X : Type*} {y : Fin 4 → X} (hy : Function.Injective y)
    (a b c : X) : ∃ d : X, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  classical
  have hcard4 : (Finset.image y Finset.univ).card = 4 := by
    rw [Finset.card_image_of_injective _ hy, Finset.card_fin]
  have hcard3 : ({a, b, c} : Finset X).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  have hnsub : ¬ (Finset.image y Finset.univ ⊆ {a, b, c}) := fun hsub ↦ by
    have := (Finset.card_le_card hsub).trans hcard3
    omega
  obtain ⟨d, _, hd_not⟩ := Finset.not_subset.mp hnsub
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd_not
  exact ⟨d, hd_not.1, hd_not.2.1, hd_not.2.2⟩

private lemma conditions_ABC_of_fin4Pullbacks {X : Type*} {S : Metric.AngleSpace X}
    (h4card : ∃ y : Fin 4 → X, Function.Injective y)
    (h4 : ∀ z : Fin 4 → X, ∀ hz : Function.Injective z,
      ∃ m4 : MetricSpace (Fin 4), (S.pullback z hz).IsEuclideanCompatibleMetric m4) :
    S.IsEuclidean ∧ SatisfiesSecondAxiomOfCollinearity S ∧
      SatisfiesTetragonMetrizability S := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := h4card
    rw [AngleSpace.isEuclidean_iff]
    intro a b c hab hbc hac
    obtain ⟨d, hda, hdb, hdc⟩ := exists_fourth_ne hy a b c
    let z : Fin 4 → X := ![a, b, c, d]
    have hz : Function.Injective z := fin4_inj hab hac hda.symm hbc hdb.symm hdc.symm
    obtain ⟨m4, hm4⟩ := h4 z hz
    have heuc4 := (AngleSpace.isEuclidean_iff.mp
      (isEuclidean_of_isEuclideanCompatible hm4)) 0 1 2 (by decide) (by decide) (by decide)
    simpa only [AngleSpace.pullback_angle, z, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] using heuc4
  · rw [satisfiesSecondAxiomOfCollinearity_iff]
    intro a b c d hab hbc hac hda hdb hdc habc hnd_ab hnd_ac hnd_bc
    let z : Fin 4 → X := ![a, b, c, d]
    have hz : Function.Injective z := fin4_inj hab hac hda.symm hbc hdb.symm hdc.symm
    obtain ⟨m4, hm4⟩ := h4 z hz
    have hsac4 := (satisfiesSecondAxiomOfCollinearity_iff.mp
      (satisfiesSecondAxiomOfCollinearity_of_isEuclideanCompatible hm4))
      0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ((AngleSpace.pullback_between S z hz 0 1 2).mpr habc)
      (fun h ↦ hnd_ab ((AngleSpace.pullback_collinear_iff hz).mp h))
      (fun h ↦ hnd_ac ((AngleSpace.pullback_collinear_iff hz).mp h))
      (fun h ↦ hnd_bc ((AngleSpace.pullback_collinear_iff hz).mp h))
    simpa only [AngleSpace.pullback_angle, z, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] using hsac4
  · rw [satisfiesTetragonMetrizability_iff]
    intro a b c d hab hac had hbc hbd hcd hnd1 hnd2 hnd3 hnd4
    let z : Fin 4 → X := ![a, b, c, d]
    have hz : Function.Injective z := fin4_inj hab hac had hbc hbd hcd
    obtain ⟨m4, hm4⟩ := h4 z hz
    have hmet4 := (satisfiesTetragonMetrizability_iff.mp
      (satisfiesTetragonMetrizability_of_isEuclideanCompatible hm4))
      0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun h ↦ hnd1 ((AngleSpace.pullback_collinear_iff hz).mp h))
      (fun h ↦ hnd2 ((AngleSpace.pullback_collinear_iff hz).mp h))
      (fun h ↦ hnd3 ((AngleSpace.pullback_collinear_iff hz).mp h))
      (fun h ↦ hnd4 ((AngleSpace.pullback_collinear_iff hz).mp h))
    simpa only [tetragonVertexCondition_iff, AngleSpace.pullback_angle, z,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hmet4

private lemma conditions_ABC_of_fin_ge {k : ℕ} (hk : 4 ≤ k) {X : Type*} {S : Metric.AngleSpace X}
    {x : Fin k → X} (hx : Function.Injective x)
    (h4 : ∀ z : Fin 4 → X, ∀ hz : Function.Injective z,
      ∃ m4 : MetricSpace (Fin 4), (S.pullback z hz).IsEuclideanCompatibleMetric m4) :
    S.IsEuclidean ∧ SatisfiesSecondAxiomOfCollinearity S ∧
      SatisfiesTetragonMetrizability S :=
  conditions_ABC_of_fin4Pullbacks
    ⟨fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩,
      fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) (hx h))⟩
    h4

end GluingHelpers

/-! ### Five- and Six-Point Metrizability from Four-Point Subspaces -/

section FiveAndSixPointMetrizability

/-- Every non-degenerate pentagon in an angle space `S` whose injective `Fin 4` pullbacks all
admit Euclidean-compatible metrics itself admits a Euclidean-compatible metric on `Fin 5`. -/
theorem exists_euclideanCompatible_metric_fin5_of_fourPointSubspaces
    {X : Type*} {S : Metric.AngleSpace X} {x : Fin 5 → X}
    (hx : S.IsNonDegeneratePolygon x)
    (h4 : ∀ z : Fin 4 → X, ∀ hz : Function.Injective z,
      ∃ m4 : MetricSpace (Fin 4), (S.pullback z hz).IsEuclideanCompatibleMetric m4) :
    ∃ m5 : MetricSpace (Fin 5),
      (S.pullback x
        ((AngleSpace.isNonDegeneratePolygon_def S x).mp hx).1).IsEuclideanCompatibleMetric m5 := by
  obtain ⟨hx_inj, hnd3⟩ := (AngleSpace.isNonDegeneratePolygon_def S x).mp hx
  let T : Metric.AngleSpace (Fin 5) := S.pullback x hx_inj
  have hndT : ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k → ¬ T.Collinear i j k :=
    fun i j k hij hjk hik h ↦
      hnd3 i j k hij hjk hik ((AngleSpace.pullback_collinear_iff hx_inj).mp h)
  let w4 : Fin 4 → Fin 5 := (4 : Fin 5).succAbove
  let w3 : Fin 4 → Fin 5 := (3 : Fin 5).succAbove
  let w2 : Fin 4 → Fin 5 := (2 : Fin 5).succAbove
  let w1 : Fin 4 → Fin 5 := (1 : Fin 5).succAbove
  have get_m4 : ∀ {w : Fin 4 → Fin 5} (hw : Function.Injective w),
      ∃ m : MetricSpace (Fin 4), (T.pullback w hw).IsEuclideanCompatibleMetric m := by
    intro w hw
    obtain ⟨m, hm⟩ := h4 (x ∘ w) (hx_inj.comp hw)
    refine ⟨m, AngleSpace.isEuclideanCompatibleMetric_iff.mpr fun b a c hba hca ↦ ?_⟩
    simpa only [T, AngleSpace.pullback_angle, Function.comp_apply] using
      (AngleSpace.isEuclideanCompatibleMetric_iff.mp hm) hba hca
  obtain ⟨m4, hm4, hm4_01⟩ := pullback_metric_unit_edge (z := w4)
    Fin.succAbove_right_injective (get_m4 _) 0 1 (by decide)
  obtain ⟨m3, hm3, hm3_01⟩ := pullback_metric_unit_edge (z := w3)
    Fin.succAbove_right_injective (get_m4 _) 0 1 (by decide)
  obtain ⟨m2, hm2, hm2_01⟩ := pullback_metric_unit_edge (z := w2)
    Fin.succAbove_right_injective (get_m4 _) 0 1 (by decide)
  obtain ⟨m1, hm1, hm1_01⟩ := pullback_metric_match_edge (z := w1)
    Fin.succAbove_right_injective (get_m4 _) 0 1 (by decide)
    ((@dist_pos (Fin 4) m4).mpr (by decide : (0 : Fin 4) ≠ 2))
  have agree : ∀ {p q : Fin 5} {mp mq : MetricSpace (Fin 4)},
      (T.pullback p.succAbove Fin.succAbove_right_injective).IsEuclideanCompatibleMetric mp →
      (T.pullback q.succAbove Fin.succAbove_right_injective).IsEuclideanCompatibleMetric mq →
      ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin 4,
      @dist (Fin 4) mp.toDist a₁ b₁ = @dist (Fin 4) mq.toDist a₂ b₂ →
      p.succAbove a₁ = q.succAbove a₂ → p.succAbove b₁ = q.succAbove b₂ →
      p.succAbove c₁ = q.succAbove c₂ → a₁ ≠ b₁ → b₁ ≠ c₁ → a₁ ≠ c₁ →
      @dist (Fin 4) mp.toDist a₁ c₁ = @dist (Fin 4) mq.toDist a₂ c₂ ∧
        @dist (Fin 4) mp.toDist b₁ c₁ = @dist (Fin 4) mq.toDist b₂ c₂ :=
    fun hmp hmq _ _ _ _ _ _ heq ha hb hc hab hbc hac ↦
      fin4_pullback_agree_of_triple hmp hmq ha hb hc hab hbc hac
        (hndT _ _ _ (Fin.succAbove_right_injective.ne hab)
          (Fin.succAbove_right_injective.ne hbc) (Fin.succAbove_right_injective.ne hac)) heq
  obtain ⟨h43_02, h43_12⟩ := agree hm4 hm3 0 1 2 0 1 2 (hm4_01.trans hm3_01.symm)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h42_03, h42_13⟩ := agree hm4 hm2 0 1 3 0 1 2 (hm4_01.trans hm2_01.symm)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h32_04, h32_14⟩ := agree hm3 hm2 0 1 3 0 1 3 (hm3_01.trans hm2_01.symm)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h14_03, h14_23⟩ := agree hm1 hm4 0 1 2 0 2 3 hm1_01
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h13_04, h13_24⟩ := agree hm1 hm3 0 1 3 0 2 3 (hm1_01.trans h43_02)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, h12_34⟩ := agree hm1 hm2 0 2 3 0 2 3 (h14_03.trans h42_03)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let upper5 : Fin 5 → Fin 5 → ℝ
    | 0, 1 => 1
    | 0, 2 => @dist (Fin 4) m4.toDist 0 2
    | 0, 3 => @dist (Fin 4) m4.toDist 0 3
    | 0, 4 => @dist (Fin 4) m3.toDist 0 3
    | 1, 2 => @dist (Fin 4) m4.toDist 1 2
    | 1, 3 => @dist (Fin 4) m4.toDist 1 3
    | 1, 4 => @dist (Fin 4) m3.toDist 1 3
    | 2, 3 => @dist (Fin 4) m4.toDist 2 3
    | 2, 4 => @dist (Fin 4) m3.toDist 2 3
    | 3, 4 => @dist (Fin 4) m2.toDist 2 3
    | _, _ => 0
  let d : Fin 5 → Fin 5 → ℝ := symmDist upper5
  have hd_self : ∀ i, d i i = 0 := symmDist_self upper5
  have hd_comm : ∀ i j, d i j = d j i := symmDist_comm upper5
  have hd_pos : ∀ i j, i ≠ j → 0 < d i j := fun _ _ hij ↦
    symmDist_pos (fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first
        | exact absurd hab (by decide)
        | exact zero_lt_one
        | exact (@dist_pos (Fin 4) m4).mpr (by decide)
        | exact (@dist_pos (Fin 4) m3).mpr (by decide)
        | exact (@dist_pos (Fin 4) m2).mpr (by decide)) hij
  have m4_match := symmDist_match_of_upper (upper := upper5) (v := w4) m4 fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | simp [symmDist, upper5, w4, Fin.succAbove, @dist_self (Fin 4) m4.toPseudoMetricSpace,
          hm4_01]
  have m3_match := symmDist_match_of_upper (upper := upper5) (v := w3) m3 fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | simp [symmDist, upper5, w3, Fin.succAbove, @dist_self (Fin 4) m3.toPseudoMetricSpace,
          hm3_01, h43_02, h43_12]
  have m2_match := symmDist_match_of_upper (upper := upper5) (v := w2) m2 fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | simp [symmDist, upper5, w2, Fin.succAbove, @dist_self (Fin 4) m2.toPseudoMetricSpace,
          hm2_01, h42_03, h42_13, h32_04, h32_14]
  have m1_match := symmDist_match_of_upper (upper := upper5) (v := w1) m1 fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | simp [symmDist, upper5, w1, Fin.succAbove, hm1_01, h14_03, h14_23, h13_04, h13_24,
          h12_34]
  have hd_triple : ∀ {i j k : Fin 5}, i ≠ j → j ≠ k → i ≠ k →
      ∃ (m : MetricSpace (Fin 3)) (hinj' : Function.Injective ![i, j, k]),
        (T.pullback ![i, j, k] hinj').IsEuclideanCompatibleMetric m ∧
        d i j = @dist (Fin 3) m.toDist 0 1 ∧
        d j k = @dist (Fin 3) m.toDist 1 2 ∧
        d i k = @dist (Fin 3) m.toDist 0 2 := by
    intro i j k hij hjk hik
    rcases fin5_triple_avoid_1234 i j k with
        ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
    · exact metric_pullback_of_succAbove hm4 d m4_match hij hjk hik hi hj hk
    · exact metric_pullback_of_succAbove hm3 d m3_match hij hjk hik hi hj hk
    · exact metric_pullback_of_succAbove hm2 d m2_match hij hjk hik hi hj hk
    · exact metric_pullback_of_succAbove hm1 d m1_match hij hjk hik hi hj hk
  obtain ⟨m, hm, _⟩ := metricSpace_of_local_triple_compat d hd_self hd_pos hd_comm hd_triple
  exact ⟨m, hm⟩

/-- Every non-degenerate hexagon in an angle space `S` whose injective `Fin 4` pullbacks all
admit Euclidean-compatible metrics itself admits a Euclidean-compatible metric on `Fin 6`. -/
theorem exists_euclideanCompatible_metric_fin6_of_fourPointSubspaces
    {X : Type*} {S : Metric.AngleSpace X} {x : Fin 6 → X}
    (hx : S.IsNonDegeneratePolygon x)
    (h4 : ∀ z : Fin 4 → X, ∀ hz : Function.Injective z,
      ∃ m4 : MetricSpace (Fin 4), (S.pullback z hz).IsEuclideanCompatibleMetric m4) :
    ∃ m6 : MetricSpace (Fin 6),
      (S.pullback x
        ((AngleSpace.isNonDegeneratePolygon_def S x).mp hx).1).IsEuclideanCompatibleMetric m6 := by
  obtain ⟨hx_inj, hnd3⟩ := (AngleSpace.isNonDegeneratePolygon_def S x).mp hx
  let T : Metric.AngleSpace (Fin 6) := S.pullback x hx_inj
  have hndT : ∀ i j k : Fin 6, i ≠ j → j ≠ k → i ≠ k → ¬ T.Collinear i j k :=
    fun i j k hij hjk hik h ↦
      hnd3 i j k hij hjk hik ((AngleSpace.pullback_collinear_iff hx_inj).mp h)
  let v5 : Fin 5 → Fin 6 := (5 : Fin 6).succAbove
  let v4 : Fin 5 → Fin 6 := (4 : Fin 6).succAbove
  let v3 : Fin 5 → Fin 6 := (3 : Fin 6).succAbove
  let v2 : Fin 5 → Fin 6 := (2 : Fin 6).succAbove
  let v1 : Fin 5 → Fin 6 := (1 : Fin 6).succAbove
  have get_m5 : ∀ {v : Fin 5 → Fin 6} (hv : Function.Injective v),
      ∃ m : MetricSpace (Fin 5), (T.pullback v hv).IsEuclideanCompatibleMetric m := by
    intro v hv
    have hnd_xv : S.IsNonDegeneratePolygon (x ∘ v) := by
      rw [AngleSpace.isNonDegeneratePolygon_def]
      exact ⟨hx_inj.comp hv, fun i j k hij hjk hik ↦
        hnd3 (v i) (v j) (v k) (hv.ne hij) (hv.ne hjk) (hv.ne hik)⟩
    obtain ⟨m, hm⟩ := exists_euclideanCompatible_metric_fin5_of_fourPointSubspaces hnd_xv h4
    refine ⟨m, AngleSpace.isEuclideanCompatibleMetric_iff.mpr fun b a c hba hca ↦ ?_⟩
    simpa only [T, AngleSpace.pullback_angle, Function.comp_apply] using
      (AngleSpace.isEuclideanCompatibleMetric_iff.mp hm) hba hca
  obtain ⟨n5, hn5, hn5_01⟩ := pullback_metric_unit_edge (z := v5)
    Fin.succAbove_right_injective (get_m5 _) 0 1 (by decide)
  obtain ⟨n4, hn4, hn4_01⟩ := pullback_metric_unit_edge (z := v4)
    Fin.succAbove_right_injective (get_m5 _) 0 1 (by decide)
  obtain ⟨n3, hn3, hn3_01⟩ := pullback_metric_unit_edge (z := v3)
    Fin.succAbove_right_injective (get_m5 _) 0 1 (by decide)
  obtain ⟨n2, hn2, hn2_01⟩ := pullback_metric_unit_edge (z := v2)
    Fin.succAbove_right_injective (get_m5 _) 0 1 (by decide)
  obtain ⟨n1, hn1, hn1_01⟩ := pullback_metric_match_edge (z := v1)
    Fin.succAbove_right_injective (get_m5 _) 0 1 (by decide)
    ((@dist_pos (Fin 5) n5).mpr (by decide : (0 : Fin 5) ≠ 2))
  have agree : ∀ {p q : Fin 6} {np nq : MetricSpace (Fin 5)},
      (T.pullback p.succAbove Fin.succAbove_right_injective).IsEuclideanCompatibleMetric np →
      (T.pullback q.succAbove Fin.succAbove_right_injective).IsEuclideanCompatibleMetric nq →
      ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin 5,
      @dist (Fin 5) np.toDist a₁ b₁ = @dist (Fin 5) nq.toDist a₂ b₂ →
      p.succAbove a₁ = q.succAbove a₂ → p.succAbove b₁ = q.succAbove b₂ →
      p.succAbove c₁ = q.succAbove c₂ → a₁ ≠ b₁ → b₁ ≠ c₁ → a₁ ≠ c₁ →
      @dist (Fin 5) np.toDist a₁ c₁ = @dist (Fin 5) nq.toDist a₂ c₂ ∧
        @dist (Fin 5) np.toDist b₁ c₁ = @dist (Fin 5) nq.toDist b₂ c₂ :=
    fun hnp hnq _ _ _ _ _ _ heq ha hb hc hab hbc hac ↦
      fin5_pullback_agree_of_triple hnp hnq ha hb hc hab hbc hac
        (hndT _ _ _ (Fin.succAbove_right_injective.ne hab)
          (Fin.succAbove_right_injective.ne hbc) (Fin.succAbove_right_injective.ne hac)) heq
  obtain ⟨h54_02, h54_12⟩ := agree hn5 hn4 0 1 2 0 1 2 (hn5_01.trans hn4_01.symm)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h54_03, h54_13⟩ := agree hn5 hn4 0 1 3 0 1 3 (hn5_01.trans hn4_01.symm)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, h54_23⟩ := agree hn5 hn4 0 2 3 0 2 3 h54_02
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h53_02, h53_12⟩ := agree hn5 hn3 0 1 2 0 1 2 (hn5_01.trans hn3_01.symm)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h53_04, h53_14⟩ := agree hn5 hn3 0 1 4 0 1 3 (hn5_01.trans hn3_01.symm)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, h53_24⟩ := agree hn5 hn3 0 2 4 0 2 3 h53_02
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h52_03, h52_13⟩ := agree hn5 hn2 0 1 3 0 1 2 (hn5_01.trans hn2_01.symm)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h52_04, h52_14⟩ := agree hn5 hn2 0 1 4 0 1 3 (hn5_01.trans hn2_01.symm)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, h52_34⟩ := agree hn5 hn2 0 3 4 0 2 3 h52_03
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h43_05, h43_15⟩ := agree hn4 hn3 0 1 4 0 1 4 (hn4_01.trans hn3_01.symm)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, h43_25⟩ := agree hn4 hn3 0 2 4 0 2 4 (h54_02.symm.trans h53_02)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h42_05, h42_15⟩ := agree hn4 hn2 0 1 4 0 1 4 (hn4_01.trans hn2_01.symm)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, h42_35⟩ := agree hn4 hn2 0 3 4 0 2 4 (h54_03.symm.trans h52_03)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, h32_45⟩ := agree hn3 hn2 0 3 4 0 3 4 (h53_04.symm.trans h52_04)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h15_03, h15_23⟩ := agree hn1 hn5 0 1 2 0 2 3 hn1_01
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h15_04, h15_24⟩ := agree hn1 hn5 0 1 3 0 2 4 hn1_01
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, h15_34⟩ := agree hn1 hn5 0 2 3 0 3 4 h15_03
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h14_05, h14_25⟩ := agree hn1 hn4 0 1 4 0 2 4 (hn1_01.trans h54_02)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, h14_35⟩ := agree hn1 hn4 0 2 4 0 3 4 (h15_03.trans h54_03)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, h13_45⟩ := agree hn1 hn3 0 3 4 0 3 4 (h15_04.trans h53_04)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let upper6 : Fin 6 → Fin 6 → ℝ
    | 0, 1 => 1
    | 0, 2 => @dist (Fin 5) n5.toDist 0 2
    | 0, 3 => @dist (Fin 5) n5.toDist 0 3
    | 0, 4 => @dist (Fin 5) n5.toDist 0 4
    | 0, 5 => @dist (Fin 5) n4.toDist 0 4
    | 1, 2 => @dist (Fin 5) n5.toDist 1 2
    | 1, 3 => @dist (Fin 5) n5.toDist 1 3
    | 1, 4 => @dist (Fin 5) n5.toDist 1 4
    | 1, 5 => @dist (Fin 5) n4.toDist 1 4
    | 2, 3 => @dist (Fin 5) n5.toDist 2 3
    | 2, 4 => @dist (Fin 5) n5.toDist 2 4
    | 2, 5 => @dist (Fin 5) n4.toDist 2 4
    | 3, 4 => @dist (Fin 5) n5.toDist 3 4
    | 3, 5 => @dist (Fin 5) n4.toDist 3 4
    | 4, 5 => @dist (Fin 5) n3.toDist 3 4
    | _, _ => 0
  let d : Fin 6 → Fin 6 → ℝ := symmDist upper6
  have hd_self : ∀ i, d i i = 0 := symmDist_self upper6
  have hd_comm : ∀ i j, d i j = d j i := symmDist_comm upper6
  have hd_pos : ∀ i j, i ≠ j → 0 < d i j := fun _ _ hij ↦
    symmDist_pos (fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first
        | exact absurd hab (by decide)
        | exact zero_lt_one
        | exact (@dist_pos (Fin 5) n5).mpr (by decide)
        | exact (@dist_pos (Fin 5) n4).mpr (by decide)
        | exact (@dist_pos (Fin 5) n3).mpr (by decide)) hij
  have n5_match := symmDist_match_of_upper (upper := upper6) (v := v5) n5 fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | simp [symmDist, upper6, v5, Fin.succAbove, @dist_self (Fin 5) n5.toPseudoMetricSpace,
          hn5_01]
  have n4_match := symmDist_match_of_upper (upper := upper6) (v := v4) n4 fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | simp [symmDist, upper6, v4, Fin.succAbove, @dist_self (Fin 5) n4.toPseudoMetricSpace,
          hn4_01, h54_02, h54_03, h54_12, h54_13, h54_23]
  have n3_match := symmDist_match_of_upper (upper := upper6) (v := v3) n3 fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | simp [symmDist, upper6, v3, Fin.succAbove, @dist_self (Fin 5) n3.toPseudoMetricSpace,
          hn3_01, h53_02, h53_04, h43_05, h53_12, h53_14, h43_15, h53_24, h43_25]
  have n2_match := symmDist_match_of_upper (upper := upper6) (v := v2) n2 fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | simp [symmDist, upper6, v2, Fin.succAbove, @dist_self (Fin 5) n2.toPseudoMetricSpace,
          hn2_01, h52_03, h52_04, h42_05, h52_13, h52_14, h42_15, h52_34, h42_35, h32_45]
  have n1_match := symmDist_match_of_upper (upper := upper6) (v := v1) n1 fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | simp [symmDist, upper6, v1, Fin.succAbove, hn1_01, h15_03, h15_04, h14_05, h15_23,
          h15_24, h14_25, h15_34, h14_35, h13_45]
  have hd_triple : ∀ {i j k : Fin 6}, i ≠ j → j ≠ k → i ≠ k →
      ∃ (m : MetricSpace (Fin 3)) (hinj' : Function.Injective ![i, j, k]),
        (T.pullback ![i, j, k] hinj').IsEuclideanCompatibleMetric m ∧
        d i j = @dist (Fin 3) m.toDist 0 1 ∧
        d j k = @dist (Fin 3) m.toDist 1 2 ∧
        d i k = @dist (Fin 3) m.toDist 0 2 := by
    intro i j k hij hjk hik
    rcases fin6_triple_avoid_12345 i j k with
        ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
    · exact metric_pullback_of_succAbove hn5 d n5_match hij hjk hik hi hj hk
    · exact metric_pullback_of_succAbove hn4 d n4_match hij hjk hik hi hj hk
    · exact metric_pullback_of_succAbove hn3 d n3_match hij hjk hik hi hj hk
    · exact metric_pullback_of_succAbove hn2 d n2_match hij hjk hik hi hj hk
    · exact metric_pullback_of_succAbove hn1 d n1_match hij hjk hik hi hj hk
  obtain ⟨m, hm, _⟩ := metricSpace_of_local_triple_compat d hd_self hd_pos hd_comm hd_triple
  exact ⟨m, hm⟩

/-- Every injective five-point tuple in an angle space `S` whose injective `Fin 4` pullbacks all
admit Euclidean-compatible metrics itself admits a Euclidean-compatible metric on `Fin 5` with
prescribed positive distance `lam` between `0` and `1`. -/
theorem exists_euclideanCompatible_metric_fin5_all_of_fourPointSubspaces
    {X : Type*} {S : Metric.AngleSpace X} {x : Fin 5 → X} (hx : Function.Injective x)
    (h4 : ∀ z : Fin 4 → X, ∀ hz : Function.Injective z,
      ∃ m4 : MetricSpace (Fin 4), (S.pullback z hz).IsEuclideanCompatibleMetric m4)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ m5 : MetricSpace (Fin 5),
      (S.pullback x hx).IsEuclideanCompatibleMetric m5 ∧
      @dist (Fin 5) m5.toDist 0 1 = lam := by
  obtain ⟨heuc, hsac, hmet⟩ := conditions_ABC_of_fin_ge (by decide : 4 ≤ 5) hx h4
  exact pullback_metric_match_edge hx (exists_metric_fin5 heuc hsac hmet hx) 0 1 (by decide) hlam

/-- Every injective six-point tuple in an angle space `S` whose injective `Fin 4` pullbacks all
admit Euclidean-compatible metrics itself admits a Euclidean-compatible metric on `Fin 6` with
prescribed positive distance `lam` between `0` and `1`. -/
theorem exists_euclideanCompatible_metric_fin6_all_of_fourPointSubspaces
    {X : Type*} {S : Metric.AngleSpace X} {x : Fin 6 → X} (hx : Function.Injective x)
    (h4 : ∀ z : Fin 4 → X, ∀ hz : Function.Injective z,
      ∃ m4 : MetricSpace (Fin 4), (S.pullback z hz).IsEuclideanCompatibleMetric m4)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ m6 : MetricSpace (Fin 6),
      (S.pullback x hx).IsEuclideanCompatibleMetric m6 ∧
      @dist (Fin 6) m6.toDist 0 1 = lam := by
  obtain ⟨heuc, hsac, hmet⟩ := conditions_ABC_of_fin_ge (by decide : 4 ≤ 6) hx h4
  exact pullback_metric_match_edge hx (exists_metric_fin6 heuc hsac hmet hx) 0 1 (by decide) hlam

end FiveAndSixPointMetrizability

/-! ### Four-Point Subspace Characterization of Euclidean Compatibility -/

section FourPointTheorem

/-- A non-trivial angle space `S` on a type `X` with at least four distinct points admits a
Euclidean-compatible metric if and only if every injective pullback `S.pullback z hz` on `Fin 4`
does, and any two Euclidean-compatible metrics on `X` differ by a positive constant factor. -/
theorem exists_euclideanCompatible_metric_iff_of_fin4Pullbacks
    {X : Type*} {S : Metric.AngleSpace X} (hnt : S.IsNonTrivial)
    (h4card : ∃ y : Fin 4 → X, Function.Injective y) :
    ((∃ m : MetricSpace X, S.IsEuclideanCompatibleMetric m) ↔
      ∀ z : Fin 4 → X, ∀ hz : Function.Injective z,
        ∃ m4 : MetricSpace (Fin 4), (S.pullback z hz).IsEuclideanCompatibleMetric m4) ∧
    (∀ m₁ m₂ : MetricSpace X,
      S.IsEuclideanCompatibleMetric m₁ → S.IsEuclideanCompatibleMetric m₂ →
        ∃ k : ℝ, 0 < k ∧ ∀ x y : X, @dist X m₂.toDist x y = k * @dist X m₁.toDist x y) := by
  obtain ⟨hmain, huniq⟩ := exists_euclideanCompatible_metric_iff_of_isNonTrivial hnt
  refine ⟨?_, huniq⟩
  constructor
  · rintro ⟨m, hm⟩ z hz
    exact ⟨MetricSpace.induced z hz m, AngleSpace.isEuclideanCompatibleMetric_pullback hm z hz⟩
  · intro h4
    apply hmain.mpr
    obtain ⟨y, hy⟩ := h4card
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [AngleSpace.isEuclidean_iff]
      intro a b c hab hbc hac
      obtain ⟨d, hda, hdb, hdc⟩ := exists_fourth_ne hy a b c
      let z : Fin 4 → X := ![a, b, c, d]
      have hz : Function.Injective z := fin4_inj hab hac hda.symm hbc hdb.symm hdc.symm
      obtain ⟨m4, hm4⟩ := h4 z hz
      have heuc4 := (AngleSpace.isEuclidean_iff.mp
        (isEuclidean_of_isEuclideanCompatible hm4)) 0 1 2 (by decide) (by decide) (by decide)
      simpa only [AngleSpace.pullback_angle, z, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] using heuc4
    · rw [satisfiesSecondAxiomOfCollinearity_iff]
      intro a b c d hab hbc hac hda hdb hdc habc hnd_ab hnd_ac hnd_bc
      let z : Fin 4 → X := ![a, b, c, d]
      have hz : Function.Injective z := fin4_inj hab hac hda.symm hbc hdb.symm hdc.symm
      obtain ⟨m4, hm4⟩ := h4 z hz
      have hsac4 := (satisfiesSecondAxiomOfCollinearity_iff.mp
        (satisfiesSecondAxiomOfCollinearity_of_isEuclideanCompatible hm4))
        0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ((AngleSpace.pullback_between S z hz 0 1 2).mpr habc)
        (fun h ↦ hnd_ab ((AngleSpace.pullback_collinear_iff hz).mp h))
        (fun h ↦ hnd_ac ((AngleSpace.pullback_collinear_iff hz).mp h))
        (fun h ↦ hnd_bc ((AngleSpace.pullback_collinear_iff hz).mp h))
      simpa only [AngleSpace.pullback_angle, z, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] using hsac4
    · rw [satisfiesTetragonMetrizability_iff]
      intro a b c d hab hac had hbc hbd hcd hnd1 hnd2 hnd3 hnd4
      let z : Fin 4 → X := ![a, b, c, d]
      have hz : Function.Injective z := fin4_inj hab hac had hbc hbd hcd
      obtain ⟨m4, hm4⟩ := h4 z hz
      have hmet4 := (satisfiesTetragonMetrizability_iff.mp
        (satisfiesTetragonMetrizability_of_isEuclideanCompatible hm4))
        0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun h ↦ hnd1 ((AngleSpace.pullback_collinear_iff hz).mp h))
        (fun h ↦ hnd2 ((AngleSpace.pullback_collinear_iff hz).mp h))
        (fun h ↦ hnd3 ((AngleSpace.pullback_collinear_iff hz).mp h))
        (fun h ↦ hnd4 ((AngleSpace.pullback_collinear_iff hz).mp h))
      simpa only [tetragonVertexCondition_iff, AngleSpace.pullback_angle, z,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hmet4
    · change SatisfiesGlobalCompatibilityII S
      rw [satisfiesGlobalCompatibilityII_iff]
      have mk_id : ∀ {k : ℕ} {x : Fin k → X} (hx : S.IsNonDegeneratePolygon x),
          AngleSpace.IsNonDegeneratePolygon
            (S.pullback x ((AngleSpace.isNonDegeneratePolygon_def S x).mp hx).1) id := by
        intro k x hx
        obtain ⟨hx_inj, hnd⟩ := (AngleSpace.isNonDegeneratePolygon_def S _).mp hx
        rw [AngleSpace.isNonDegeneratePolygon_def]
        exact ⟨Function.injective_id, fun i j k hij hjk hik hcol ↦
          hnd i j k hij hjk hik ((AngleSpace.pullback_collinear_iff hx_inj).mp hcol)⟩
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · obtain ⟨m5, hm5⟩ := exists_euclideanCompatible_metric_fin5_of_fourPointSubspaces hx h4
        simpa only [pentagonCondition_iff, AngleSpace.pullback_angle, id_eq] using
          pentagonCondition_of_isEuclideanCompatible hm5 (mk_id hx)
      · obtain ⟨m6, hm6⟩ := exists_euclideanCompatible_metric_fin6_of_fourPointSubspaces hx h4
        simpa only [hexagonCondition_iff, AngleSpace.pullback_angle, id_eq] using
          hexagonCondition_of_isEuclideanCompatible hm6 (mk_id hx)

/-- **Four-Point Subspace Characterization of Euclidean Compatibility**: a non-trivial angle space
`S` on a type `X` with at least four distinct points admits a Euclidean-compatible metric if and
only if every four-element subspace `S.subtype T` (`T.ncard = 4`) does, and any two
Euclidean-compatible metrics on `X` differ by a positive constant factor. -/
theorem exists_euclideanCompatible_metric_iff_of_fourPointSubspaces
    {X : Type*} {S : Metric.AngleSpace X} (hnt : S.IsNonTrivial)
    (h4card : ∃ a b c d : X, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    ((∃ m : MetricSpace X, S.IsEuclideanCompatibleMetric m) ↔
      ∀ T : Set X, T.ncard = 4 →
        ∃ mT : MetricSpace T, (S.subtype T).IsEuclideanCompatibleMetric mT) ∧
    (∀ m₁ m₂ : MetricSpace X,
      S.IsEuclideanCompatibleMetric m₁ → S.IsEuclideanCompatibleMetric m₂ →
        ∃ k : ℝ, 0 < k ∧ ∀ x y : X, @dist X m₂.toDist x y = k * @dist X m₁.toDist x y) := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩ := h4card
  have hmain := exists_euclideanCompatible_metric_iff_of_fin4Pullbacks hnt
    ⟨![a, b, c, d], fin4_inj hab hac had hbc hbd hcd⟩
  rw [← exists_euclideanCompatible_fourPointSubtypes_iff_fin4Pullbacks S] at hmain
  exact hmain

/-- Non-vacuity witness for the four-point subspace characterization on the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`. -/
theorem fourPointCharacterization_witness_euclideanTwo :
    let S := Metric.AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))
    S.IsNonTrivial ∧
    (∃ a b c d : EuclideanSpace ℝ (Fin 2),
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
    (∀ T : Set (EuclideanSpace ℝ (Fin 2)), T.ncard = 4 →
      ∃ mT : MetricSpace T, (S.subtype T).IsEuclideanCompatibleMetric mT) ∧
    (∃ m : MetricSpace (EuclideanSpace ℝ (Fin 2)), S.IsEuclideanCompatibleMetric m) := by
  intro S
  let a : EuclideanSpace ℝ (Fin 2) := e2Pt 0 0
  let b : EuclideanSpace ℝ (Fin 2) := e2Pt 1 0
  let c : EuclideanSpace ℝ (Fin 2) := e2Pt 0 1
  let d : EuclideanSpace ℝ (Fin 2) := e2Pt 2 0
  have hab_d : dist a b = 1 := e2Pt_dist_origin_right 1 zero_le_one
  have had_d : dist a d = 2 := e2Pt_dist_origin_right 2 zero_le_two
  have hac_d : dist a c = 1 := by rw [e2Pt_dist]; norm_num
  have hbd_d : dist b d = 1 := by rw [e2Pt_dist]; norm_num
  have hbc_sq : dist b c ^ 2 = 2 := by rw [e2Pt_dist_sq]; norm_num
  have hcd_sq : dist c d ^ 2 = 5 := by rw [e2Pt_dist_sq]; norm_num
  have hab : a ≠ b := dist_pos.mp (by rw [hab_d]; norm_num)
  have hac : a ≠ c := dist_pos.mp (by rw [hac_d]; norm_num)
  have had : a ≠ d := dist_pos.mp (by rw [had_d]; norm_num)
  have hbd : b ≠ d := dist_pos.mp (by rw [hbd_d]; norm_num)
  have hbc : b ≠ c := fun h ↦ by rw [h, dist_self] at hbc_sq; norm_num at hbc_sq
  have hcd : c ≠ d := fun h ↦ by rw [h, dist_self] at hcd_sq; norm_num at hcd_sq
  have hncol : ¬ S.Collinear a b c := by
    rw [AngleSpace.collinear_iff]
    simp only [S, AngleSpace.ofInnerProductSpace_between]
    rintro (⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩)
    · rw [dist_comm b a, hab_d, hac_d] at hd
      rw [← hd] at hbc_sq
      norm_num at hbc_sq
    · rw [hab_d, hac_d] at hd
      have h0 : dist b c = 0 := by linarith
      rw [h0] at hbc_sq
      norm_num at hbc_sq
    · rw [hac_d, hab_d, dist_comm c b] at hd
      have h0 : dist b c = 0 := by linarith
      rw [h0] at hbc_sq
      norm_num at hbc_sq
  have hnt : S.IsNonTrivial :=
    (AngleSpace.isNonTrivial_def S).mpr ⟨a, b, c, hab, hbc, hac, hncol⟩
  have h4pts : ∃ p q r s : EuclideanSpace ℝ (Fin 2),
      p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s :=
    ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩
  have hm : S.IsEuclideanCompatibleMetric inferInstance :=
    isEuclideanCompatibleMetric_ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))
  exact ⟨hnt, h4pts,
    (exists_euclideanCompatible_metric_iff_of_fourPointSubspaces hnt h4pts).1.mp
      ⟨inferInstance, hm⟩,
    ⟨inferInstance, hm⟩⟩

end FourPointTheorem

end Papers.arxiv_2011_12152

end
