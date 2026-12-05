module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoa T. Bui, Ryan Loxton, Asghar Moeini, "A
   Note on the Finite Convergence of Alternating Projections", arXiv:2008.06314 (v1),
   https://arxiv.org/abs/2008.06314. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_06314.Convergence
public import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Finite Convergence for a Polyhedron and Halfspace, Shifted Sets, and Linear Programming

Formalization of Section 4 from Hoa T. Bui, Ryan Loxton, and Asghar Moeini,
*A Note on the Finite Convergence of Alternating Projections* (`arXiv:2008.06314v1`,
`APM_Hv9.tex`):

1. **Repaired active-cone polyhedral transversality parameter** (replacing eq. (19),
   `APM_Hv9.tex:826-831`): `polyhedralAlpha` and its strict interval membership
   `polyhedralAlpha_mem_Ioo`, together with `polyhedral_eq19_counterexample` showing in `ℝ³` that
   the single-generator formula of eq. (19) fails for both Proposition 17 and Corollary 18.
2. **Condition 2 for a polyhedron and a disjoint closed halfspace** (Proposition 17, repaired
   eq. (19), eq. (20), `APM_Hv9.tex:820-878`): `polyhedral_halfspace_satisfiesCondition2`.
3. **Finite and one-step convergence for a polyhedron and a closed halfspace** (Corollary 18,
   `APM_Hv9.tex:880-902`): `polyhedral_halfspace_finite_convergence`.
4. **Minimum distance and one-step convergence under halfspace shifts** (Remark 19,
   `APM_Hv9.tex:904-914`): `shift_setDist_eq_add_norm` (part (i)) and
   `polyhedral_shift_one_step_convergence` (part (ii)).
5. **One-step shifted-projection solver for bounded linear programs** (`APM_Hv9.tex:915-923`):
   `lp_one_step_projection_optimal`.

## Main declarations

- `Papers.arxiv_2008_06314.polyhedralAlpha`, `Papers.arxiv_2008_06314.polyhedralAlpha_def`,
  `Papers.arxiv_2008_06314.polyhedralAlpha_mem_Ioo`.
- `Papers.arxiv_2008_06314.polyhedral_eq19_counterexample`.
- `Papers.arxiv_2008_06314.polyhedral_halfspace_satisfiesCondition2`.
- `Papers.arxiv_2008_06314.polyhedral_halfspace_finite_convergence`.
- `Papers.arxiv_2008_06314.shift_setDist_eq_add_norm`,
  `Papers.arxiv_2008_06314.polyhedral_shift_one_step_convergence`.
- `Papers.arxiv_2008_06314.lp_one_step_projection_optimal`.

## Source correspondence

Anchored to `APM_Hv9.tex` (`arXiv:2008.06314v1`, Section 4):
- Repaired active-cone replacement for eq. (19) (`APM_Hv9.tex:826-831`): `polyhedralAlpha`,
  `polyhedralAlpha_mem_Ioo`, and counterexample `polyhedral_eq19_counterexample`.
- Proposition 17 (repaired eq. (19), eq. (20), `APM_Hv9.tex:820-878`):
  `polyhedral_halfspace_satisfiesCondition2`.
- Corollary 18 (`APM_Hv9.tex:880-902`):
  `polyhedral_halfspace_finite_convergence`.
- Remark 19 (`APM_Hv9.tex:904-914`): `shift_setDist_eq_add_norm`,
  `polyhedral_shift_one_step_convergence`.
- Linear programming projection optimality (`APM_Hv9.tex:915-923`):
  `lp_one_step_projection_optimal`.

## Formalization Notes

- Condition 2 uses `Metric.closedBall` from `DecreaseAndConvex.lean`, which is inhabited at `x`.
- In Proposition 17 (`APM_Hv9.tex:826-831`), eq. (19) defines `α` as the minimum ray distance over
  individual generators `a_i` satisfying `⟪a_i, c⟫ > -‖a_i‖ ‖c‖`. In `ℝ^n` for `n ≥ 3`, positive
  combinations of such generators can approach `-c` arbitrarily closely even when every individual
  generator is bounded away from `ℝ₊(-c)`, so eq. (19) does not suffice for Proposition 17 or
  Corollary 18 (`polyhedral_eq19_counterexample`). Here `polyhedralAlpha` replaces eq. (19) with
  the active-cone infimum over all nonzero vectors in active cones `cone {a i | i ∈ I}` not
  containing `-c`, making Proposition 17, Corollary 18, Remark 19(ii), and the Section 4 LP
  one-step optimality result hold in every dimension. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2008_06314

/-! ### Polyhedral Transversality Parameter -/

section PolyhedralAlpha

/-- Set of unit-ray distances `d(v / ‖v‖, ℝ₊(-c))` over nonzero vectors `v` in active cones
`cone {a i | i ∈ I}` (`I : Finset (Fin m)`) that do not contain `-c` (active-cone replacement for
the single-generator set in eq. (19), `APM_Hv9.tex:826-831`). -/
noncomputable def activeRayDists {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {r : ℝ | ∃ (I : Finset (Fin m)) (v : EuclideanSpace ℝ (Fin n)),
    -c ∉ PointedCone.hull ℝ (a '' (I : Set (Fin m))) ∧
    v ∈ PointedCone.hull ℝ (a '' (I : Set (Fin m))) ∧
    v ≠ 0 ∧
    r = Metric.infDist (‖v‖⁻¹ • v) (rayCone (-c))}

/-- Repaired active-cone polyhedral transversality constant `α` replacing eq. (19)
(`APM_Hv9.tex:826-831`) for a polyhedron `{x | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}` and halfspace
`{x | ⟪c, x⟫_ℝ ≤ M}` in `EuclideanSpace ℝ (Fin n)`, defined via the infimum of unit-ray distances
over nonzero vectors in active cones `cone {a i | i ∈ I}` not containing `-c` (yielding `1 / 2`
when no such nonzero cone vector exists). -/
noncomputable def polyhedralAlpha {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * min 1 (sInf (insert 1 (activeRayDists a c)))

/-- Definitional unfolding of `polyhedralAlpha`. -/
theorem polyhedralAlpha_def {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n)) :
    polyhedralAlpha a c =
      (1 / 2 : ℝ) * min 1 (sInf (insert 1 (activeRayDists a c))) :=
  rfl

private lemma isClosed_pointedCone_hull_finset {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m)) :
    IsClosed (PointedCone.hull ℝ (a '' (I : Set (Fin m))) : Set (EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let C : PointedCone ℝ E := PointedCone.hull ℝ (a '' (I : Set (Fin m)))
  have hCFG : Submodule.FG C := Submodule.fg_span (I.finite_toSet.image a)
  let Cdual :=
    PointedCone.dual (LinearMap.id : Module.Dual ℝ E →ₗ[ℝ] Module.Dual ℝ E).flip (C : Set E)
  have hC_eq : (C : Set E) = ⋂ φ : Cdual, {v : E | 0 ≤ (φ : Module.Dual ℝ E) v} := by
    ext v
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [← Submodule.FG.cone_dual_dual_flip_id hCFG, PointedCone.mem_dual, Subtype.forall]
    rfl
  rw [hC_eq]
  exact isClosed_iInter fun φ ↦
    isClosed_le continuous_const
      (LinearMap.continuous_of_finiteDimensional (φ : Module.Dual ℝ E))

private lemma exists_pos_lower_bound_cone {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0)
    (I : Finset (Fin m))
    (hnegc : -c ∉ PointedCone.hull ℝ (a '' (I : Set (Fin m)))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ PointedCone.hull ℝ (a '' (I : Set (Fin m))), v ≠ 0 →
      δ ≤ Metric.infDist (‖v‖⁻¹ • v) (rayCone (-c)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let C : PointedCone ℝ E := PointedCone.hull ℝ (a '' (I : Set (Fin m)))
  let K : Set E := (C : Set E) ∩ Metric.sphere (0 : E) 1
  by_cases hK : K.Nonempty
  · have hK_comp : IsCompact K :=
      (isCompact_sphere (0 : E) 1).inter_left (isClosed_pointedCone_hull_finset a I)
    obtain ⟨v₀, hv₀K, hv₀_min⟩ := hK_comp.exists_isMinOn hK
      (Metric.continuous_infDist_pt (rayCone (-c))).continuousOn
    refine ⟨Metric.infDist v₀ (rayCone (-c)), ?_, fun v hvC hv0 ↦ ?_⟩
    · by_contra hle
      push Not at hle
      have hdist0 : Metric.infDist v₀ (rayCone (-c)) = 0 :=
        le_antisymm hle Metric.infDist_nonneg
      have hv₀_norm : ‖v₀‖ = 1 := by simpa [K] using hv₀K.2
      have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀_norm
      have hv₀_unit : ‖v₀‖⁻¹ • v₀ = v₀ := by simp [hv₀_norm]
      have hsq0 : (Metric.infDist (‖v₀‖⁻¹ • v₀) (rayCone (-c))) ^ 2 = 0 := by
        rw [hv₀_unit, hdist0, sq, mul_zero]
      rw [infDist_unit_rayCone_sq (neg_ne_zero.2 hc) hv₀_ne] at hsq0
      split_ifs at hsq0 with hpos
      · have hnc_pos : 0 < ‖-c‖ := norm_pos_iff.2 (neg_ne_zero.2 hc)
        have hden_pos : 0 < ‖-c‖ ^ 2 * ‖v₀‖ ^ 2 := by positivity
        have hinner_eq : (inner ℝ v₀ (-c)) ^ 2 = ‖-c‖ ^ 2 * ‖v₀‖ ^ 2 := by
          have hdiv1 : (inner ℝ v₀ (-c)) ^ 2 / (‖-c‖ ^ 2 * ‖v₀‖ ^ 2) = 1 := by linarith
          exact (div_eq_one_iff_eq hden_pos.ne').1 hdiv1
        have hinner_pos : 0 < inner ℝ v₀ (-c) := by rwa [real_inner_comm] at hpos
        have hinner_val : inner ℝ v₀ (-c) = ‖-c‖ * ‖v₀‖ := by
          nlinarith [mul_pos hnc_pos (show 0 < ‖v₀‖ by linarith)]
        have hvec_sq : ‖‖-c‖ • v₀ - ‖v₀‖ • (-c)‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, norm_smul, norm_smul,
            Real.norm_of_nonneg hnc_pos.le, Real.norm_of_nonneg (norm_nonneg v₀),
            real_inner_smul_left, real_inner_smul_right, hinner_val]
          ring
        have hvec_eq : ‖-c‖ • v₀ = -c := by
          have hsub0 : ‖-c‖ • v₀ - ‖v₀‖ • (-c) = 0 :=
            norm_eq_zero.1 (by nlinarith [norm_nonneg (‖-c‖ • v₀ - ‖v₀‖ • (-c))])
          have h1 := sub_eq_zero.1 hsub0
          rwa [hv₀_norm, one_smul] at h1
        have hnegc_mem : -c ∈ C := by
          have hsmul : ‖-c‖ • v₀ ∈ C := PointedCone.smul_mem C (norm_nonneg (-c)) hv₀K.1
          rwa [hvec_eq] at hsmul
        exact hnegc hnegc_mem
      · norm_num at hsq0
    · have huK : ‖v‖⁻¹ • v ∈ K := by
        refine ⟨PointedCone.smul_mem C (inv_nonneg.2 (norm_nonneg v)) hvC, ?_⟩
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
      exact hv₀_min huK
  · refine ⟨1, zero_lt_one, fun v hvC hv0 ↦ ?_⟩
    exfalso
    apply hK
    refine ⟨‖v‖⁻¹ • v, PointedCone.smul_mem C (inv_nonneg.2 (norm_nonneg v)) hvC, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]

/-- Whenever `c ≠ 0`, `polyhedralAlpha a c` lies strictly in `(0, 1)` (`APM_Hv9.tex:890-894`). -/
theorem polyhedralAlpha_mem_Ioo {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0) :
    polyhedralAlpha a c ∈ Set.Ioo 0 1 := by
  classical
  rw [polyhedralAlpha_def]
  have hne : (insert (1 : ℝ) (activeRayDists a c)).Nonempty :=
    ⟨1, Set.mem_insert 1 (activeRayDists a c)⟩
  have hsInf_le_one : sInf (insert (1 : ℝ) (activeRayDists a c)) ≤ 1 := by
    refine csInf_le ⟨0, ?_⟩ (Set.mem_insert 1 (activeRayDists a c))
    rintro r (rfl | ⟨I, v, _, _, _, rfl⟩)
    · exact zero_le_one
    · exact Metric.infDist_nonneg
  have hmin_le_one : min 1 (sInf (insert (1 : ℝ) (activeRayDists a c))) ≤ 1 := min_le_left _ _
  choose δ hδ_pos hδ_le using fun (I : {I : Finset (Fin m) //
      -c ∉ PointedCone.hull ℝ (a '' (I : Set (Fin m)))}) ↦
    exists_pos_lower_bound_cone a hc I.1 I.2
  let finSet : Finset ℝ :=
    insert 1 (Finset.univ.image fun I : {I : Finset (Fin m) //
      -c ∉ PointedCone.hull ℝ (a '' (I : Set (Fin m)))} ↦ δ I)
  have hfin_ne : finSet.Nonempty := Finset.insert_nonempty _ _
  have hfin_pos : 0 < finSet.min' hfin_ne := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.1 hr with rfl | hr_img
    · exact zero_lt_one
    · rcases Finset.mem_image.1 hr_img with ⟨I, _, rfl⟩
      exact hδ_pos I
  have hlb_sInf : finSet.min' hfin_ne ≤ sInf (insert (1 : ℝ) (activeRayDists a c)) := by
    refine le_csInf hne ?_
    rintro r (rfl | ⟨I, v, hnegc, hvC, hv0, rfl⟩)
    · exact Finset.min'_le _ _ (Finset.mem_insert_self 1 _)
    · have hmem_fin : δ ⟨I, hnegc⟩ ∈ finSet :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      exact (Finset.min'_le _ _ hmem_fin).trans (hδ_le ⟨I, hnegc⟩ v hvC hv0)
  have hsInf_pos : 0 < sInf (insert (1 : ℝ) (activeRayDists a c)) := hfin_pos.trans_le hlb_sInf
  have hmin_pos : 0 < min 1 (sInf (insert (1 : ℝ) (activeRayDists a c))) :=
    lt_min zero_lt_one hsInf_pos
  exact ⟨by positivity, by linarith⟩

end PolyhedralAlpha

/-! ### Auxiliary Polyhedron and Halfspace Geometry Lemmas -/

section PolyhedralHelpers

private lemma isClosed_halfspace_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (c : X) (M : ℝ) : IsClosed {x : X | inner ℝ c x ≤ M} :=
  isClosed_le (continuous_const.inner continuous_id) continuous_const

private lemma convex_halfspace_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (c : X) (M : ℝ) : Convex ℝ {x : X | inner ℝ c x ≤ M} := by
  intro x hx y hy a b ha hb hab
  rw [Set.mem_ofPred_eq] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc a * inner ℝ c x + b * inner ℝ c y ≤ a * M + b * M :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = (a + b) * M := by ring
    _ = M := by rw [hab, one_mul]

private lemma isClosed_polyhedron_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {ι : Type*} (a : ι → X) (b : ι → ℝ) :
    IsClosed {x : X | ∀ i, inner ℝ (a i) x ≤ b i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_halfspace_le (a i) (b i)

private lemma convex_polyhedron_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {ι : Type*} (a : ι → X) (b : ι → ℝ) :
    Convex ℝ {x : X | ∀ i, inner ℝ (a i) x ≤ b i} := by
  rw [Set.ofPred_forall]
  exact convex_iInter fun i ↦ convex_halfspace_le (a i) (b i)

private lemma proximalNormalCone_halfspace_subset_rayCone
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {c : X} (hc : c ≠ 0) (M : ℝ) {u : X} (hu : u ∈ {x : X | inner ℝ c x ≤ M}) :
    proximalNormalCone {x : X | inner ℝ c x ≤ M} u ⊆ rayCone c := by
  intro w hw
  rw [proximalNormalCone_eq_convexNormalCone_of_convex (convex_halfspace_le c M)] at hw
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
  rw [Set.mem_ofPred_eq] at hu
  rcases lt_or_eq_of_le hu with hlt | heq
  · have hnhds : {x : X | inner ℝ c x ≤ M} ∈ 𝓝 u :=
      Filter.mem_of_superset
        ((isOpen_lt (continuous_const.inner continuous_id) continuous_const).mem_nhds hlt)
        fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt h)
    have hcone0 := proximalNormalCone_eq_singleton_zero_of_mem_nhds hnhds
    rw [proximalNormalCone_eq_convexNormalCone_of_convex (convex_halfspace_le c M)] at hcone0
    rw [hcone0] at hw
    rw [Set.mem_singleton_iff.1 hw]
    exact zero_mem_rayCone c
  · have horth : ∀ v : X, inner ℝ c v ≤ 0 → inner ℝ w v ≤ 0 := by
      intro v hv
      have huv : u + v ∈ {x : X | inner ℝ c x ≤ M} := by
        rw [Set.mem_ofPred_eq, inner_add_right, heq]
        linarith
      simpa [add_sub_cancel_left] using hw.2 (u + v) huv
    set t : ℝ := inner ℝ c w / ‖c‖ ^ 2
    set v : X := w - t • c
    have hcv : inner ℝ c v = 0 := by
      dsimp [v, t]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hc_pos.ne']
      ring
    have hwv : inner ℝ w v = 0 :=
      le_antisymm (horth v hcv.le) (by
        have h1 := horth (-v) (by rw [inner_neg_right, hcv, neg_zero])
        rw [inner_neg_right, neg_nonpos] at h1
        exact h1)
    have hv_zero : v = 0 := by
      rw [← norm_eq_zero]
      have hsq : ‖v‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        calc inner ℝ v v = inner ℝ (w - t • c) v := rfl
          _ = inner ℝ w v - t * inner ℝ c v := by rw [inner_sub_left, real_inner_smul_left]
          _ = 0 := by rw [hwv, hcv, mul_zero, sub_zero]
      nlinarith [norm_nonneg v]
    have hw_eq : w = t • c := sub_eq_zero.1 hv_zero
    have ht_nonneg : 0 ≤ t := by
      have hnegc : inner ℝ w (-c) ≤ 0 := horth (-c) (by
        rw [inner_neg_right, real_inner_self_eq_norm_sq]
        nlinarith [sq_nonneg ‖c‖])
      rw [inner_neg_right, neg_nonpos, real_inner_comm] at hnegc
      dsimp [t]
      exact div_nonneg hnegc (sq_nonneg _)
    exact ⟨t, ht_nonneg, hw_eq⟩

private lemma infDist_halfspace_eq_of_le
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {c : X} (hc : c ≠ 0) (M : ℝ) {y : X} (hy : M ≤ inner ℝ c y) :
    Metric.infDist y {x : X | inner ℝ c x ≤ M} = (inner ℝ c y - M) / ‖c‖ := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
  set A : Set X := {x : X | inner ℝ c x ≤ M}
  set p : X := y - ((inner ℝ c y - M) / ‖c‖ ^ 2) • c
  have hpA : p ∈ A := by
    rw [Set.mem_ofPred_eq]
    dsimp [p]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hmul : (inner ℝ c y - M) / ‖c‖ ^ 2 * ‖c‖ ^ 2 = inner ℝ c y - M :=
      div_mul_cancel₀ _ (pow_ne_zero 2 hc_pos.ne')
    linarith
  have hp_near : p ∈ VariationalAnalysis.nearestPts A y := by
    rw [VariationalAnalysis.mem_nearestPts_iff_inner_le_zero_of_convex (convex_halfspace_le c M)]
    refine ⟨hpA, fun u hu ↦ ?_⟩
    have hyp : y - p = ((inner ℝ c y - M) / ‖c‖ ^ 2) • c := sub_sub_cancel y _
    have hup : inner ℝ c (u - p) ≤ 0 := by
      rw [inner_sub_right]
      dsimp [p]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hmul : (inner ℝ c y - M) / ‖c‖ ^ 2 * ‖c‖ ^ 2 = inner ℝ c y - M :=
        div_mul_cancel₀ _ (pow_ne_zero 2 hc_pos.ne')
      rw [Set.mem_ofPred_eq] at hu
      linarith
    rw [hyp, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sub_nonneg.2 hy) (sq_nonneg _)) hup
  have hdist := (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hp_near).2
  rw [← hdist, dist_eq_norm]
  have hyp : y - p = ((inner ℝ c y - M) / ‖c‖ ^ 2) • c := sub_sub_cancel y _
  rw [hyp, norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 hy) (sq_nonneg _))]
  field_simp [hc_pos.ne']

private lemma proximalNormalCone_polyhedron_subset_hull {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ {x | ∀ i, inner ℝ (a i) x ≤ b i}) :
    proximalNormalCone {x | ∀ i, inner ℝ (a i) x ≤ b i} y ⊆
      (PointedCone.hull ℝ (a '' {i : Fin m | inner ℝ (a i) y = b i}) :
        Set (EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let B : Set E := {x | ∀ i, inner ℝ (a i) x ≤ b i}
  let g : Fin m → (E →ᴬ[ℝ] ℝ) := fun i ↦
    (innerSL ℝ (a i)).toContinuousAffineMap - ContinuousAffineMap.const ℝ E (b i)
  have hBg : B = {x | ∀ i, g i x ≤ 0} := by
    ext x
    simp [B, g]
  have hcone := VariationalAnalysis.feasibleDirCone_eq_active_cone g hBg hy
  let I_y := {i : Fin m // inner ℝ (a i) y = b i}
  let C : PointedCone ℝ E := PointedCone.hull ℝ (Set.range fun i : I_y ↦ a i.1)
  have hC_eq : (C : Set E) =
      (PointedCone.hull ℝ (a '' {i : Fin m | inner ℝ (a i) y = b i}) : Set E) := by
    have hrange : (Set.range fun i : I_y ↦ a i.1) = a '' {i : Fin m | inner ℝ (a i) y = b i} := by
      ext u
      simp [I_y]
    dsimp [C]
    rw [hrange]
  have hCFG : Submodule.FG C := Submodule.fg_span (Set.finite_range _)
  intro v hv
  rw [← hC_eq, SetLike.mem_coe, ← Submodule.FG.cone_dual_dual_flip_id hCFG]
  intro φ hφ
  have hφC : ∀ i : I_y, 0 ≤ φ (a i.1) := fun i ↦
    hφ (PointedCone.subset_hull ⟨i, rfl⟩)
  let z : E := (InnerProductSpace.toDual ℝ E).symm φ.toContinuousLinearMap
  have hφ_eq : ∀ u : E, φ u = inner ℝ z u := fun u ↦ by
    have h1 : (InnerProductSpace.toDual ℝ E) z u = φ.toContinuousLinearMap u := by simp [z]
    simpa [InnerProductSpace.toDual_apply_apply] using h1.symm
  have hz_cone : -z ∈ VariationalAnalysis.feasibleDirCone B y := by
    rw [hcone]
    rintro ⟨i, hi⟩
    have hi' : inner ℝ (a i) y = b i := sub_eq_zero.1 (by simpa [g, innerSL_apply_apply] using hi)
    have h1 := hφC ⟨i, hi'⟩
    rw [hφ_eq, real_inner_comm] at h1
    simp only [g, ContinuousAffineMap.sub_contLinear,
      ContinuousLinearMap.toContinuousAffineMap_contLinear,
      ContinuousAffineMap.const_contLinear, sub_zero, innerSL_apply_apply]
    rw [inner_neg_right, neg_nonpos]
    exact h1
  obtain ⟨t, ht, hyt⟩ := hz_cone
  rw [proximalNormalCone_eq_convexNormalCone_of_convex (convex_polyhedron_le a b)] at hv
  have hinner := hv.2 (y + t • (-z)) hyt
  rw [add_sub_cancel_left, real_inner_smul_right, inner_neg_right] at hinner
  have hzv : 0 ≤ inner ℝ v z := by
    have : 0 ≤ t * inner ℝ v z := by linarith
    exact nonneg_of_mul_nonneg_right this ht
  rw [LinearMap.id_apply, hφ_eq, real_inner_comm]
  exact hzv

end PolyhedralHelpers

/-! ### Proposition 17 and Corollary 18: Finite Convergence for Polyhedron and Halfspace -/

section Proposition17AndCorollary18

/-- **Proposition 17: Condition 2 for a polyhedron and a disjoint closed halfspace**
(repaired eq. (19), eq. (20), `APM_Hv9.tex:820-878`): in `EuclideanSpace ℝ (Fin n)`, a closed
halfspace `A = {x | ⟪c, x⟫_ℝ ≤ M}` (`c ≠ 0`) and a disjoint convex polyhedron
`B = {x | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}` satisfy `SatisfiesCondition2 A B (polyhedralAlpha a c) 0`,
using the active-cone constant `polyhedralAlpha` in place of the single-generator eq. (19). -/
theorem polyhedral_halfspace_satisfiesCondition2 {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0) (M : ℝ)
    (hdisj : ({x | inner ℝ c x ≤ M} ∩ {x | ∀ i, inner ℝ (a i) x ≤ b i}) = ∅) :
    SatisfiesCondition2 {x | inner ℝ c x ≤ M} {x | ∀ i, inner ℝ (a i) x ≤ b i}
      (polyhedralAlpha a c) 0 := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let A : Set E := {x | inner ℝ c x ≤ M}
  let B : Set E := {x | ∀ i, inner ℝ (a i) x ≤ b i}
  set α : ℝ := polyhedralAlpha a c
  have hα : α ∈ Set.Ioo 0 1 := polyhedralAlpha_mem_Ioo a hc
  refine ⟨hα, ⟨le_rfl, zero_le_one⟩, fun x hx y hy hdist ↦ ?_⟩
  have hy_notA : y ∉ A := fun hyA ↦ by
    have hemp : y ∈ (∅ : Set E) := hdisj ▸ ⟨hyA, hy.1⟩
    exact hemp
  have hxy_ne : x ≠ y := fun h ↦ hy_notA (h ▸ hx.1)
  have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.2 hxy_ne
  set R : Set E := A ∩ Metric.closedBall y ‖x - y‖ ∩
    Metric.ball x (α * (‖x - y‖ - 0 * setDist A B))
  have hx_mem_R : x ∈ R := by
    refine ⟨⟨hx.1, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
    · simp only [zero_mul, sub_zero]
      exact Metric.mem_ball_self (mul_pos hα.1 hxy_pos)
  refine le_csInf ⟨Metric.infDist (‖y - x‖⁻¹ • (y - x)) (proximalNormalCone A x),
    x, hx_mem_R, rfl⟩ ?_
  rintro _ ⟨z, hzR, rfl⟩
  have hzA : z ∈ A := hzR.1.1
  have hzy_le : ‖y - z‖ ≤ ‖y - x‖ := by
    have h1 := Metric.mem_closedBall.1 hzR.1.2
    rw [dist_eq_norm, norm_sub_rev z y, norm_sub_rev x y] at h1
    exact h1
  have hzx_lt : ‖x - z‖ < α * ‖x - y‖ := by
    have h1 := Metric.mem_ball.1 hzR.2
    simp only [zero_mul, sub_zero, dist_eq_norm, norm_sub_rev z x] at h1
    exact h1
  have hyz_ne : y ≠ z := fun h ↦ hy_notA (h ▸ hzA)
  have hyz_pos : 0 < ‖y - z‖ := norm_sub_pos_iff.2 hyz_ne
  have hyx_pos : 0 < ‖y - x‖ := norm_sub_pos_iff.2 hxy_ne.symm
  obtain ⟨x', hx'⟩ := VariationalAnalysis.nonempty_nearestPts_of_isClosed ⟨x, hx.1⟩
    (isClosed_halfspace_le c M) y
  have hx'y_cone : y - x' ∈ proximalNormalCone A x' :=
    sub_mem_proximalNormalCone_of_mem_nearestPts hx'
  obtain ⟨t', ht'_nn, ht'_eq⟩ := proximalNormalCone_halfspace_subset_rayCone hc M hx'.1 hx'y_cone
  have ht'_pos : 0 < t' := by
    refine lt_of_le_of_ne ht'_nn fun ht0 ↦ ?_
    have hyx'_eq : y = x' := sub_eq_zero.1 (by rw [ht'_eq, ← ht0, zero_smul])
    exact hy_notA (hyx'_eq ▸ hx'.1)
  have hnegc_notB : -c ∉ proximalNormalCone B y := by
    intro hnegc
    have hx'y_B : x' - y ∈ proximalNormalCone B y := by
      have hrew : x' - y = t' • (-c) := by
        calc x' - y = -(y - x') := by abel
          _ = -(t' • c) := by rw [ht'_eq]
          _ = t' • (-c) := (smul_neg t' c).symm
      rw [hrew]
      exact smul_mem_proximalNormalCone hnegc ht'_nn
    have heq_sd : ‖x' - y‖ = setDist A B :=
      (norm_sub_eq_setDist_iff_mem_proximalNormalCone (convex_halfspace_le c M)
        (convex_polyhedron_le a b) hx'.1 hy.1).2 ⟨hx'y_cone, hx'y_B⟩
    have hinf_eq := (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 hx').2
    rw [dist_eq_norm, norm_sub_rev, heq_sd] at hinf_eq
    linarith
  let I_y : Finset (Fin m) := Finset.univ.filter fun i ↦ inner ℝ (a i) y = b i
  have hcone_sub : proximalNormalCone B y ⊆
      (PointedCone.hull ℝ (a '' (I_y : Set (Fin m))) : Set E) := by
    refine (proximalNormalCone_polyhedron_subset_hull a b hy.1).trans ?_
    have hset_eq : (I_y : Set (Fin m)) = {i : Fin m | inner ℝ (a i) y = b i} := by
      ext i
      simp [I_y]
    rw [hset_eq]
  have hcone_super : (PointedCone.hull ℝ (a '' (I_y : Set (Fin m))) : Set E) ⊆
      proximalNormalCone B y := by
    rw [proximalNormalCone_eq_convexNormalCone_of_convex (convex_polyhedron_le a b)]
    intro v hv
    refine ⟨hy.1, fun u hu ↦ ?_⟩
    induction hv using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨i, hi, rfl⟩
      have hi' : inner ℝ (a i) y = b i := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      rw [inner_sub_right, hi', sub_nonpos]
      exact hu i
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rw [inner_add_left]
      linarith
    | smul r w _ ih =>
      change inner ℝ ((r : ℝ) • w) (u - y) ≤ 0
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos r.2 ih
  have hnegc_not_cone : -c ∉ PointedCone.hull ℝ (a '' (I_y : Set (Fin m))) :=
    fun hmem ↦ hnegc_notB (hcone_super hmem)
  have h2α_le : 2 * α ≤ Metric.infDist (‖y - x‖⁻¹ • (y - x)) (rayCone c) := by
    have hxy_cone : x - y ∈ PointedCone.hull ℝ (a '' (I_y : Set (Fin m))) :=
      hcone_sub (sub_mem_proximalNormalCone_of_mem_nearestPts hy)
    have hmem_act : Metric.infDist (‖x - y‖⁻¹ • (x - y)) (rayCone (-c)) ∈
        insert (1 : ℝ) (activeRayDists a c) :=
      Set.mem_insert_of_mem 1 ⟨I_y, x - y, hnegc_not_cone, hxy_cone, sub_ne_zero.2 hxy_ne, rfl⟩
    have hlb0 : BddBelow (insert (1 : ℝ) (activeRayDists a c)) := by
      refine ⟨0, ?_⟩
      rintro r (rfl | ⟨_, _, _, _, _, rfl⟩)
      · exact zero_le_one
      · exact Metric.infDist_nonneg
    have h1 : 2 * α ≤ Metric.infDist (‖x - y‖⁻¹ • (x - y)) (rayCone (-c)) := by
      dsimp [α]
      rw [polyhedralAlpha_def]
      have hmin : min 1 (sInf (insert (1 : ℝ) (activeRayDists a c))) ≤
          sInf (insert (1 : ℝ) (activeRayDists a c)) :=
        min_le_right _ _
      linarith [csInf_le hlb0 hmem_act]
    have hsymm : Metric.infDist (‖y - x‖⁻¹ • (y - x)) (rayCone c) =
        Metric.infDist (‖x - y‖⁻¹ • (x - y)) (rayCone (-c)) := by
      have hsq : (Metric.infDist (‖y - x‖⁻¹ • (y - x)) (rayCone c)) ^ 2 =
          (Metric.infDist (‖x - y‖⁻¹ • (x - y)) (rayCone (-c))) ^ 2 := by
        rw [infDist_unit_rayCone_sq hc (sub_ne_zero.2 hxy_ne.symm),
          infDist_unit_rayCone_sq (neg_ne_zero.2 hc) (sub_ne_zero.2 hxy_ne)]
        have hyx : y - x = -(x - y) := (neg_sub x y).symm
        rw [hyx, inner_neg_right, inner_neg_left, inner_neg_left, inner_neg_right,
          norm_neg, norm_neg, neg_sq]
      nlinarith [Metric.infDist_nonneg (x := ‖y - x‖⁻¹ • (y - x)) (s := rayCone c),
        Metric.infDist_nonneg (x := ‖x - y‖⁻¹ • (x - y)) (s := rayCone (-c))]
    rwa [hsymm]
  have hray_le : α ≤ Metric.infDist (‖y - z‖⁻¹ • (y - z)) (rayCone c) := by
    rw [Metric.le_infDist (rayCone_nonempty c)]
    rintro _ ⟨t, ht, rfl⟩
    rw [dist_eq_norm]
    set s : ℝ := (‖y - z‖ / ‖y - x‖) * t
    have hs : 0 ≤ s := by positivity
    have hscale : ‖‖y - x‖⁻¹ • (y - z) - s • c‖ ≤ ‖‖y - z‖⁻¹ • (y - z) - t • c‖ := by
      have hvec : ‖y - x‖ • (‖y - x‖⁻¹ • (y - z) - s • c) =
          ‖y - z‖ • (‖y - z‖⁻¹ • (y - z) - t • c) := by
        have hst : ‖y - x‖ * s = ‖y - z‖ * t := by
          dsimp [s]
          field_simp [hyx_pos.ne']
        calc ‖y - x‖ • (‖y - x‖⁻¹ • (y - z) - s • c)
            = (‖y - x‖ * ‖y - x‖⁻¹) • (y - z) - (‖y - x‖ * s) • c := by
                rw [smul_sub, smul_smul, smul_smul]
          _ = (y - z) - (‖y - z‖ * t) • c := by
                rw [mul_inv_cancel₀ hyx_pos.ne', one_smul, hst]
          _ = ‖y - z‖ • (‖y - z‖⁻¹ • (y - z) - t • c) := by
                rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hyz_pos.ne', one_smul]
      have hnorm_eq := congrArg norm hvec
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hyx_pos.le,
        Real.norm_of_nonneg hyz_pos.le] at hnorm_eq
      have hmul : ‖y - z‖ * ‖‖y - z‖⁻¹ • (y - z) - t • c‖ ≤
          ‖y - x‖ * ‖‖y - z‖⁻¹ • (y - z) - t • c‖ :=
        mul_le_mul_of_nonneg_right hzy_le (norm_nonneg _)
      exact le_of_mul_le_mul_left (hnorm_eq ▸ hmul) hyx_pos
    have htri : ‖‖y - x‖⁻¹ • (y - x) - s • c‖ ≤
        ‖‖y - x‖⁻¹ • (y - z) - s • c‖ + ‖y - x‖⁻¹ * ‖x - z‖ := by
      have hdecomp : ‖y - x‖⁻¹ • (y - x) - s • c =
          (‖y - x‖⁻¹ • (y - z) - s • c) + ‖y - x‖⁻¹ • (z - x) := by
        calc ‖y - x‖⁻¹ • (y - x) - s • c
            = ‖y - x‖⁻¹ • ((y - z) + (z - x)) - s • c := by rw [sub_add_sub_cancel]
          _ = (‖y - x‖⁻¹ • (y - z) - s • c) + ‖y - x‖⁻¹ • (z - x) := by
              rw [smul_add, add_sub_right_comm]
      rw [hdecomp]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hyx_pos.le), norm_sub_rev z x]
    have hinf_s : 2 * α ≤ ‖‖y - x‖⁻¹ • (y - x) - s • c‖ :=
      h2α_le.trans ((Metric.infDist_le_dist_of_mem (smul_mem_rayCone c hs)
        (x := ‖y - x‖⁻¹ • (y - x))).trans_eq (dist_eq_norm _ _))
    have hxz_bound : ‖y - x‖⁻¹ * ‖x - z‖ ≤ α := by
      calc ‖y - x‖⁻¹ * ‖x - z‖ ≤ ‖y - x‖⁻¹ * (α * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left hzx_lt.le (inv_nonneg.2 hyx_pos.le)
        _ = α := by rw [norm_sub_rev x y]; field_simp [hyx_pos.ne']
    linarith
  exact hray_le.trans ((Metric.le_infDist (proximalNormalCone_nonempty hzA)).2 fun w hw ↦
    Metric.infDist_le_dist_of_mem (proximalNormalCone_halfspace_subset_rayCone hc M hzA hw))

/-- **Corollary 18: Finite and one-step convergence for a polyhedron and a closed halfspace**
(`APM_Hv9.tex:880-902`, with repaired active-cone constant `α = polyhedralAlpha a c`): for a
disjoint closed halfspace `A = {x | ⟪c, x⟫_ℝ ≤ M}` (`c ≠ 0`) and convex polyhedron
`B = {x | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}` with `0 < setDist A B`, any alternating projection sequence
initiated at `x 0 ∈ A` reaches `setDist A B` in at most `2 * N + 1` steps, where
`N = ⌊log (d(A, B) / d(x 0, B)) / log (1 - α²)⌋₊`, and in a single step (`N = 0`) whenever
`d(x 0, B) < d(A, B) / (1 - α²)`. -/
theorem polyhedral_halfspace_finite_convergence {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0) (M : ℝ)
    (hdisj : ({x | inner ℝ c x ≤ M} ∩ {x | ∀ i, inner ℝ (a i) x ≤ b i}) = ∅)
    (hd : 0 < setDist {x | inner ℝ c x ≤ M} {x | ∀ i, inner ℝ (a i) x ≤ b i})
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : IsAlternatingProjSeq {x | inner ℝ c x ≤ M} {x | ∀ i, inner ℝ (a i) x ≤ b i} x) :
    let A : Set (EuclideanSpace ℝ (Fin n)) := {x | inner ℝ c x ≤ M}
    let B : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, inner ℝ (a i) x ≤ b i}
    let α : ℝ := polyhedralAlpha a c
    let N : ℕ := ⌊Real.log (setDist A B / Metric.infDist (x 0) B) / Real.log (1 - α ^ 2)⌋₊
    (Metric.infDist (x (2 * N + 1)) A = setDist A B ∧
      ∀ k ≥ 2 * N + 1, ‖x (k + 1) - x k‖ = setDist A B) ∧
    (Metric.infDist (x 0) B < setDist A B / (1 - α ^ 2) →
      Metric.infDist (x 1) A = setDist A B ∧ ∀ k ≥ 1, ‖x (k + 1) - x k‖ = setDist A B) := by
  intro A B α N
  have hcond : SatisfiesCondition2 A B α 0 :=
    polyhedral_halfspace_satisfiesCondition2 a b hc M hdisj
  have hfin := finite_convergence_of_satisfiesCondition2 (isClosed_halfspace_le c M)
    (isClosed_polyhedron_le a b) hcond zero_lt_one hd hx
  have hinf0 : Metric.infDist (x 0) B = ‖x 1 - x 0‖ := by
    have h1 := (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 (hx.2 0).1).2
    rw [dist_comm, dist_eq_norm] at h1
    exact h1.symm
  dsimp only at hfin
  simp only [sub_zero, mul_one, zero_mul] at hfin
  rw [← hinf0] at hfin
  refine ⟨hfin, fun h0 ↦ ?_⟩
  have hα : α ∈ Set.Ioo 0 1 := polyhedralAlpha_mem_Ioo a hc
  have hq0 : 0 < 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
  have hq1 : 1 - α ^ 2 < 1 := by nlinarith [hα.1, hα.2]
  have hinf0_pos : 0 < Metric.infDist (x 0) B :=
    hd.trans_le (by
      rw [setDist_symm]
      exact setDist_le_infDist_left (A := B) (B := A) hx.1 ⟨x 1, (hx.2 0).1.1⟩)
  have h1 : (1 - α ^ 2) * Metric.infDist (x 0) B < setDist A B := by
    have hmul := mul_lt_mul_of_pos_left h0 hq0
    rwa [mul_div_cancel₀ _ hq0.ne'] at hmul
  have h2 : 1 - α ^ 2 < setDist A B / Metric.infDist (x 0) B :=
    (lt_div_iff₀ hinf0_pos).2 h1
  have hlog : Real.log (1 - α ^ 2) < Real.log (setDist A B / Metric.infDist (x 0) B) :=
    Real.log_lt_log hq0 h2
  have hdiv : Real.log (setDist A B / Metric.infDist (x 0) B) / Real.log (1 - α ^ 2) < 1 :=
    (div_lt_one_of_neg (Real.log_neg hq0 hq1)).2 hlog
  have hN0 : ⌊Real.log (setDist A B / Metric.infDist (x 0) B) / Real.log (1 - α ^ 2)⌋₊ = 0 :=
    Nat.floor_eq_zero.2 hdiv
  rw [hN0] at hfin
  exact ⟨hfin.1, fun k hk ↦ hfin.2 k (by omega)⟩

end Proposition17AndCorollary18

/-! ### Remark 19 and Linear Programming Shifted-Projection Optimality -/

section Remark19AndLP

/-- **Remark 19(i): Minimum distance after shifting a convex set along the gap vector**
(`APM_Hv9.tex:906`): for closed convex subsets `A, B` of a real Hilbert space `X`,
if `a ∈ A`, `b ∈ B`, `‖a - b‖ = setDist A B`, `0 < setDist A B`, and `v = lam • (b - a)` with
`0 < lam`, then `a - v ∈ (fun u ↦ u - v) '' A` and
`‖(a - v) - b‖ = setDist ((fun u ↦ u - v) '' A) B` (`= setDist A B + ‖v‖`). -/
theorem shift_setDist_eq_add_norm
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {A B : Set X} (_hA : IsClosed A) (hA_conv : Convex ℝ A)
    (_hB : IsClosed B) (hB_conv : Convex ℝ B)
    {a b : X} (ha : a ∈ A) (hb : b ∈ B) (hab : ‖a - b‖ = setDist A B)
    (_hd : 0 < setDist A B) {lam : ℝ} (hlam : 0 < lam) :
    let v : X := lam • (b - a)
    let Av : Set X := (fun u ↦ u - v) '' A
    a - v ∈ Av ∧
      ‖(a - v) - b‖ = setDist Av B ∧
      setDist Av B = setDist A B + ‖v‖ := by
  intro v Av
  have ha_v : a - v ∈ Av := ⟨a, ha, rfl⟩
  have hAv_conv : Convex ℝ Av := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ s t hs ht hst
    refine ⟨s • u₁ + t • u₂, hA_conv hu₁ hu₂ hs ht hst, ?_⟩
    calc s • u₁ + t • u₂ - v = s • u₁ + t • u₂ - (s + t) • v := by rw [hst, one_smul]
      _ = s • (u₁ - v) + t • (u₂ - v) := by rw [add_smul, smul_sub, smul_sub]; abel
  obtain ⟨hbA, haB⟩ := (norm_sub_eq_setDist_iff_mem_proximalNormalCone hA_conv hB_conv ha hb).1 hab
  have hbAv : b - (a - v) ∈ proximalNormalCone Av (a - v) := by
    have hrew : b - (a - v) = (1 + lam) • (b - a) := by
      dsimp [v]
      rw [add_smul, one_smul]
      abel
    have hconeA := smul_mem_proximalNormalCone hbA (show 0 ≤ 1 + lam by positivity)
    rw [← hrew] at hconeA
    rw [proximalNormalCone_eq_convexNormalCone_of_convex hA_conv] at hconeA
    rw [proximalNormalCone_eq_convexNormalCone_of_convex hAv_conv]
    refine ⟨ha_v, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hsub : (u - v) - (a - v) = u - a := by abel
    rw [hsub]
    exact hconeA.2 u hu
  have haBv : (a - v) - b ∈ proximalNormalCone B b := by
    have hrew : (a - v) - b = (1 + lam) • (a - b) := by
      dsimp [v]
      rw [add_smul, one_smul, ← neg_sub a b, smul_neg]
      abel
    rw [hrew]
    exact smul_mem_proximalNormalCone haB (show 0 ≤ 1 + lam by positivity)
  have heq_sd : ‖(a - v) - b‖ = setDist Av B :=
    (norm_sub_eq_setDist_iff_mem_proximalNormalCone hAv_conv hB_conv ha_v hb).2 ⟨hbAv, haBv⟩
  have hnorm_add : ‖(a - v) - b‖ = setDist A B + ‖v‖ := by
    have hrew : (a - v) - b = (1 + lam) • (a - b) := by
      dsimp [v]
      rw [add_smul, one_smul, ← neg_sub a b, smul_neg]
      abel
    calc ‖(a - v) - b‖ = ‖(1 + lam) • (a - b)‖ := by rw [hrew]
      _ = (1 + lam) * ‖a - b‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ = ‖a - b‖ + lam * ‖b - a‖ := by rw [norm_sub_rev b a]; ring
      _ = setDist A B + ‖v‖ := by
          dsimp [v]
          rw [hab, norm_smul, Real.norm_of_nonneg hlam.le]
  exact ⟨ha_v, heq_sd, heq_sd.symm.trans hnorm_add⟩

/-- **Remark 19(ii): One-step convergence after shifting the closed halfspace**
(`APM_Hv9.tex:907-913`, with repaired active-cone constant `α = polyhedralAlpha a c`): for
`A = {x | ⟪c, x⟫_ℝ ≤ M}` (`c ≠ 0`) and disjoint polyhedron `B = {x | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}`
with `a₀ ∈ A`, `b₀ ∈ B`, `‖a₀ - b₀‖ = setDist A B > 0`, and `x₀ ∈ A`, shifting `A` by
`v = μ • c` with `0 < μ` and `((1 - α²) d(x₀, B) - d(A, B)) / (α² ‖c‖) < μ` ensures one-step
convergence of alternating projections for `(A - v, B)` starting from `x₀ - v`. -/
theorem polyhedral_shift_one_step_convergence {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0) (M : ℝ)
    (hdisj : ({x | inner ℝ c x ≤ M} ∩ {x | ∀ i, inner ℝ (a i) x ≤ b i}) = ∅)
    {a₀ b₀ : EuclideanSpace ℝ (Fin n)}
    (ha₀ : a₀ ∈ {x | inner ℝ c x ≤ M}) (hb₀ : b₀ ∈ {x | ∀ i, inner ℝ (a i) x ≤ b i})
    (ha₀b₀ : ‖a₀ - b₀‖ = setDist {x | inner ℝ c x ≤ M} {x | ∀ i, inner ℝ (a i) x ≤ b i})
    (hd : 0 < setDist {x | inner ℝ c x ≤ M} {x | ∀ i, inner ℝ (a i) x ≤ b i})
    {x₀ : EuclideanSpace ℝ (Fin n)} (_hx₀ : x₀ ∈ {x | inner ℝ c x ≤ M})
    {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ : ((1 - (polyhedralAlpha a c) ^ 2) *
        Metric.infDist x₀ {x | ∀ i, inner ℝ (a i) x ≤ b i} -
        setDist {x | inner ℝ c x ≤ M} {x | ∀ i, inner ℝ (a i) x ≤ b i}) /
      ((polyhedralAlpha a c) ^ 2 * ‖c‖) < μ)
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : IsAlternatingProjSeq ((fun u ↦ u - μ • c) '' {x | inner ℝ c x ≤ M})
      {x | ∀ i, inner ℝ (a i) x ≤ b i} x)
    (hx0_eq : x 0 = x₀ - μ • c) :
    let Av : Set (EuclideanSpace ℝ (Fin n)) := (fun u ↦ u - μ • c) '' {x | inner ℝ c x ≤ M}
    let B : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, inner ℝ (a i) x ≤ b i}
    Metric.infDist (x 1) Av = setDist Av B ∧ ∀ k ≥ 1, ‖x (k + 1) - x k‖ = setDist Av B := by
  intro Av B
  let A : Set (EuclideanSpace ℝ (Fin n)) := {x | inner ℝ c x ≤ M}
  set α : ℝ := polyhedralAlpha a c
  have hα : α ∈ Set.Ioo 0 1 := polyhedralAlpha_mem_Ioo a hc
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hb₀a₀ : b₀ - a₀ ∈ proximalNormalCone A a₀ :=
    ((norm_sub_eq_setDist_iff_mem_proximalNormalCone (convex_halfspace_le c M)
      (convex_polyhedron_le a b) ha₀ hb₀).1 ha₀b₀).1
  obtain ⟨t, ht_nn, ht_eq⟩ := proximalNormalCone_halfspace_subset_rayCone hc M ha₀ hb₀a₀
  have ht_pos : 0 < t := by
    refine lt_of_le_of_ne ht_nn fun ht0 ↦ ?_
    have hnorm0 : ‖a₀ - b₀‖ = 0 := by
      rw [norm_sub_rev, ht_eq, ← ht0, zero_smul, norm_zero]
    linarith
  have hv_eq : μ • c = (μ * t⁻¹) • (b₀ - a₀) := by
    rw [ht_eq, smul_smul, mul_assoc, inv_mul_cancel₀ ht_pos.ne', mul_one]
  obtain ⟨_, _, hsd_eq⟩ := shift_setDist_eq_add_norm (isClosed_halfspace_le c M)
    (convex_halfspace_le c M) (isClosed_polyhedron_le a b) (convex_polyhedron_le a b)
    ha₀ hb₀ ha₀b₀ hd (mul_pos hμ_pos (inv_pos.2 ht_pos))
  rw [← hv_eq] at hsd_eq
  have hAv_eq : Av = {w | inner ℝ c w ≤ M - μ * ‖c‖ ^ 2} := by
    ext w
    simp only [Av, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨u, hu, hwu⟩ ↦ ?_, fun hw ↦ ?_⟩
    · have hu_eq : u = w + μ • c := by rw [← hwu]; abel
      rw [hu_eq, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hu
      linarith
    · refine ⟨w + μ • c, ?_, add_sub_cancel_right w (μ • c)⟩
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      linarith
  have hAv_sub : Av ⊆ A := by
    rw [hAv_eq]
    intro w hw
    rw [Set.mem_ofPred_eq] at hw ⊢
    nlinarith [sq_pos_of_pos hc_pos]
  have hAvB_disj : ({w | inner ℝ c w ≤ M - μ * ‖c‖ ^ 2} ∩ B) = ∅ := by
    rw [← hAv_eq]
    exact Set.eq_empty_of_subset_empty (hdisj ▸ Set.inter_subset_inter_left B hAv_sub)
  have hAvB_pos : 0 < setDist {w | inner ℝ c w ≤ M - μ * ‖c‖ ^ 2} B := by
    rw [← hAv_eq, hsd_eq]
    have hnn : 0 ≤ ‖μ • c‖ := norm_nonneg _
    linarith
  have hx_eq : IsAlternatingProjSeq {w | inner ℝ c w ≤ M - μ * ‖c‖ ^ 2} B x := by
    rwa [← hAv_eq]
  have hq0 : 0 < 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
  have hα2c : 0 < α ^ 2 * ‖c‖ := mul_pos (sq_pos_of_pos hα.1) hc_pos
  have hinf_x0 : Metric.infDist (x 0) B ≤ Metric.infDist x₀ B + μ * ‖c‖ := by
    rw [hx0_eq]
    calc Metric.infDist (x₀ - μ • c) B
        ≤ Metric.infDist x₀ B + dist (x₀ - μ • c) x₀ := Metric.infDist_le_infDist_add_dist
      _ = Metric.infDist x₀ B + μ * ‖c‖ := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg hμ_pos.le]
  have hstrict : Metric.infDist (x 0) B <
      setDist {w | inner ℝ c w ≤ M - μ * ‖c‖ ^ 2} B / (1 - α ^ 2) := by
    have hmul := (div_lt_iff₀ hα2c).1 hμ
    have hnorm_v : ‖μ • c‖ = μ * ‖c‖ := by
      rw [norm_smul, Real.norm_of_nonneg hμ_pos.le]
    have hrew : setDist {w | inner ℝ c w ≤ M - μ * ‖c‖ ^ 2} B = setDist A B + μ * ‖c‖ := by
      rw [← hAv_eq, hsd_eq, hnorm_v]
    rw [hrew, lt_div_iff₀ hq0]
    nlinarith
  have hcor := (polyhedral_halfspace_finite_convergence a b hc (M - μ * ‖c‖ ^ 2)
    hAvB_disj hAvB_pos hx_eq).2 hstrict
  rwa [← hAv_eq] at hcor

private lemma exists_min_polyhedron :
    ∀ (m : ℕ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
      (a : Fin m → H) (b : Fin m → ℝ) (c : H),
      {x : H | ∀ i, inner ℝ (a i) x ≤ b i}.Nonempty →
      BddBelow ((fun x ↦ inner ℝ c x) '' {x : H | ∀ i, inner ℝ (a i) x ≤ b i}) →
      ∃ x₀ ∈ {x : H | ∀ i, inner ℝ (a i) x ≤ b i},
        ∀ y ∈ {x : H | ∀ i, inner ℝ (a i) x ≤ b i}, inner ℝ c x₀ ≤ inner ℝ c y
  | 0, H, _, _, _, a, b, c, _, hbdd => by
    obtain ⟨L, hL⟩ := hbdd
    have hc0 : c = 0 := by
      by_contra hc
      have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
      set t : ℝ := (|L| + 1) / ‖c‖ ^ 2
      have hmem : inner ℝ c ((-t) • c) ∈
          (fun x ↦ inner ℝ c x) '' {x : H | ∀ i : Fin 0, inner ℝ (a i) x ≤ b i} :=
        ⟨(-t) • c, fun i ↦ Fin.elim0 i, rfl⟩
      have hge := hL hmem
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hge
      have hmul : (-t) * ‖c‖ ^ 2 = -(|L| + 1) := by
        dsimp [t]
        field_simp [hc_pos.ne']
      linarith [neg_abs_le L]
    exact ⟨0, fun i ↦ Fin.elim0 i, fun y _ ↦ by simp [hc0]⟩
  | m + 1, H, _, _, _, a, b, c, hne, hbdd => by
    let B : Set H := {x : H | ∀ i : Fin (m + 1), inner ℝ (a i) x ≤ b i}
    by_cases ha0 : a 0 = 0
    · obtain ⟨x₁, hx₁⟩ := hne
      have hb0 : 0 ≤ b 0 := by simpa [ha0] using hx₁ 0
      have hBeq : B = {x : H | ∀ i : Fin m, inner ℝ (a i.succ) x ≤ b i.succ} := by
        ext x
        refine ⟨fun hx i ↦ hx i.succ, fun hx i ↦ ?_⟩
        refine Fin.cases ?_ (fun j ↦ hx j) i
        simpa [ha0] using hb0
      change BddBelow ((fun x ↦ inner ℝ c x) '' B) at hbdd
      change ∃ x₀ ∈ B, ∀ y ∈ B, inner ℝ c x₀ ≤ inner ℝ c y
      rw [hBeq] at hbdd ⊢
      exact exists_min_polyhedron m (fun i ↦ a i.succ) (fun i ↦ b i.succ) c
        ⟨x₁, fun i ↦ hx₁ i.succ⟩ hbdd
    · have ha0_pos : 0 < ‖a 0‖ := norm_pos_iff.2 ha0
      let L₀ : Submodule ℝ H := Submodule.span ℝ {a 0}
      let H₀ := L₀ᗮ
      let p₀ : H := (b 0 / ‖a 0‖ ^ 2) • a 0
      have hp₀ : inner ℝ (a 0) p₀ = b 0 := by
        dsimp [p₀]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [ha0_pos.ne']
      let a' : Fin m → H₀ := fun i ↦
        (InnerProductSpace.toDual ℝ H₀).symm ((innerSL ℝ (a i.succ)).comp H₀.subtypeL)
      let b' : Fin m → ℝ := fun i ↦ b i.succ - inner ℝ (a i.succ) p₀
      let c' : H₀ :=
        (InnerProductSpace.toDual ℝ H₀).symm ((innerSL ℝ c).comp H₀.subtypeL)
      have ha'_apply : ∀ (i : Fin m) (u : H₀), inner ℝ (a' i) u = inner ℝ (a i.succ) (u : H) := by
        intro i u
        have h1 : (InnerProductSpace.toDual ℝ H₀) (a' i) u =
            ((innerSL ℝ (a i.succ)).comp H₀.subtypeL) u := by simp [a']
        simpa [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply] using h1
      have hc'_apply : ∀ u : H₀, inner ℝ c' u = inner ℝ c (u : H) := by
        intro u
        have h1 : (InnerProductSpace.toDual ℝ H₀) c' u =
            ((innerSL ℝ c).comp H₀.subtypeL) u := by simp [c']
        simpa [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply] using h1
      let B₀ : Set H₀ := {u : H₀ | ∀ i : Fin m, inner ℝ (a' i) u ≤ b' i}
      have h_slice : ∀ z ∈ B, inner ℝ (a 0) z = b 0 →
          ∃ u ∈ B₀, p₀ + (u : H) = z := by
        intro z hz hz0
        have horth : z - p₀ ∈ H₀ := by
          rw [Submodule.mem_orthogonal]
          intro w hw
          rcases Submodule.mem_span_singleton.1 hw with ⟨r, rfl⟩
          rw [real_inner_smul_left, inner_sub_right, hz0, hp₀, sub_self, mul_zero]
        let u : H₀ := ⟨z - p₀, horth⟩
        refine ⟨u, fun i ↦ ?_, add_sub_cancel p₀ z⟩
        rw [ha'_apply]
        dsimp [u, b']
        rw [inner_sub_right]
        linarith [hz i.succ]
      have h_lift : ∀ u ∈ B₀, p₀ + (u : H) ∈ B := by
        intro u hu i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · have hu0 : inner ℝ (a 0) (u : H) = 0 :=
            Submodule.inner_right_of_mem_orthogonal
              (Submodule.subset_span (Set.mem_singleton _)) u.2
          rw [inner_add_right, hp₀, hu0, add_zero]
        · have hj := hu j
          rw [ha'_apply] at hj
          dsimp [b'] at hj
          rw [inner_add_right]
          linarith
      have finish_via_slice :
          (∀ y ∈ B, ∃ z ∈ B, inner ℝ (a 0) z = b 0 ∧ inner ℝ c z ≤ inner ℝ c y) →
          ∃ x₀ ∈ B, ∀ y ∈ B, inner ℝ c x₀ ≤ inner ℝ c y := by
        intro hdom
        obtain ⟨y₀, hy₀⟩ := hne
        obtain ⟨z₀, hz₀B, hz₀_eq, _⟩ := hdom y₀ hy₀
        obtain ⟨u₀_init, hu₀_init, _⟩ := h_slice z₀ hz₀B hz₀_eq
        obtain ⟨L, hL⟩ := hbdd
        have hbdd₀ : BddBelow ((fun u ↦ inner ℝ c' u) '' B₀) := by
          refine ⟨L - inner ℝ c p₀, ?_⟩
          rintro _ ⟨u, hu, rfl⟩
          have hmem : inner ℝ c (p₀ + (u : H)) ∈ (fun x ↦ inner ℝ c x) '' B :=
            ⟨p₀ + (u : H), h_lift u hu, rfl⟩
          have h1 := hL hmem
          rw [inner_add_right, ← hc'_apply] at h1
          linarith
        obtain ⟨uStar, huStar, huStar_min⟩ :=
          exists_min_polyhedron m a' b' c' ⟨u₀_init, hu₀_init⟩ hbdd₀
        refine ⟨p₀ + (uStar : H), h_lift uStar huStar, fun y hy ↦ ?_⟩
        obtain ⟨z, hzB, hz_eq, hcz⟩ := hdom y hy
        obtain ⟨u, huB₀, rfl⟩ := h_slice z hzB hz_eq
        have hmin_u := huStar_min u huB₀
        rw [hc'_apply, hc'_apply] at hmin_u
        rw [inner_add_right] at hcz ⊢
        linarith
      let B' : Set H := {x : H | ∀ i : Fin m, inner ℝ (a i.succ) x ≤ b i.succ}
      have hBsub : B ⊆ B' := fun x hx i ↦ hx i.succ
      by_cases hbdd' : BddBelow ((fun x ↦ inner ℝ c x) '' B')
      · obtain ⟨y₀, hy₀⟩ := hne
        obtain ⟨xStar, hxStar, hxStar_min⟩ :=
          exists_min_polyhedron m (fun i ↦ a i.succ) (fun i ↦ b i.succ) c ⟨y₀, hBsub hy₀⟩ hbdd'
        by_cases hxStar0 : inner ℝ (a 0) xStar ≤ b 0
        · have hxStarB : xStar ∈ B := fun i ↦ Fin.cases hxStar0 (fun j ↦ hxStar j) i
          exact ⟨xStar, hxStarB, fun y hy ↦ hxStar_min y (hBsub hy)⟩
        · push Not at hxStar0
          refine finish_via_slice fun y hy ↦ ?_
          have hy0 : inner ℝ (a 0) y ≤ b 0 := hy 0
          have hden : 0 < inner ℝ (a 0) xStar - inner ℝ (a 0) y := by linarith
          set θ : ℝ := (b 0 - inner ℝ (a 0) y) / (inner ℝ (a 0) xStar - inner ℝ (a 0) y)
          have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden.le
          have hθ1 : θ ≤ 1 := (div_le_one hden).2 (by linarith)
          let z : H := (1 - θ) • y + θ • xStar
          have hz_a0 : inner ℝ (a 0) z = b 0 := by
            dsimp [z]
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
            have hmul : θ * (inner ℝ (a 0) xStar - inner ℝ (a 0) y) = b 0 - inner ℝ (a 0) y := by
              dsimp [θ]
              field_simp [hden.ne']
            linarith
          have hzB' : z ∈ B' := fun i ↦ by
            dsimp [z]
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
            nlinarith [hy i.succ, hxStar i]
          have hzB : z ∈ B := fun i ↦ Fin.cases hz_a0.le (fun j ↦ hzB' j) i
          have hcz : inner ℝ c z ≤ inner ℝ c y := by
            dsimp [z]
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
            nlinarith [hxStar_min y (hBsub hy)]
          exact ⟨z, hzB, hz_a0, hcz⟩
      · let K' : PointedCone ℝ H := PointedCone.hull ℝ (Set.range fun i : Fin m ↦ a i.succ)
        have hK'FG : Submodule.FG K' := Submodule.fg_span (Set.finite_range _)
        have hnotK' : (-c) ∉ K' := by
          intro hmem
          obtain ⟨coeff, hcoeff⟩ :=
            (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hmem
          apply hbdd'
          refine ⟨-(∑ i : Fin m, (coeff i : ℝ) * b i.succ), ?_⟩
          rintro _ ⟨y, hy, rfl⟩
          have hsum : ∑ i : Fin m, (coeff i : ℝ) * inner ℝ (a i.succ) y ≤
              ∑ i : Fin m, (coeff i : ℝ) * b i.succ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hy i) (coeff i).2
          have hinner : -inner ℝ c y = ∑ i : Fin m, (coeff i : ℝ) * inner ℝ (a i.succ) y := by
            rw [← inner_neg_left, ← hcoeff, sum_inner]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change inner ℝ ((coeff i : ℝ) • a i.succ) y = _
            rw [real_inner_smul_left]
          linarith
        have hex_z : ∃ z : H, (∀ i : Fin m, 0 ≤ inner ℝ z (a i.succ)) ∧ inner ℝ z (-c) < 0 := by
          by_contra hall
          push Not at hall
          apply hnotK'
          rw [← Submodule.FG.cone_dual_dual_flip_id hK'FG]
          intro φ hφ
          let z : H := (InnerProductSpace.toDual ℝ H).symm φ.toContinuousLinearMap
          have hφ_eq : ∀ u : H, φ u = inner ℝ z u := fun u ↦ by
            have h1 : (InnerProductSpace.toDual ℝ H) z u = φ.toContinuousLinearMap u := by simp [z]
            simpa [InnerProductSpace.toDual_apply_apply] using h1.symm
          rw [LinearMap.id_apply, hφ_eq]
          refine hall z fun i ↦ ?_
          rw [← hφ_eq]
          exact hφ (PointedCone.subset_hull ⟨i, rfl⟩)
        obtain ⟨z, hz_ge, hz_neg⟩ := hex_z
        let d : H := -z
        have hd_succ : ∀ i : Fin m, inner ℝ (a i.succ) d ≤ 0 := fun i ↦ by
          dsimp [d]
          rw [inner_neg_right, real_inner_comm]
          linarith [hz_ge i]
        have hdc : inner ℝ c d < 0 := by
          dsimp [d]
          rw [inner_neg_right, real_inner_comm]
          rw [inner_neg_right] at hz_neg
          linarith
        have hda0 : 0 < inner ℝ (a 0) d := by
          by_contra hle
          push Not at hle
          obtain ⟨y₀, hy₀⟩ := hne
          obtain ⟨L, hL⟩ := hbdd
          set t : ℝ := max 1 ((inner ℝ c y₀ - L + 1) / (-inner ℝ c d))
          have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have hytB : y₀ + t • d ∈ B := fun i ↦ by
            rw [inner_add_right, real_inner_smul_right]
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · nlinarith [hy₀ 0]
            · nlinarith [hy₀ j.succ, hd_succ j]
          have h1 := hL ⟨y₀ + t • d, hytB, rfl⟩
          dsimp only at h1
          rw [inner_add_right, real_inner_smul_right] at h1
          have h2 : inner ℝ c y₀ - L + 1 ≤ t * (-inner ℝ c d) :=
            (div_le_iff₀ (by linarith)).1 (le_max_right _ _)
          linarith [h1, h2]
        refine finish_via_slice fun y hy ↦ ?_
        set t : ℝ := (b 0 - inner ℝ (a 0) y) / inner ℝ (a 0) d
        have ht : 0 ≤ t := div_nonneg (by linarith [hy 0]) hda0.le
        let z' : H := y + t • d
        have hz'_a0 : inner ℝ (a 0) z' = b 0 := by
          dsimp [z', t]
          rw [inner_add_right, real_inner_smul_right]
          have hmul : (b 0 - inner ℝ (a 0) y) / inner ℝ (a 0) d * inner ℝ (a 0) d =
              b 0 - inner ℝ (a 0) y := div_mul_cancel₀ _ hda0.ne'
          linarith
        have hz'B : z' ∈ B := fun i ↦ by
          refine Fin.cases hz'_a0.le (fun j ↦ ?_) i
          dsimp [z']
          rw [inner_add_right, real_inner_smul_right]
          nlinarith [hy j.succ, hd_succ j]
        have hcz' : inner ℝ c z' ≤ inner ℝ c y := by
          dsimp [z']
          rw [inner_add_right, real_inner_smul_right]
          nlinarith
        exact ⟨z', hz'B, hz'_a0, hcz'⟩

private lemma exists_setDist_attained_polyhedron_halfspace {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0) (M : ℝ)
    (hM : ∀ x ∈ {x | ∀ i, inner ℝ (a i) x ≤ b i}, M < inner ℝ c x)
    (hd : 0 < setDist {x | inner ℝ c x ≤ M} {x | ∀ i, inner ℝ (a i) x ≤ b i}) :
    ∃ a₀ ∈ {x | inner ℝ c x ≤ M}, ∃ b₀ ∈ {x | ∀ i, inner ℝ (a i) x ≤ b i},
      ‖a₀ - b₀‖ = setDist {x | inner ℝ c x ≤ M} {x | ∀ i, inner ℝ (a i) x ≤ b i} := by
  let E := EuclideanSpace ℝ (Fin n)
  let A : Set E := {x | inner ℝ c x ≤ M}
  let B : Set E := {x | ∀ i, inner ℝ (a i) x ≤ b i}
  obtain ⟨hAne, hBne⟩ := nonempty_of_setDist_pos hd
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
  set μStar : ℝ := M + setDist A B * ‖c‖
  have hlower : ∀ y ∈ B, μStar ≤ inner ℝ c y := by
    intro y hy
    have hle := setDist_le_infDist_left (A := A) (B := B) hy hAne
    rw [infDist_halfspace_eq_of_le hc M (hM y hy).le] at hle
    have hmul := (le_div_iff₀ hc_pos).1 hle
    dsimp [μStar]
    linarith
  obtain ⟨b₀, hb₀, hb₀_min⟩ := exists_min_polyhedron m a b c hBne
    ⟨μStar, by rintro _ ⟨y, hy, rfl⟩; exact hlower y hy⟩
  have hb₀_le : inner ℝ c b₀ ≤ μStar := by
    have hsd_ge : (inner ℝ c b₀ - M) / ‖c‖ ≤ setDist A B := by
      rw [setDist_def]
      refine le_csInf ?_ ?_
      · obtain ⟨x₀, hx₀⟩ := hAne
        exact ⟨‖x₀ - b₀‖, x₀, hx₀, b₀, hb₀, rfl⟩
      · rintro _ ⟨x, hxA, y, hyB, rfl⟩
        have hy_ge : inner ℝ c b₀ ≤ inner ℝ c y := hb₀_min y hyB
        have hx_le : inner ℝ c x ≤ M := hxA
        have hdiff : inner ℝ c b₀ - M ≤ inner ℝ c (y - x) := by
          rw [inner_sub_right]
          linarith
        have hcs : inner ℝ c (y - x) ≤ ‖c‖ * ‖x - y‖ := by
          rw [norm_sub_rev]
          exact real_inner_le_norm c (y - x)
        rw [dist_eq_norm]
        exact (div_le_iff₀ hc_pos).2 (by nlinarith)
    have hmul := (div_le_iff₀ hc_pos).1 hsd_ge
    dsimp [μStar]
    linarith
  have hb₀_eq : inner ℝ c b₀ = μStar := le_antisymm hb₀_le (hlower b₀ hb₀)
  let a₀ : E := b₀ - (setDist A B / ‖c‖) • c
  have ha₀ : a₀ ∈ A := by
    rw [Set.mem_ofPred_eq]
    dsimp [a₀, μStar] at hb₀_eq ⊢
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hb₀_eq]
    have hmul : setDist A B / ‖c‖ * ‖c‖ ^ 2 = setDist A B * ‖c‖ := by
      field_simp [hc_pos.ne']
    linarith
  refine ⟨a₀, ha₀, b₀, hb₀, ?_⟩
  dsimp [a₀]
  rw [sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg (div_nonneg hd.le hc_pos.le), div_mul_cancel₀ _ hc_pos.ne']

/-- **Linear programming one-step shifted-projection optimality theorem** (`APM_Hv9.tex:915-923`,
with repaired active-cone constant `α = polyhedralAlpha a c`): for a bounded linear program
`min_{x : ∀ i, ⟪a i, x⟫_ℝ ≤ b i} ⟪c, x⟫_ℝ` (`c ≠ 0`) with strict lower bound `M`
(`∀ x ∈ B, M < ⟪c, x⟫_ℝ`), `0 < d(A, B)` where `A = {x | ⟪c, x⟫_ℝ ≤ M}`, any initial point
`x₀ ∈ A`, and any shift parameter `μ > ((1 - α²) / (α² ‖c‖)) d(x₀, B)`, every nearest-point
projection `x₁ ∈ P_B(x₀ - μ • c)` is an optimal solution of the linear program. -/
theorem lp_one_step_projection_optimal {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0) (M : ℝ)
    (hM : ∀ x ∈ {x | ∀ i, inner ℝ (a i) x ≤ b i}, M < inner ℝ c x)
    (hd : 0 < setDist {x | inner ℝ c x ≤ M} {x | ∀ i, inner ℝ (a i) x ≤ b i})
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : inner ℝ c x₀ ≤ M)
    {μ : ℝ} (hμ : ((1 - (polyhedralAlpha a c) ^ 2) / ((polyhedralAlpha a c) ^ 2 * ‖c‖)) *
      Metric.infDist x₀ {x | ∀ i, inner ℝ (a i) x ≤ b i} < μ)
    {x₁ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ VariationalAnalysis.nearestPts {x | ∀ i, inner ℝ (a i) x ≤ b i} (x₀ - μ • c)) :
    x₁ ∈ {x | ∀ i, inner ℝ (a i) x ≤ b i} ∧
    ∀ y ∈ {x | ∀ i, inner ℝ (a i) x ≤ b i}, inner ℝ c x₁ ≤ inner ℝ c y := by
  let E := EuclideanSpace ℝ (Fin n)
  let A : Set E := {x | inner ℝ c x ≤ M}
  let B : Set E := {x | ∀ i, inner ℝ (a i) x ≤ b i}
  set α : ℝ := polyhedralAlpha a c
  have hα : α ∈ Set.Ioo 0 1 := polyhedralAlpha_mem_Ioo a hc
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hq0 : 0 < 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
  have hα2c : 0 < α ^ 2 * ‖c‖ := mul_pos (sq_pos_of_pos hα.1) hc_pos
  have hμ_pos : 0 < μ := by
    have hnn : 0 ≤ ((1 - α ^ 2) / (α ^ 2 * ‖c‖)) * Metric.infDist x₀ B :=
      mul_nonneg (div_nonneg hq0.le hα2c.le) Metric.infDist_nonneg
    exact hnn.trans_lt hμ
  have hμ_rem19 : ((1 - α ^ 2) * Metric.infDist x₀ B - setDist A B) / (α ^ 2 * ‖c‖) < μ := by
    have hlt : ((1 - α ^ 2) * Metric.infDist x₀ B - setDist A B) / (α ^ 2 * ‖c‖) <
        ((1 - α ^ 2) / (α ^ 2 * ‖c‖)) * Metric.infDist x₀ B := by
      rw [← mul_div_right_comm]
      exact div_lt_div_of_pos_right (by linarith) hα2c
    exact hlt.trans hμ
  have hdisj : (A ∩ B) = ∅ := by
    ext y
    simp only [A, B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hyA hyB
    linarith [hM y hyB]
  obtain ⟨a₀, ha₀, b₀, hb₀, ha₀b₀⟩ := exists_setDist_attained_polyhedron_halfspace a b hc M hM hd
  let Av : Set E := (fun u ↦ u - μ • c) '' A
  have hAv_eq : Av = {w | inner ℝ c w ≤ M - μ * ‖c‖ ^ 2} := by
    ext w
    simp only [Av, A, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨u, hu, hwu⟩ ↦ ?_, fun hw ↦ ?_⟩
    · have hu_eq : u = w + μ • c := by rw [← hwu]; abel
      rw [hu_eq, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hu
      rw [Set.mem_ofPred_eq]
      linarith
    · refine ⟨w + μ • c, ?_, add_sub_cancel_right w (μ • c)⟩
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [Set.mem_ofPred_eq] at hw
      linarith
  have hAv_closed : IsClosed Av := by
    rw [hAv_eq]
    exact isClosed_halfspace_le c (M - μ * ‖c‖ ^ 2)
  have hAv_ne : Av.Nonempty := ⟨x₀ - μ • c, x₀, hx₀, rfl⟩
  have hB_closed : IsClosed B := isClosed_polyhedron_le a b
  have hB_ne : B.Nonempty := ⟨b₀, hb₀⟩
  let step : E × E → E × E := fun p ↦
    let u := Classical.choose
      (VariationalAnalysis.nonempty_nearestPts_of_isClosed hAv_ne hAv_closed p.2)
    let v := Classical.choose
      (VariationalAnalysis.nonempty_nearestPts_of_isClosed hB_ne hB_closed u)
    (u, v)
  let seq : ℕ → E × E := Nat.rec (x₀ - μ • c, x₁) (fun _ p ↦ step p)
  let x : ℕ → E := fun k ↦ if Even k then (seq (k / 2)).1 else (seq (k / 2)).2
  have hx_alt : IsAlternatingProjSeq Av B x := by
    refine ⟨?_, fun k ↦ ⟨?_, ?_⟩⟩
    · exact ⟨x₀, hx₀, rfl⟩
    · have heven : Even (2 * k) := even_two_mul k
      have hodd : ¬ Even (2 * k + 1) := by
        rw [Nat.not_even_iff_odd]
        exact odd_two_mul_add_one k
      have hk1 : (2 * k) / 2 = k := Nat.mul_div_right k zero_lt_two
      have hk2 : (2 * k + 1) / 2 = k := by omega
      simp only [x, heven, hodd, ↓reduceIte, hk1, hk2]
      induction k with
      | zero => exact hx₁
      | succ k _ =>
        exact Classical.choose_spec
          (VariationalAnalysis.nonempty_nearestPts_of_isClosed hB_ne hB_closed _)
    · have hodd : ¬ Even (2 * k + 1) := by
        rw [Nat.not_even_iff_odd]
        exact odd_two_mul_add_one k
      have heven : Even (2 * k + 2) := ⟨k + 1, by ring⟩
      have hk1 : (2 * k + 1) / 2 = k := by omega
      have hk2 : (2 * k + 2) / 2 = k + 1 := by omega
      simp only [x, hodd, heven, ↓reduceIte, hk1, hk2, seq]
      exact Classical.choose_spec
        (VariationalAnalysis.nonempty_nearestPts_of_isClosed hAv_ne hAv_closed _)
  have hx0_eq : x 0 = x₀ - μ • c := by simp [x, seq]
  have hx1_eq : x 1 = x₁ := by simp [x, seq]
  have h1step := (polyhedral_shift_one_step_convergence a b hc M hdisj ha₀ hb₀ ha₀b₀ hd hx₀
    hμ_pos hμ_rem19 hx_alt hx0_eq).1
  rw [hx1_eq] at h1step
  have hv_eq : μ • c = (μ * (setDist A B / ‖c‖)⁻¹) • (b₀ - a₀) := by
    have hb₀a₀ : b₀ - a₀ = (setDist A B / ‖c‖) • c := by
      have ha₀_def : a₀ = b₀ - (setDist A B / ‖c‖) • c := by
        have hb₀a₀_cone : b₀ - a₀ ∈ proximalNormalCone A a₀ :=
          ((norm_sub_eq_setDist_iff_mem_proximalNormalCone (convex_halfspace_le c M)
            (convex_polyhedron_le a b) ha₀ hb₀).1 ha₀b₀).1
        obtain ⟨t, ht_nn, ht_eq⟩ := proximalNormalCone_halfspace_subset_rayCone hc M ha₀ hb₀a₀_cone
        have hnorm_t : ‖b₀ - a₀‖ = t * ‖c‖ := by
          rw [ht_eq, norm_smul, Real.norm_of_nonneg ht_nn]
        rw [norm_sub_rev, ha₀b₀] at hnorm_t
        have ht_val : t = setDist A B / ‖c‖ := (eq_div_iff hc_pos.ne').2 hnorm_t.symm
        calc a₀ = b₀ - (b₀ - a₀) := (sub_sub_cancel b₀ a₀).symm
          _ = b₀ - (setDist A B / ‖c‖) • c := by rw [ht_eq, ht_val]
      rw [ha₀_def]
      abel
    rw [hb₀a₀, smul_smul, mul_assoc,
      inv_mul_cancel₀ (div_pos hd hc_pos).ne', mul_one]
  obtain ⟨_, _, hsd_Av⟩ := shift_setDist_eq_add_norm (isClosed_halfspace_le c M)
    (convex_halfspace_le c M) (isClosed_polyhedron_le a b) (convex_polyhedron_le a b)
    ha₀ hb₀ ha₀b₀ hd (mul_pos hμ_pos (inv_pos.2 (div_pos hd hc_pos)))
  rw [← hv_eq] at hsd_Av
  have hinf_x1 : Metric.infDist x₁ Av = (inner ℝ c x₁ - M) / ‖c‖ + μ * ‖c‖ := by
    rw [hAv_eq]
    have hx1_gt : M - μ * ‖c‖ ^ 2 ≤ inner ℝ c x₁ := by
      have h1 := hM x₁ hx₁.1
      nlinarith [sq_pos_of_pos hc_pos]
    rw [infDist_halfspace_eq_of_le hc (M - μ * ‖c‖ ^ 2) hx1_gt]
    field_simp [hc_pos.ne']
    ring
  have hnorm_v : ‖μ • c‖ = μ * ‖c‖ := by
    rw [norm_smul, Real.norm_of_nonneg hμ_pos.le]
  have hopt_val : (inner ℝ c x₁ - M) / ‖c‖ = setDist A B := by
    linarith [h1step, hsd_Av, hinf_x1, hnorm_v]
  refine ⟨hx₁.1, fun y hy ↦ ?_⟩
  have hy_inf : setDist A B ≤ (inner ℝ c y - M) / ‖c‖ := by
    have hle := setDist_le_infDist_left (A := A) (B := B) hy ⟨a₀, ha₀⟩
    rwa [infDist_halfspace_eq_of_le hc M (hM y hy).le] at hle
  have hdiv_le : (inner ℝ c x₁ - M) / ‖c‖ ≤ (inner ℝ c y - M) / ‖c‖ := by linarith
  have hsub_le := (div_le_div_iff_of_pos_right hc_pos).1 hdiv_le
  linarith

end Remark19AndLP

/-! ### Counterexample to the Single-Generator Formula in Eq. (19) -/

section Eq19Counterexample

private lemma inner_fin3 (p q : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ p q = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_fin3 (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]

/-- **Counterexample to Proposition 17 and Corollary 18 with the single-generator eq. (19)**
(`APM_Hv9.tex:820-902`): in `ℝ³` with `c = (0, 0, 1)`, `M = 0`, `a₁ = (1, 1/100, -1)`,
`a₂ = (-1, 1/100, -1)`, `a₃ = (0, 0, -1)`, and `b = (-1, -1, -1)`, the closed halfspace `A` and
polyhedron `B` are disjoint with `setDist A B = 1`, the literal single-generator constant `α` from
eq. (19) lies in `(0, 1)`, yet `SatisfiesCondition2 A B α 0` fails and Corollary 18's one-step
threshold `d(x₀, B) < d(A, B) / (1 - α²)` holds at `x₀ = (0, 10 + 11/1000, 0)` while its nearest
point `y = (0, 10, 11/10) ∈ P_B(x₀)` satisfies `d(y, A) = 11/10 ≠ 1 = d(A, B)`. -/
theorem polyhedral_eq19_counterexample :
    ∃ (a : Fin 3 → EuclideanSpace ℝ (Fin 3)) (b : Fin 3 → ℝ)
      (c x₀ y : EuclideanSpace ℝ (Fin 3)) (M α : ℝ),
      c ≠ 0 ∧
      ({x | inner ℝ c x ≤ M} ∩ {x | ∀ i, inner ℝ (a i) x ≤ b i}) = ∅ ∧
      0 < setDist {x | inner ℝ c x ≤ M} {x | ∀ i, inner ℝ (a i) x ≤ b i} ∧
      α = (1 / 2 : ℝ) * min 1
        (sInf {r : ℝ | ∃ i : Fin 3, -(‖a i‖ * ‖c‖) < inner ℝ (a i) c ∧
          r = Metric.infDist (‖a i‖⁻¹ • a i) (rayCone (-c))}) ∧
      α ∈ Set.Ioo 0 1 ∧
      x₀ ∈ {x | inner ℝ c x ≤ M} \ {x | ∀ i, inner ℝ (a i) x ≤ b i} ∧
      y ∈ VariationalAnalysis.nearestPts {x | ∀ i, inner ℝ (a i) x ≤ b i} x₀ ∧
      ¬ SatisfiesCondition2 {x | inner ℝ c x ≤ M} {x | ∀ i, inner ℝ (a i) x ≤ b i} α 0 ∧
      Metric.infDist x₀ {x | ∀ i, inner ℝ (a i) x ≤ b i} <
        setDist {x | inner ℝ c x ≤ M} {x | ∀ i, inner ℝ (a i) x ≤ b i} / (1 - α ^ 2) ∧
      Metric.infDist y {x | inner ℝ c x ≤ M} ≠
        setDist {x | inner ℝ c x ≤ M} {x | ∀ i, inner ℝ (a i) x ≤ b i} := by
  let v3 : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun x y z ↦ WithLp.toLp 2 ![x, y, z]
  let c : EuclideanSpace ℝ (Fin 3) := v3 0 0 1
  let a : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![v3 1 (1 / 100) (-1), v3 (-1) (1 / 100) (-1), v3 0 0 (-1)]
  let b : Fin 3 → ℝ := ![-1, -1, -1]
  let A : Set (EuclideanSpace ℝ (Fin 3)) := {x | inner ℝ c x ≤ 0}
  let B : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ i, inner ℝ (a i) x ≤ b i}
  let S : Set ℝ := {r : ℝ | ∃ i : Fin 3, -(‖a i‖ * ‖c‖) < inner ℝ (a i) c ∧
    r = Metric.infDist (‖a i‖⁻¹ • a i) (rayCone (-c))}
  let α : ℝ := (1 / 2 : ℝ) * min 1 (sInf S)
  let x₀ : EuclideanSpace ℝ (Fin 3) := v3 0 (10 + 11 / 1000) 0
  let y : EuclideanSpace ℝ (Fin 3) := v3 0 10 (11 / 10)
  have hc_ne : c ≠ 0 := fun h ↦ by
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) h
    simp [c, v3] at h2
  have hnorm_c : ‖c‖ = 1 := by
    have hsq : ‖c‖ ^ 2 = 1 := by rw [norm_sq_fin3]; simp [c, v3]
    nlinarith [norm_nonneg c]
  have hA_iff : ∀ u : EuclideanSpace ℝ (Fin 3), u ∈ A ↔ u 2 ≤ 0 := fun u ↦ by
    simp [A, c, v3, inner_fin3]
  have hB_iff : ∀ u : EuclideanSpace ℝ (Fin 3), u ∈ B ↔
      u 0 + (1 / 100 : ℝ) * u 1 - u 2 ≤ -1 ∧
      -u 0 + (1 / 100 : ℝ) * u 1 - u 2 ≤ -1 ∧ -u 2 ≤ -1 := fun u ↦ by
    constructor
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      simp only [a, b, v3, inner_fin3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h0 h1 h2
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · simp only [a, b, v3, inner_fin3, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; linarith
      · simp only [a, b, v3, inner_fin3, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; linarith
      · simp only [a, b, v3, inner_fin3, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; linarith
  have hdisj : A ∩ B = ∅ := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro huA huB
    rw [hA_iff] at huA; rw [hB_iff] at huB; linarith
  have hdAB : setDist A B = 1 := by
    apply le_antisymm
    · have h := setDist_le_dist (show (0 : EuclideanSpace ℝ (Fin 3)) ∈ A by rw [hA_iff]; simp)
        (show v3 0 0 1 ∈ B by rw [hB_iff]; simp [v3])
      have hsq : ‖(0 : EuclideanSpace ℝ (Fin 3)) - v3 0 0 1‖ ^ 2 = 1 := by
        rw [norm_sq_fin3]; simp [v3]
      rw [dist_eq_norm] at h; nlinarith [norm_nonneg ((0 : EuclideanSpace ℝ (Fin 3)) - v3 0 0 1)]
    · rw [le_setDist_iff ⟨0, by rw [hA_iff]; simp⟩ ⟨v3 0 0 1, by rw [hB_iff]; simp [v3]⟩]
      intro u hu w hw
      rw [hA_iff] at hu; rw [hB_iff] at hw
      have h2 := PiLp.norm_apply_le (u - w) (2 : Fin 3)
      simp only [PiLp.sub_apply, Real.norm_eq_abs] at h2
      rw [dist_eq_norm]; linarith [neg_le_abs (u 2 - w 2)]
  have hrow_sq : ∀ s : ℝ, s ^ 2 = 1 → ‖v3 s (1 / 100) (-1)‖ ^ 2 = 2 + (1 / 100 : ℝ) ^ 2 := by
    intro s hs; rw [norm_sq_fin3]
    simp only [v3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith
  have hrow_lb : ∀ s : ℝ, s ^ 2 = 1 →
      1 / Real.sqrt 2 ≤
        Metric.infDist (‖v3 s (1 / 100) (-1)‖⁻¹ • v3 s (1 / 100) (-1)) (rayCone (-c)) := by
    intro s hs
    have hsq := hrow_sq s hs
    have hpos : 0 < ‖v3 s (1 / 100) (-1)‖ := by nlinarith [norm_nonneg (v3 s (1 / 100) (-1))]
    rw [Metric.le_infDist (rayCone_nonempty _)]
    rintro w ⟨t, _, rfl⟩
    set r : ℝ := ‖v3 s (1 / 100) (-1)‖⁻¹ with hr_def
    have hdist_sq : r ^ 2 * (1 + (1 / 100 : ℝ) ^ 2) ≤
        dist (r • v3 s (1 / 100) (-1)) (t • (-c)) ^ 2 := by
      rw [dist_eq_norm, norm_sq_fin3]
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, c, v3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [hs, sq_nonneg (r * (-1) - -(t * 1))]
    have hinv : r ^ 2 * (2 + (1 / 100 : ℝ) ^ 2) = 1 := by
      rw [hr_def, ← hsq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne')]
    have hhalf : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [one_div_pow, Real.sq_sqrt (by norm_num)]
    have hge : (1 / Real.sqrt 2) ^ 2 ≤ dist (r • v3 s (1 / 100) (-1)) (t • (-c)) ^ 2 := by
      rw [hhalf]; nlinarith [sq_nonneg r]
    nlinarith [dist_nonneg (x := r • v3 s (1 / 100) (-1)) (y := t • (-c)),
      show (0 : ℝ) ≤ 1 / Real.sqrt 2 by positivity]
  have h0_mem : Metric.infDist (‖a 0‖⁻¹ • a 0) (rayCone (-c)) ∈ S := by
    refine ⟨0, ?_, rfl⟩
    have hsq : ‖a 0‖ ^ 2 = 2 + (1 / 100 : ℝ) ^ 2 := hrow_sq 1 (by norm_num)
    have hgt1 : (1 : ℝ) < ‖a 0‖ := by nlinarith [norm_nonneg (a 0)]
    have hin : inner ℝ (a 0) c = -1 := by simp [a, c, v3, inner_fin3]
    rw [hnorm_c, hin]; linarith
  have hS_lb : 1 / Real.sqrt 2 ≤ sInf S := by
    refine le_csInf ⟨_, h0_mem⟩ ?_
    rintro r ⟨i, hi, rfl⟩
    fin_cases i
    · exact hrow_lb 1 (by norm_num)
    · exact hrow_lb (-1) (by norm_num)
    · exfalso
      change -(‖a 2‖ * ‖c‖) < inner ℝ (a 2) c at hi
      have ha2 : ‖a 2‖ = 1 := by
        have hsq : ‖a 2‖ ^ 2 = 1 := by rw [norm_sq_fin3]; simp [a, v3]
        nlinarith [norm_nonneg (a 2)]
      have hin : inner ℝ (a 2) c = -1 := by simp [a, c, v3, inner_fin3]
      rw [ha2, hnorm_c, hin] at hi; norm_num at hi
  have hα_ge : 1 / (2 * Real.sqrt 2) ≤ α := by
    have hle1 : 1 / Real.sqrt 2 ≤ (1 : ℝ) := by
      rw [div_le_one (Real.sqrt_pos.2 (by norm_num))]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    have hmin : 1 / Real.sqrt 2 ≤ min 1 (sInf S) := le_min hle1 hS_lb
    dsimp only [α]
    have hrew : 1 / (2 * Real.sqrt 2) = (1 / 2 : ℝ) * (1 / Real.sqrt 2) := by ring
    rw [hrew]; linarith
  have hα_le_half : α ≤ 1 / 2 := by
    dsimp only [α]; linarith [min_le_left (1 : ℝ) (sInf S)]
  have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le (by positivity) hα_ge, by linarith⟩
  have hx₀_mem : x₀ ∈ A \ B := ⟨by rw [hA_iff]; simp [x₀, v3], by rw [hB_iff]; simp [x₀, v3]⟩
  have hy_near : y ∈ VariationalAnalysis.nearestPts B x₀ := by
    refine ⟨by rw [hB_iff]; simp only [y, v3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num, fun w hw ↦ ?_⟩
    rw [hB_iff] at hw
    have hsum : (1 / 100 : ℝ) * w 1 - w 2 ≤ -1 := by linarith [hw.1, hw.2.1]
    rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sq_fin3, norm_sq_fin3]
    simp only [PiLp.sub_apply, x₀, y, v3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1 - 10), sq_nonneg (w 2 - 11 / 10)]
  have hinf_y : Metric.infDist y A = 11 / 10 := by
    apply le_antisymm
    · have hd : dist y (v3 0 10 0) = 11 / 10 := by
        rw [dist_eq_norm]
        have hsq : ‖y - v3 0 10 0‖ ^ 2 = (11 / 10 : ℝ) ^ 2 := by
          rw [norm_sq_fin3]; simp [y, v3]
        nlinarith [norm_nonneg (y - v3 0 10 0)]
      exact hd ▸ Metric.infDist_le_dist_of_mem (by rw [hA_iff]; simp [v3])
    · rw [Metric.le_infDist ⟨0, by rw [hA_iff]; simp⟩]
      intro w hw; rw [hA_iff] at hw
      have h2 := PiLp.norm_apply_le (y - w) (2 : Fin 3)
      simp only [PiLp.sub_apply, y, v3, Matrix.cons_val, Real.norm_eq_abs] at h2
      rw [dist_eq_norm]; linarith [le_abs_self ((11 / 10 : ℝ) - w 2)]
  have hxy_sq : ‖x₀ - y‖ ^ 2 = (11 / 1000 : ℝ) ^ 2 + (11 / 10) ^ 2 := by
    rw [norm_sq_fin3]; simp only [PiLp.sub_apply, x₀, y, v3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hnot_c2 : ¬ SatisfiesCondition2 A B α 0 := by
    intro hc2
    have hle := hc2.2.2 x₀ hx₀_mem y hy_near (by rw [hdAB, hinf_y]; norm_num)
    let z : EuclideanSpace ℝ (Fin 3) := v3 0 10 0
    have hz_mem : z ∈ A ∩ Metric.closedBall y ‖x₀ - y‖ ∩
        Metric.ball x₀ (α * (‖x₀ - y‖ - 0 * setDist A B)) := by
      have hxy_ge : (11 / 10 : ℝ) ≤ ‖x₀ - y‖ := by nlinarith [norm_nonneg (x₀ - y)]
      refine ⟨⟨by rw [hA_iff]; simp [z, v3], ?_⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
          norm_sq_fin3, hxy_sq]
        simp only [PiLp.sub_apply, z, y, v3, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; norm_num
      · rw [Metric.mem_ball, dist_eq_norm, zero_mul, sub_zero]
        have hzx : ‖z - x₀‖ = 11 / 1000 := by
          have hsq : ‖z - x₀‖ ^ 2 = (11 / 1000 : ℝ) ^ 2 := by
            rw [norm_sq_fin3]; simp only [PiLp.sub_apply, z, x₀, v3, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val]; norm_num
          nlinarith [norm_nonneg (z - x₀)]
        have hα_gt : (1 / 4 : ℝ) < α := by
          have hlt : (1 / 4 : ℝ) < 1 / (2 * Real.sqrt 2) := by
            rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
            have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
            linarith
          linarith
        rw [hzx]; nlinarith
    have hzero_dist : Metric.infDist (‖y - z‖⁻¹ • (y - z)) (proximalNormalCone A z) = 0 := by
      have hmem_nc : ‖y - z‖⁻¹ • (y - z) ∈ proximalNormalCone A z := by
        refine ⟨‖y - z‖⁻¹, y, inv_nonneg.2 (norm_nonneg _),
          ⟨by rw [hA_iff]; simp [z, v3], fun w hw ↦ ?_⟩, rfl⟩
        rw [hA_iff] at hw
        rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
          norm_sq_fin3, norm_sq_fin3]
        simp only [PiLp.sub_apply, y, z, v3, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        nlinarith [sq_nonneg (w 0), sq_nonneg (w 1 - 10)]
      exact Metric.infDist_zero_of_mem hmem_nc
    have hbdd : BddBelow {r : ℝ | ∃ w ∈ A ∩ Metric.closedBall y ‖x₀ - y‖ ∩
        Metric.ball x₀ (α * (‖x₀ - y‖ - 0 * setDist A B)),
        r = Metric.infDist (‖y - w‖⁻¹ • (y - w)) (proximalNormalCone A w)} :=
      ⟨0, fun r hr ↦ by rcases hr with ⟨_, _, rfl⟩; exact Metric.infDist_nonneg⟩
    have hsInf_le : sInf {r : ℝ | ∃ w ∈ A ∩ Metric.closedBall y ‖x₀ - y‖ ∩
        Metric.ball x₀ (α * (‖x₀ - y‖ - 0 * setDist A B)),
        r = Metric.infDist (‖y - w‖⁻¹ • (y - w)) (proximalNormalCone A w)} ≤ 0 :=
      (csInf_le hbdd ⟨z, hz_mem, rfl⟩).trans_eq hzero_dist
    linarith [hα_Ioo.1]
  have hcor18_fail : Metric.infDist x₀ B < setDist A B / (1 - α ^ 2) := by
    have hinf_eq : Metric.infDist x₀ B = ‖x₀ - y‖ := by
      rw [← dist_eq_norm]
      exact le_antisymm (Metric.infDist_le_dist_of_mem hy_near.1)
        ((Metric.le_infDist ⟨y, hy_near.1⟩).2 hy_near.2)
    have hq_pos : 0 < 1 - α ^ 2 := by nlinarith [hα_Ioo.1, hα_Ioo.2]
    have hq_le : 1 - α ^ 2 ≤ 7 / 8 := by
      have hsq_ge : (1 / 8 : ℝ) ≤ α ^ 2 := by
        have h1 : (1 / (2 * Real.sqrt 2)) ^ 2 = 1 / 8 := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [hα_ge, show (0 : ℝ) ≤ 1 / (2 * Real.sqrt 2) by positivity]
      linarith
    have h87_le : (8 / 7 : ℝ) ≤ 1 / (1 - α ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) hq_pos]; linarith
    have hxy_lt : ‖x₀ - y‖ < 8 / 7 := by nlinarith [norm_nonneg (x₀ - y)]
    rw [hinf_eq, hdAB]; linarith
  exact ⟨a, b, c, x₀, y, 0, α, hc_ne, hdisj, by rw [hdAB]; norm_num, rfl, hα_Ioo,
    hx₀_mem, hy_near, hnot_c2, hcor18_fail, by rw [hdAB, hinf_y]; norm_num⟩

end Eq19Counterexample

end Papers.arxiv_2008_06314
