module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Georg Osang, "A
   Simple Algorithm for Higher-order Delaunay Mosaics and Alpha Shapes", arXiv:2011.03617,
   https://arxiv.org/abs/2011.03617. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_03617.AlphaShapes

/-!
# Section 6 Interval Algorithm for Order-$k$ Alpha Shapes (`main.tex:1174-1193`)

This module formalizes the circumsphere interval algorithm from Section 6 (`sec:alphashapes`,
`main.tex:1174-1193`) of Herbert Edelsbrunner and Georg Osang, *"A Simple Algorithm for
Higher-order Delaunay Mosaics and Alpha Shapes"* (`arXiv:2011.03617`), together with the
barycentric circumsphere sign identity, KKT optimality characterization, decreasing-dimension
upper-bound invariance, and the right-triangle counterexample for non-unique interval vertices
when circumcenter general position fails.

## Main results

* `two_mul_norm_sq_circumcenter_sub_eq`: barycentric circumsphere sign identity
  `2 ‖c - c_a‖² = w a * (dist(a, c_a)² - R_a²)` and strict sign equivalences.
* `isSmallestConstrainedSphere_circumsphere_iff`: KKT characterization of `A_I ⊆ B` such that
  `S_min(B, A_I, ∅) = circumsphere(B)`.
* `intervalAlgorithm_correct`: exactness of the interval algorithm (`main.tex:1174-1185`) under
  circumcenter general position.
* `topRhomboid_isRadiusUpperBound`, `isRadiusUpperBound_of_not_in_higher_interval`: decreasing-
  dimension upper-bound marking invariants (`main.tex:1186-1192`).
* `counterexample_right_triangle_nonunique_interval_vertex`: right-triangle counterexample showing
  circumcenter general position is needed for interval-vertex uniqueness.
-/

open scoped RealInnerProductSpace

public section

namespace Papers.arxiv_2011_03617

/-! ### 3. Section 6 Interval Algorithm (`main.tex:1174-1193`) and Right-Triangle Counterexample -/

section IntervalAlgorithm

variable {d : ℕ}

/-- Affine independence passes from a finite point set `B` to any subset `C ⊆ B`. -/
theorem affineIndependent_of_subset {B C : Finset (EuclideanSpace ℝ (Fin d))}
    (hBind : AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin d)))
    (hsub : C ⊆ B) :
    AffineIndependent ℝ ((↑) : C → EuclideanSpace ℝ (Fin d)) := by
  let emb : C ↪ B :=
    ⟨fun b ↦ ⟨b.1, hsub b.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun x : B ↦ x.1) h)⟩
  exact hBind.comp_embedding emb

/-- Affine independence passes from a finite point set `B` to `B.erase a`. -/
theorem affineIndependent_erase {B : Finset (EuclideanSpace ℝ (Fin d))}
    (hBind : AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) :
    AffineIndependent ℝ ((↑) : B.erase a → EuclideanSpace ℝ (Fin d)) :=
  affineIndependent_of_subset hBind (Finset.erase_subset a B)

/-- Every point `x ∈ affineSpan ℝ (B : Set _)` of an affinely independent finite set `B` has
unique barycentric coordinates `w : B → ℝ` with `∑ b, w b = 1` and `∑ b, w b • b.1 = x`. -/
private lemma existsUnique_barycentric_coords {B : Finset (EuclideanSpace ℝ (Fin d))}
    (hBind : AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ affineSpan ℝ (B : Set _)) :
    ∃! w : B → ℝ, (∑ b : B, w b = 1) ∧ ∑ b : B, w b • b.1 = x := by
  have hrange : Set.range ((↑) : B → EuclideanSpace ℝ (Fin d)) = (B : Set _) := by
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]
  rw [← hrange, mem_affineSpan_iff_eq_affineCombination] at hx
  obtain ⟨s, w₀, hw₀sum, hxEq⟩ := hx
  let w : B → ℝ := fun b ↦ if b ∈ s then w₀ b else 0
  have hwsum : ∑ b : B, w b = 1 := by
    have : ∑ b : B, w b = ∑ b ∈ s, w₀ b := by
      have hs : s ⊆ Finset.univ := Finset.subset_univ s
      rw [← Finset.sum_subset hs (fun b _ hb ↦ by simp [w, hb])]
      exact Finset.sum_congr rfl fun b hb ↦ by simp [w, hb]
    rwa [this]
  have hwcomb : ∑ b : B, w b • b.1 = x := by
    have h1 : s.affineCombination ℝ ((↑) : B → EuclideanSpace ℝ (Fin d)) w₀ =
        Finset.univ.affineCombination ℝ ((↑) : B → EuclideanSpace ℝ (Fin d)) w := by
      rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw₀sum 0,
        Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hwsum 0]
      simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)]
      have hpart1 : ∑ b ∈ Finset.univ.filter (· ∈ s), w b • b.1 = ∑ b ∈ s, w₀ b • b.1 := by
        have hfilt : Finset.univ.filter (· ∈ s) = s := by ext b; simp
        rw [hfilt]
        exact Finset.sum_congr rfl fun b hb ↦ by simp [w, hb]
      have hpart2 : ∑ b ∈ Finset.univ.filter (· ∉ s), w b • b.1 = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by simp [w, (Finset.mem_filter.mp hb).2]
      rw [hpart1, hpart2, add_zero]
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hwsum 0] at h1
    simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero] at h1
    rw [← h1, ← hxEq]
  refine ⟨w, ⟨hwsum, hwcomb⟩, fun w' ⟨hw'sum, hw'comb⟩ ↦ ?_⟩
  have hdiff_sum : ∑ b : B, (w' b - w b) = 0 := by
    rw [Finset.sum_sub_distrib, hw'sum, hwsum, sub_self]
  have hdiff_vec : Finset.univ.weightedVSub ((↑) : B → EuclideanSpace ℝ (Fin d))
      (fun b ↦ w' b - w b) = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hdiff_sum 0]
    simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero, sub_smul,
      Finset.sum_sub_distrib, hw'comb, hwcomb, sub_self]
  funext b
  rw [affineIndependent_iff_of_fintype] at hBind
  have h0 := hBind (fun b ↦ w' b - w b) hdiff_sum hdiff_vec b
  linarith

/-- **Circumsphere–Barycentric Sign Identity**:
Let `B` be an affinely independent finite set with `#B ≥ 2`, `S = circumsphere(B)` with center
`c = ∑ b ∈ B, w b • b` (`∑ w = 1`), and for `a ∈ B` let `S_a = circumsphere(B \ {a})`. Then:
1. `2 * ‖c - S_a.center‖² = w a * (dist a S_a.center ^ 2 - S_a.radius ^ 2)`,
2. `S_a.radius < dist a S_a.center ↔ 0 < w a`,
3. `dist a S_a.center < S_a.radius ↔ w a < 0`,
4. `dist a S_a.center = S_a.radius ↔ w a = 0`. -/
theorem two_mul_norm_sq_circumcenter_sub_eq {B : Finset (EuclideanSpace ℝ (Fin d))}
    (hBne : B.Nonempty) (hBind : AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin d)))
    {w : B → ℝ} (hwsum : ∑ b : B, w b = 1)
    (hwcomb : ∑ b : B, w b • b.1 = (circumsphereOfFinset B hBne hBind).center)
    {a : B} (hBane : (B.erase a.1).Nonempty) :
    have hBaind : AffineIndependent ℝ ((↑) : B.erase a.1 → EuclideanSpace ℝ (Fin d)) :=
      affineIndependent_erase hBind a.1
    let S := circumsphereOfFinset B hBne hBind
    let S_a := circumsphereOfFinset (B.erase a.1) hBane hBaind
    2 * ‖S.center - S_a.center‖ ^ 2 = w a * (dist a.1 S_a.center ^ 2 - S_a.radius ^ 2) ∧
      (S_a.radius < dist a.1 S_a.center ↔ 0 < w a) ∧
      (dist a.1 S_a.center < S_a.radius ↔ w a < 0) ∧
      (dist a.1 S_a.center = S_a.radius ↔ w a = 0) := by
  have hBaind : AffineIndependent ℝ ((↑) : B.erase a.1 → EuclideanSpace ℝ (Fin d)) :=
    affineIndependent_erase hBind a.1
  let S := circumsphereOfFinset B hBne hBind
  let S_a := circumsphereOfFinset (B.erase a.1) hBane hBaind
  have hS_on_Ba : ∀ b ∈ B.erase a.1, dist b S.center = S.radius := fun b hb ↦
    dist_circumsphereOfFinset hBne hBind (Finset.mem_of_mem_erase hb)
  have hpyth : S.radius ^ 2 = ‖S.center - S_a.center‖ ^ 2 + S_a.radius ^ 2 :=
    dist_sq_eq_norm_sq_add_circumradius_sq hBane hBaind hS_on_Ba
  -- `S.center - S_a.center` is orthogonal to `b - S_a.center` for every `b ∈ B.erase a`
  have horth_Ba : ∀ b ∈ B.erase a.1, ⟪S.center - S_a.center, b - S_a.center⟫ = 0 := by
    intro b hb
    have h1 : ‖S.center - b‖ ^ 2 = S.radius ^ 2 := by
      rw [← dist_eq_norm, dist_comm, hS_on_Ba b hb]
    have h2 : ‖S_a.center - b‖ ^ 2 = S_a.radius ^ 2 := by
      rw [← dist_eq_norm, dist_comm, dist_circumsphereOfFinset hBane hBaind hb]
    have hexp : ‖S.center - b‖ ^ 2 = ‖(S.center - S_a.center) - (b - S_a.center)‖ ^ 2 := by
      rw [show S.center - b = (S.center - S_a.center) - (b - S_a.center) by abel]
    rw [norm_sub_sq_real (S.center - S_a.center) (b - S_a.center),
      norm_sub_rev b S_a.center] at hexp
    linarith
  -- Identity (A): `‖S.center - S_a.center‖² = w a * ⟪S.center - S_a.center, a - S_a.center⟫`
  have hIdA : ‖S.center - S_a.center‖ ^ 2 = w a * ⟪S.center - S_a.center, a.1 - S_a.center⟫ := by
    have hdiff : S.center - S_a.center = ∑ b : B, w b • (b.1 - S_a.center) := by
      rw [← hwcomb, Finset.sum_congr rfl (fun b _ ↦ smul_sub (w b) b.1 S_a.center),
        Finset.sum_sub_distrib, ← Finset.sum_smul, hwsum, one_smul]
    calc ‖S.center - S_a.center‖ ^ 2 = ⟪S.center - S_a.center, S.center - S_a.center⟫ :=
          (real_inner_self_eq_norm_sq _).symm
      _ = ⟪S.center - S_a.center, ∑ b : B, w b • (b.1 - S_a.center)⟫ := by rw [hdiff]
      _ = ∑ b : B, w b * ⟪S.center - S_a.center, b.1 - S_a.center⟫ := by
          rw [inner_sum]; refine Finset.sum_congr rfl fun b _ ↦ real_inner_smul_right _ _ _
      _ = w a * ⟪S.center - S_a.center, a.1 - S_a.center⟫ := by
          rw [Finset.sum_eq_single a]
          · intro b _ hba
            have hb_er : b.1 ∈ B.erase a.1 :=
              Finset.mem_erase.mpr ⟨fun h ↦ hba (Subtype.ext h), b.2⟩
            rw [horth_Ba b.1 hb_er, mul_zero]
          · intro h; exact absurd (Finset.mem_univ a) h
  -- Identity (B): `dist a S_a.center ^ 2 - S_a.radius ^ 2 = 2 * ⟪S.center - S_a.center, a -
  -- S_a.center⟫`
  have hIdB : dist a.1 S_a.center ^ 2 - S_a.radius ^ 2 =
      2 * ⟪S.center - S_a.center, a.1 - S_a.center⟫ := by
    have ha_rad : ‖S.center - a.1‖ ^ 2 = S.radius ^ 2 := by
      rw [← dist_eq_norm, dist_comm, dist_circumsphereOfFinset hBne hBind a.2]
    have hexp : ‖S.center - a.1‖ ^ 2 = ‖(S.center - S_a.center) - (a.1 - S_a.center)‖ ^ 2 := by
      rw [show S.center - a.1 = (S.center - S_a.center) - (a.1 - S_a.center) by abel]
    rw [norm_sub_sq_real (S.center - S_a.center) (a.1 - S_a.center),
      ← dist_eq_norm a.1 S_a.center] at hexp
    linarith
  have hmain : 2 * ‖S.center - S_a.center‖ ^ 2 =
      w a * (dist a.1 S_a.center ^ 2 - S_a.radius ^ 2) := by
    rw [hIdA, hIdB]; ring
  -- Helper: split a sum over `B` into `a` plus `B.erase a.1`
  have hsum_split : ∀ {M : Type} [AddCommMonoid M] (f : B → M),
      ∑ b : B, f b = f a + ∑ b : B.erase a.1, f ⟨b.1, Finset.mem_of_mem_erase b.2⟩ := by
    intro M _ f
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]
    congr 1
    refine Finset.sum_bij (fun b hb ↦ ⟨b.1, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hb).1 (Subtype.ext h), b.2⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun b₁ _ b₂ _ h ↦ Subtype.ext (congrArg (fun x : B.erase a.1 ↦ x.1) h))
      (fun b _ ↦ ⟨⟨b.1, Finset.mem_of_mem_erase b.2⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp b.2).1 (congrArg Subtype.val h),
          Finset.mem_univ _⟩, Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)
  -- Equivalence `S.center = S_a.center ↔ w a = 0`
  have hzero_iff : S.center = S_a.center ↔ w a = 0 := by
    constructor
    · intro hEq
      have hc_Ba : S.center ∈ affineSpan ℝ ((B.erase a.1 : Finset _) : Set _) :=
        hEq ▸ (circumsphereOfFinset_spec hBane hBaind).1
      obtain ⟨w', ⟨hw'sum, hw'comb⟩, _⟩ := existsUnique_barycentric_coords hBaind hc_Ba
      let wExt : B → ℝ := fun b ↦
        if h : b.1 ∈ B.erase a.1 then w' ⟨b.1, h⟩ else 0
      have hwExt_a : wExt a = 0 := by
        dsimp only [wExt]; rw [dite_eq_right (Finset.notMem_erase a.1 B)]
      have hwExt_sum : ∑ b : B, wExt b = 1 := by
        rw [hsum_split wExt, hwExt_a, zero_add, ← hw'sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        dsimp only [wExt]; rw [dite_eq_left b.2]
      have hwExt_comb : ∑ b : B, wExt b • b.1 = S.center := by
        rw [hsum_split (fun b : B ↦ wExt b • b.1), hwExt_a, zero_smul, zero_add, ← hw'comb]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        dsimp only [wExt]; rw [dite_eq_left b.2]
      have huniq := (existsUnique_barycentric_coords hBind
        (circumsphereOfFinset_spec hBne hBind).1).unique ⟨hwsum, hwcomb⟩ ⟨hwExt_sum, hwExt_comb⟩
      rw [huniq, hwExt_a]
    · intro hwa0
      rw [hwa0, zero_mul] at hmain
      have hnorm0 : ‖S.center - S_a.center‖ = 0 := by
        nlinarith [norm_nonneg (S.center - S_a.center)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hRa_nonneg : 0 ≤ S_a.radius := circumsphereOfFinset_radius_nonneg hBane hBaind
  have hda_nonneg : 0 ≤ dist a.1 S_a.center := dist_nonneg
  have hdiff_zero_iff : dist a.1 S_a.center = S_a.radius ↔ w a = 0 := by
    constructor
    · intro hEq
      have h0 : dist a.1 S_a.center ^ 2 - S_a.radius ^ 2 = 0 := by rw [hEq, sub_self]
      rw [h0, mul_zero] at hmain
      have hnorm0 : ‖S.center - S_a.center‖ = 0 := by
        nlinarith [norm_nonneg (S.center - S_a.center)]
      exact hzero_iff.mp (sub_eq_zero.mp (norm_eq_zero.mp hnorm0))
    · intro hwa0
      have hcEq : S.center = S_a.center := hzero_iff.mpr hwa0
      have hR_eq : S.radius = S_a.radius := by
        rw [hcEq, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hpyth
        nlinarith [circumsphereOfFinset_radius_nonneg hBne hBind, hRa_nonneg]
      rw [← hcEq, ← hR_eq]
      exact dist_circumsphereOfFinset hBne hBind a.2
  have hpos_iff : S_a.radius < dist a.1 S_a.center ↔ 0 < w a := by
    constructor
    · intro hlt
      have hdiff_pos : 0 < dist a.1 S_a.center ^ 2 - S_a.radius ^ 2 := by nlinarith
      have hwa_ne : w a ≠ 0 := fun h ↦ hlt.ne' (hdiff_zero_iff.mpr h)
      have hc_ne : S.center ≠ S_a.center := fun h ↦ hwa_ne (hzero_iff.mp h)
      have hnorm_pos : 0 < ‖S.center - S_a.center‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hc_ne))
      nlinarith
    · intro hpos
      have hc_ne : S.center ≠ S_a.center := fun h ↦ hpos.ne' (hzero_iff.mp h)
      have hnorm_pos : 0 < ‖S.center - S_a.center‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hc_ne))
      have hdiff_pos : 0 < dist a.1 S_a.center ^ 2 - S_a.radius ^ 2 := by nlinarith
      nlinarith
  have hneg_iff : dist a.1 S_a.center < S_a.radius ↔ w a < 0 := by
    constructor
    · intro hlt
      have hdiff_neg : dist a.1 S_a.center ^ 2 - S_a.radius ^ 2 < 0 := by nlinarith
      have hwa_ne : w a ≠ 0 := fun h ↦ hlt.ne (hdiff_zero_iff.mpr h)
      have hc_ne : S.center ≠ S_a.center := fun h ↦ hwa_ne (hzero_iff.mp h)
      have hnorm_pos : 0 < ‖S.center - S_a.center‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hc_ne))
      nlinarith
    · intro hneg
      have hc_ne : S.center ≠ S_a.center := fun h ↦ hneg.ne (hzero_iff.mp h)
      have hnorm_pos : 0 < ‖S.center - S_a.center‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hc_ne))
      have hdiff_neg : dist a.1 S_a.center ^ 2 - S_a.radius ^ 2 < 0 := by nlinarith
      nlinarith
  exact ⟨hmain, hpos_iff, hneg_iff, hdiff_zero_iff⟩

/-- **KKT / Barycentric Characterization of `IsSmallestConstrainedSphere (B : Set _) A_I ∅ S`**:
For an affinely independent finite set `B` with `#B ≥ 2` and `S = circumsphereOfFinset B` having
barycentric weights `w : B → ℝ` (`∑ w = 1`, `∑ w b • b = S.center`), a subset `A_I ⊆ B` has
`S` as the smallest sphere enclosing `A_I` and excluding `B \ A_I` iff `w b ≥ 0` for all `b ∈ A_I`
and `w b ≤ 0` for all `b ∈ B \ A_I`. -/
theorem isSmallestConstrainedSphere_circumsphere_iff {B : Finset (EuclideanSpace ℝ (Fin d))}
    (hB2 : 2 ≤ B.card) (hBind : AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin d)))
    {w : B → ℝ} (hwsum : ∑ b : B, w b = 1)
    (hwcomb : ∑ b : B, w b • b.1 =
      (circumsphereOfFinset B (Finset.card_pos.mp (by omega)) hBind).center)
    {A_I : Finset (EuclideanSpace ℝ (Fin d))} (hAI : A_I ⊆ B) :
    IsSmallestConstrainedSphere (B : Set _) A_I ∅
      (circumsphereOfFinset B (Finset.card_pos.mp (by omega)) hBind) ↔
      (∀ b : B, b.1 ∈ A_I → 0 ≤ w b) ∧ (∀ b : B, b.1 ∉ A_I → w b ≤ 0) := by
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  let S := circumsphereOfFinset B hBne hBind
  have hR_nonneg : 0 ≤ S.radius := circumsphereOfFinset_radius_nonneg hBne hBind
  constructor
  · intro hSmin
    have hmin := (isSmallestConstrainedSphere_iff.mp hSmin).2
    constructor
    · intro a haAI
      by_contra hneg
      rw [not_le] at hneg
      have hBane : (B.erase a.1).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem a.2]; omega
      have hBaind : AffineIndependent ℝ ((↑) : B.erase a.1 → EuclideanSpace ℝ (Fin d)) :=
        affineIndependent_erase hBind a.1
      let S_a := circumsphereOfFinset (B.erase a.1) hBane hBaind
      have hsign := two_mul_norm_sq_circumcenter_sub_eq hBne hBind hwsum hwcomb hBane
      have hlt_a : dist a.1 S_a.center < S_a.radius := hsign.2.2.1.mpr hneg
      have hSa_con : IsConstrainedSphere (B : Set _) A_I ∅ S_a := by
        rw [isConstrainedSphere_iff]
        refine ⟨circumsphereOfFinset_radius_nonneg hBane hBaind, fun b hb ↦ ?_,
          fun _ h ↦ absurd h (Finset.notMem_empty _), fun b hbB hbNotAI _ ↦ ?_⟩
        · by_cases hEq : b = a.1
          · exact hEq ▸ hlt_a.le
          · exact (dist_circumsphereOfFinset hBane hBaind
              (Finset.mem_erase.mpr ⟨hEq, hAI hb⟩)).le
        · have hne : b ≠ a.1 := fun h ↦ hbNotAI (h ▸ haAI)
          exact (dist_circumsphereOfFinset hBane hBaind
            (Finset.mem_erase.mpr ⟨hne, Finset.mem_coe.mp hbB⟩)).ge
      have hle_rad : S.radius ≤ S_a.radius := hmin S_a hSa_con
      have hpyth := dist_sq_eq_norm_sq_add_circumradius_sq hBane hBaind
        (fun b hb ↦ dist_circumsphereOfFinset hBne hBind (Finset.mem_of_mem_erase hb))
      have hdiff_ne : S.center ≠ S_a.center := by
        intro hEq
        have := hsign.1
        rw [hEq, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at this
        have hlt_sq : dist a.1 S_a.center ^ 2 - S_a.radius ^ 2 < 0 := by
          nlinarith [dist_nonneg (x := a.1) (y := S_a.center),
            circumsphereOfFinset_radius_nonneg hBane hBaind]
        nlinarith
      have hnorm_pos : 0 < ‖S.center - S_a.center‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hdiff_ne))
      nlinarith [circumsphereOfFinset_radius_nonneg hBane hBaind]
    · intro a haNotAI
      by_contra hpos
      rw [not_le] at hpos
      have hBane : (B.erase a.1).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem a.2]; omega
      have hBaind : AffineIndependent ℝ ((↑) : B.erase a.1 → EuclideanSpace ℝ (Fin d)) :=
        affineIndependent_erase hBind a.1
      let S_a := circumsphereOfFinset (B.erase a.1) hBane hBaind
      have hsign := two_mul_norm_sq_circumcenter_sub_eq hBne hBind hwsum hwcomb hBane
      have hgt_a : S_a.radius < dist a.1 S_a.center := hsign.2.1.mpr hpos
      have hSa_con : IsConstrainedSphere (B : Set _) A_I ∅ S_a := by
        rw [isConstrainedSphere_iff]
        refine ⟨circumsphereOfFinset_radius_nonneg hBane hBaind, fun b hb ↦ ?_,
          fun _ h ↦ absurd h (Finset.notMem_empty _), fun b hbB hbNotAI _ ↦ ?_⟩
        · have hne : b ≠ a.1 := fun h ↦ haNotAI (h ▸ hb)
          exact (dist_circumsphereOfFinset hBane hBaind
            (Finset.mem_erase.mpr ⟨hne, hAI hb⟩)).le
        · by_cases hEq : b = a.1
          · exact hEq ▸ hgt_a.le
          · exact (dist_circumsphereOfFinset hBane hBaind
              (Finset.mem_erase.mpr ⟨hEq, Finset.mem_coe.mp hbB⟩)).ge
      have hle_rad : S.radius ≤ S_a.radius := hmin S_a hSa_con
      have hpyth := dist_sq_eq_norm_sq_add_circumradius_sq hBane hBaind
        (fun b hb ↦ dist_circumsphereOfFinset hBne hBind (Finset.mem_of_mem_erase hb))
      have hdiff_ne : S.center ≠ S_a.center := by
        intro hEq
        have := hsign.1
        rw [hEq, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at this
        have hgt_sq : 0 < dist a.1 S_a.center ^ 2 - S_a.radius ^ 2 := by
          nlinarith [dist_nonneg (x := a.1) (y := S_a.center),
            circumsphereOfFinset_radius_nonneg hBane hBaind]
        nlinarith
      have hnorm_pos : 0 < ‖S.center - S_a.center‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hdiff_ne))
      nlinarith [circumsphereOfFinset_radius_nonneg hBane hBaind]
  · rintro ⟨hpos, hneg⟩
    rw [isSmallestConstrainedSphere_iff]
    refine ⟨isConstrainedSphere_iff.mpr ⟨hR_nonneg,
      fun b hb ↦ (dist_circumsphereOfFinset hBne hBind (hAI hb)).le,
      fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun b hb _ _ ↦ (dist_circumsphereOfFinset hBne hBind (Finset.mem_coe.mp hb)).ge⟩,
      fun S' hS' ↦ ?_⟩
    obtain ⟨hr', hIn', _, hOut'⟩ := isConstrainedSphere_iff.mp hS'
    have hterm : ∀ b : B, w b * (dist b.1 S'.center ^ 2 - S'.radius ^ 2) ≤ 0 := by
      intro b
      by_cases hb : b.1 ∈ A_I
      · have hle : dist b.1 S'.center ^ 2 ≤ S'.radius ^ 2 :=
          pow_le_pow_left₀ dist_nonneg (hIn' b.1 hb) 2
        exact mul_nonpos_of_nonneg_of_nonpos (hpos b hb) (sub_nonpos.mpr hle)
      · have hge : S'.radius ^ 2 ≤ dist b.1 S'.center ^ 2 :=
          pow_le_pow_left₀ hr' (hOut' b.1 (Finset.mem_coe.mpr b.2) hb (Finset.notMem_empty _)) 2
        exact mul_nonpos_of_nonpos_of_nonneg (hneg b hb) (sub_nonneg.mpr hge)
    have hsum_nonpos : ∑ b : B, w b * (dist b.1 S'.center ^ 2 - S'.radius ^ 2) ≤ 0 :=
      Finset.sum_nonpos fun b _ ↦ hterm b
    -- Expand `∑ b, w b * dist b S'.center ^ 2 = S.radius ^ 2 + ‖S.center - S'.center‖ ^ 2`
    have hexpand : ∑ b : B, w b * dist b.1 S'.center ^ 2 =
        S.radius ^ 2 + ‖S.center - S'.center‖ ^ 2 := by
      have hpt : ∀ b : B, w b * dist b.1 S'.center ^ 2 =
          w b * (S.radius ^ 2 + ‖S.center - S'.center‖ ^ 2) +
            2 * ⟪w b • (b.1 - S.center), S.center - S'.center⟫ := fun b ↦ by
        have h1 : dist b.1 S'.center ^ 2 = ‖(b.1 - S.center) + (S.center - S'.center)‖ ^ 2 := by
          rw [dist_eq_norm,
            show b.1 - S'.center = (b.1 - S.center) + (S.center - S'.center) by abel]
        have h2 : ‖b.1 - S.center‖ ^ 2 = S.radius ^ 2 := by
          rw [← dist_eq_norm, dist_circumsphereOfFinset hBne hBind b.2]
        rw [h1, norm_add_sq_real, h2, real_inner_smul_left]
        ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hwsum, one_mul, ← Finset.mul_sum,
        ← sum_inner]
      have hzero : ∑ b : B, w b • (b.1 - S.center) = 0 := by
        rw [Finset.sum_congr rfl (fun b _ ↦ smul_sub (w b) b.1 S.center),
          Finset.sum_sub_distrib, hwcomb, ← Finset.sum_smul, hwsum, one_smul, sub_self]
      rw [hzero, inner_zero_left, mul_zero, add_zero]
    have hsum_eq : ∑ b : B, w b * (dist b.1 S'.center ^ 2 - S'.radius ^ 2) =
        S.radius ^ 2 + ‖S.center - S'.center‖ ^ 2 - S'.radius ^ 2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hexpand, ← Finset.sum_mul, hwsum, one_mul]
    rw [hsum_eq] at hsum_nonpos
    have hsq_le : S.radius ^ 2 ≤ S'.radius ^ 2 := by linarith [sq_nonneg ‖S.center - S'.center‖]
    nlinarith

/-- **Section 6 Interval Algorithm Exactness (`main.tex:1174-1185`)**:
Let `ρ ∈ Rho(A)` (`#A_on(ρ) ≥ 2`) be an upper bound of a radius interval in a locally finite set
`A ⊆ ℝ^d` (`d ≥ 1`) in general position, and assume circumcenter general position: no `a ∈ A_on(ρ)`
lies on the circumsphere `S_a` of `A_on(ρ) \ {a}`.
Let `A_I = {a ∈ A_on(ρ) | S_a.radius < dist a S_a.center}` as prescribed at `main.tex:1179-1184`.
Then the vertex `v = (A_in(ρ) ∪ A_I, ∅) ∈ Rho(A)` is the UNIQUE lower bound of the constant-radius
interval of `ρ`: for every face `τ` of `ρ`, `sqRadiusFun A τ = sqRadiusFun A ρ ↔ v.IsFace τ`. -/
theorem intervalAlgorithm_correct {A : Set (EuclideanSpace ℝ (Fin d))} (hd : 1 ≤ d)
    (hA : IsLocallyFinite A) (hgp : InGeneralPosition A)
    {ρ : Rhomboid A} (hub : IsRadiusUpperBound A ρ) (hOn2 : 2 ≤ ρ.aOn.card)
    (hOnInd : AffineIndependent ℝ ((↑) : ρ.aOn → EuclideanSpace ℝ (Fin d)))
    (hCGP : ∀ (a : ρ.aOn),
      have hBane : (ρ.aOn.erase a.1).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem a.2]; omega
      have hBaind : AffineIndependent ℝ ((↑) : ρ.aOn.erase a.1 → EuclideanSpace ℝ (Fin d)) :=
        affineIndependent_erase hOnInd a.1
      dist a.1 (circumsphereOfFinset (ρ.aOn.erase a.1) hBane hBaind).center ≠
        (circumsphereOfFinset (ρ.aOn.erase a.1) hBane hBaind).radius) :
    ∃ (A_I : Finset (EuclideanSpace ℝ (Fin d))) (v : Rhomboid A),
      A_I ⊆ ρ.aOn ∧
      (∀ a : ρ.aOn,
        have hBane : (ρ.aOn.erase a.1).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem a.2]; omega
        have hBaind : AffineIndependent ℝ ((↑) : ρ.aOn.erase a.1 → EuclideanSpace ℝ (Fin d)) :=
          affineIndependent_erase hOnInd a.1
        a.1 ∈ A_I ↔
          (circumsphereOfFinset (ρ.aOn.erase a.1) hBane hBaind).radius <
            dist a.1 (circumsphereOfFinset (ρ.aOn.erase a.1) hBane hBaind).center) ∧
      v.aIn = ρ.aIn ∪ A_I ∧ v.aOn = ∅ ∧ v.IsFace ρ ∧
      ∀ τ : Rhomboid A, τ.IsFace ρ → (sqRadiusFun A τ = sqRadiusFun A ρ ↔ v.IsFace τ) := by
  classical
  have hOnNe : ρ.aOn.Nonempty := Finset.card_pos.mp (by omega)
  let S := circumsphereOfFinset ρ.aOn hOnNe hOnInd
  obtain ⟨w, ⟨hwsum, hwcomb⟩, _⟩ :=
    existsUnique_barycentric_coords hOnInd (circumsphereOfFinset_spec hOnNe hOnInd).1
  let A_I : Finset (EuclideanSpace ℝ (Fin d)) :=
    (ρ.aOn.attach.filter fun a : ρ.aOn ↦
      have hBane : (ρ.aOn.erase a.1).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem a.2]; omega
      have hBaind : AffineIndependent ℝ ((↑) : ρ.aOn.erase a.1 → EuclideanSpace ℝ (Fin d)) :=
        affineIndependent_erase hOnInd a.1
      (circumsphereOfFinset (ρ.aOn.erase a.1) hBane hBaind).radius <
        dist a.1 (circumsphereOfFinset (ρ.aOn.erase a.1) hBane hBaind).center).map
      ⟨Subtype.val, Subtype.val_injective⟩
  have hAI_sub : A_I ⊆ ρ.aOn := fun x hx ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx; exact a.2
  have hAI_spec : ∀ a : ρ.aOn,
      have hBane : (ρ.aOn.erase a.1).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem a.2]; omega
      have hBaind : AffineIndependent ℝ ((↑) : ρ.aOn.erase a.1 → EuclideanSpace ℝ (Fin d)) :=
        affineIndependent_erase hOnInd a.1
      a.1 ∈ A_I ↔
        (circumsphereOfFinset (ρ.aOn.erase a.1) hBane hBaind).radius <
          dist a.1 (circumsphereOfFinset (ρ.aOn.erase a.1) hBane hBaind).center := fun a ↦ by
    constructor
    · intro ha
      obtain ⟨b, hb, hEq⟩ := Finset.mem_map.mp ha
      have hba : b = a := Subtype.ext hEq
      subst hba
      exact (Finset.mem_filter.mp hb).2
    · intro hlt
      exact Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_attach _ a, hlt⟩, rfl⟩
  have hAI_iff : ∀ a : ρ.aOn, a.1 ∈ A_I ↔ 0 < w a := fun a ↦ by
    have hBane : (ρ.aOn.erase a.1).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem a.2]; omega
    have hsign := two_mul_norm_sq_circumcenter_sub_eq hOnNe hOnInd hwsum hwcomb hBane
    exact (hAI_spec a).trans hsign.2.1
  have hw_ne0 : ∀ a : ρ.aOn, w a ≠ 0 := fun a h0 ↦ by
    have hBane : (ρ.aOn.erase a.1).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem a.2]; omega
    have hsign := two_mul_norm_sq_circumcenter_sub_eq hOnNe hOnInd hwsum hwcomb hBane
    exact hCGP a (hsign.2.2.2.mpr h0)
  have hSmallOn : IsSmallestConstrainedSphere (ρ.aOn : Set _) A_I ∅ S := by
    rw [isSmallestConstrainedSphere_circumsphere_iff hOn2 hOnInd hwsum hwcomb hAI_sub]
    exact ⟨fun b hb ↦ ((hAI_iff b).mp hb).le, fun b hb ↦ by
      have hle : w b ≤ 0 := not_lt.mp fun h ↦ hb ((hAI_iff b).mpr h)
      exact hle⟩
  obtain ⟨v, hvIn, hvOn, hvFace, hvInt⟩ :=
    lem_interval_vertex hd hA hgp (Or.inr hOnNe) hub hAI_sub hSmallOn
  refine ⟨A_I, v, hAI_sub, hAI_spec, hvIn, hvOn, hvFace,
    fun τ hτρ ↦ ⟨fun hradEq ↦ ?_, fun hvτ ↦ (hvInt τ hvτ hτρ).2⟩⟩
  -- Converse: if `τ.IsFace ρ` and `sqRadiusFun A τ = sqRadiusFun A ρ`, prove `v.IsFace τ`
  obtain ⟨Sρ, hSρ⟩ := exists_isSmallestConstrainedSphere ρ
  obtain ⟨hOnNe', hOnInd', hSρ_eq⟩ :=
    minSphere_eq_circumsphere_of_isRadiusUpperBound hA hgp (Or.inr hOnNe) hub hSρ
  have hSρ_eq_S : Sρ = S := hSρ_eq
  rw [hSρ_eq_S] at hSρ
  have hS_real : IsRealizingSphere A ρ.aIn ρ.aOn S :=
    isRealizingSphere_of_isRadiusUpperBound hA hub hSρ
  have hp_open : (S.center, ‖S.center‖ ^ 2 - S.radius ^ 2) ∈ arrOpenCell A ρ.aIn ρ.aOn :=
    arrOpenCell_of_isRealizingSphere ρ.aIn_subset ρ.aOn_subset hS_real
  -- `S` is a smallest constrained sphere of `τ`!
  have hS_min_τ : IsSmallestConstrainedSphere A τ.aIn τ.aOn S := by
    obtain ⟨Sτ, hSτ⟩ := exists_isSmallestConstrainedSphere τ
    have hrad_τ : Sτ.radius = S.radius := by
      have h1 := (lem_rhomboid_radius hSτ).1
      have h2 := (lem_rhomboid_radius hSρ).1
      have hsq : Sτ.radius ^ 2 = S.radius ^ 2 := by linarith
      nlinarith [(isConstrainedSphere_iff.mp (isSmallestConstrainedSphere_iff.mp hSτ).1).1,
        circumsphereOfFinset_radius_nonneg hOnNe hOnInd]
    have hS_con_τ : IsConstrainedSphere A τ.aIn τ.aOn S := by
      have hsub := Rhomboid.isFace_iff_arrCell_subset.mp hτρ
      have hp := hsub (arrCell_of_isConstrainedSphere (isSmallestConstrainedSphere_iff.mp hSρ).1)
      have hnonneg : 0 ≤ ‖S.center‖ ^ 2 - (‖S.center‖ ^ 2 - S.radius ^ 2) := by
        linarith [sq_nonneg S.radius]
      have hcon := isConstrainedSphere_of_arrCell hp hnonneg
      have hrad : Real.sqrt (‖S.center‖ ^ 2 - (‖S.center‖ ^ 2 - S.radius ^ 2)) = S.radius := by
        rw [sub_sub_cancel, Real.sqrt_sq (circumsphereOfFinset_radius_nonneg hOnNe hOnInd)]
      rwa [hrad] at hcon
    exact isSmallestConstrainedSphere_iff.mpr ⟨hS_con_τ, fun S' hS' ↦ by
      rw [← hrad_τ]; exact (isSmallestConstrainedSphere_iff.mp hSτ).2 S' hS'⟩
  -- For any `a ∈ ρ.aOn`, moving slightly from `p` toward `p_a` strictly decreases `r²` while
  -- keeping all `ρ.aOn \ {a}` on the sphere and moving `a` outside (if `w a > 0`) or inside (`w a <
  -- 0`)
  have hperturb_drop : ∀ (a : ρ.aOn),
      have hBane : (ρ.aOn.erase a.1).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem a.2]; omega
      (0 < w a → a.1 ∈ τ.aIn ∪ τ.aOn) ∧ (w a < 0 → a.1 ∉ τ.aIn) := by
    intro a
    have hBane : (ρ.aOn.erase a.1).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem a.2]; omega
    have hBaind : AffineIndependent ℝ ((↑) : ρ.aOn.erase a.1 → EuclideanSpace ℝ (Fin d)) :=
      affineIndependent_erase hOnInd a.1
    let S_a := circumsphereOfFinset (ρ.aOn.erase a.1) hBane hBaind
    have hsign := two_mul_norm_sq_circumcenter_sub_eq hOnNe hOnInd hwsum hwcomb hBane
    have hpyth := dist_sq_eq_norm_sq_add_circumradius_sq hBane hBaind
      (fun b hb ↦ dist_circumsphereOfFinset hOnNe hOnInd (Finset.mem_of_mem_erase hb))
    let p : EuclideanSpace ℝ (Fin d) × ℝ := (S.center, ‖S.center‖ ^ 2 - S.radius ^ 2)
    let p_a : EuclideanSpace ℝ (Fin d) × ℝ := (S_a.center, ‖S_a.center‖ ^ 2 - S_a.radius ^ 2)
    obtain ⟨ε₀, hε₀, hpres⟩ := exists_pos_preserve_arrOpenCell_strict hA hp_open (v := p_a - p)
    let ε : ℝ := min ε₀ 1
    have hε_pos : 0 < ε := lt_min hε₀ one_pos
    have hε_le1 : ε ≤ 1 := min_le_right _ _
    have hpr := hpres ε hε_pos (min_le_left _ _)
    let p' : EuclideanSpace ℝ (Fin d) × ℝ := p + ε • (p_a - p)
    have haff_lin : ∀ x : EuclideanSpace ℝ (Fin d),
        tangentAffine x p'.1 - p'.2 =
          (1 - ε) * (tangentAffine x p.1 - p.2) + ε * (tangentAffine x p_a.1 - p_a.2) := fun x ↦ by
      dsimp only [p']
      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Prod.snd_add, Prod.smul_snd,
        Prod.snd_sub, smul_eq_mul, tangentAffine_apply, inner_add_left, real_inner_smul_left,
        inner_sub_left]
      ring
    have hOn_Ba : ∀ b ∈ ρ.aOn.erase a.1, p'.2 = tangentAffine b p'.1 := fun b hb ↦ by
      have h1 : tangentAffine b p.1 - p.2 = 0 := by
        dsimp only [p]
        rw [tangentAffine_eq_norm_sq_sub_dist_sq, dist_comm,
          dist_circumsphereOfFinset hOnNe hOnInd (Finset.mem_of_mem_erase hb)]
        ring
      have h2 : tangentAffine b p_a.1 - p_a.2 = 0 := by
        dsimp only [p_a]
        rw [tangentAffine_eq_norm_sq_sub_dist_sq, dist_comm,
          dist_circumsphereOfFinset hBane hBaind hb]
        ring
      have h0 := haff_lin b
      rw [h1, h2] at h0
      linarith
    have ha_val : tangentAffine a.1 p'.1 - p'.2 =
        ε * (S_a.radius ^ 2 - dist a.1 S_a.center ^ 2) := by
      have h1 : tangentAffine a.1 p.1 - p.2 = 0 := by
        dsimp only [p]
        rw [tangentAffine_eq_norm_sq_sub_dist_sq, dist_comm,
          dist_circumsphereOfFinset hOnNe hOnInd a.2]
        ring
      have h2 : tangentAffine a.1 p_a.1 - p_a.2 = S_a.radius ^ 2 - dist a.1 S_a.center ^ 2 := by
        dsimp only [p_a]; rw [tangentAffine_eq_norm_sq_sub_dist_sq, dist_comm]; ring
      rw [haff_lin a.1, h1, h2]; ring
    have hrad_drop : ‖p'.1‖ ^ 2 - p'.2 =
        S.radius ^ 2 - ε * (2 - ε) * ‖S.center - S_a.center‖ ^ 2 := by
      have hp1_eq : p'.1 = (1 - ε) • S.center + ε • S_a.center := by
        dsimp only [p', p, p_a]; simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub]; module
      have hp2_eq : p'.2 = (1 - ε) * (‖S.center‖ ^ 2 - S.radius ^ 2) +
          ε * (‖S_a.center‖ ^ 2 - S_a.radius ^ 2) := by
        dsimp only [p', p, p_a]; simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        ring
      have hSa_sq : S_a.radius ^ 2 = S.radius ^ 2 - ‖S.center - S_a.center‖ ^ 2 := by
        dsimp only [S, S_a]; linarith [hpyth]
      rw [hp1_eq, hp2_eq, hSa_sq, norm_add_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr hε_le1), Real.norm_of_nonneg hε_pos.le,
        real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
      ring
    have hnonneg' : 0 ≤ ‖p'.1‖ ^ 2 - p'.2 := by
      obtain ⟨b₀, hb₀⟩ := hBane
      have hEq := hOn_Ba b₀ hb₀
      rw [tangentAffine_eq_norm_sq_sub_dist_sq] at hEq
      nlinarith [dist_nonneg (x := p'.1) (y := b₀)]
    have hc_ne : S.center ≠ S_a.center := by
      intro hEq
      have h0 : w a = 0 := by
        have := hsign.1
        rw [hEq, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at this
        have hne : dist a.1 S_a.center ^ 2 - S_a.radius ^ 2 ≠ 0 := fun h ↦ hCGP a (by
          nlinarith [dist_nonneg (x := a.1) (y := S_a.center),
            circumsphereOfFinset_radius_nonneg hBane hBaind])
        exact (mul_eq_zero.mp this.symm).resolve_right hne
      exact hw_ne0 a h0
    have hstrict_lt : ‖p'.1‖ ^ 2 - p'.2 < S.radius ^ 2 := by
      have hnorm_pos : 0 < ‖S.center - S_a.center‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hc_ne))
      have hcoeff : 0 < ε * (2 - ε) := mul_pos hε_pos (by linarith)
      nlinarith
    have hface' := Rhomboid.isFace_iff.mp hτρ
    constructor
    · intro hwa_pos
      by_contra haNotU
      have hgt_a : S_a.radius < dist a.1 S_a.center := hsign.2.1.mpr hwa_pos
      have ha_le : tangentAffine a.1 p'.1 ≤ p'.2 := by
        have : S_a.radius ^ 2 - dist a.1 S_a.center ^ 2 < 0 := by
          nlinarith [dist_nonneg (x := a.1) (y := S_a.center),
            circumsphereOfFinset_radius_nonneg hBane hBaind]
        nlinarith [ha_val]
      have hp'_τ : p' ∈ arrCell A τ.aIn τ.aOn := by
        rw [mem_arrCell_iff]
        refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hxA hx1 hx2 ↦ ?_⟩
        · by_cases hxIn : x ∈ ρ.aIn
          · exact (hpr.1 x hxIn).le
          · have hxOn : x ∈ ρ.aOn :=
              (Finset.mem_union.mp (hface'.2 (Finset.mem_union_left _ hx))).resolve_left hxIn
            have hne : x ≠ a.1 := fun h ↦ haNotU (Finset.mem_union_left _ (h ▸ hx))
            exact (hOn_Ba x (Finset.mem_erase.mpr ⟨hne, hxOn⟩)).le
        · have hxOn : x ∈ ρ.aOn := by
            have hxU : x ∈ ρ.aIn ∪ ρ.aOn := hface'.2 (Finset.mem_union_right _ hx)
            refine (Finset.mem_union.mp hxU).resolve_left fun hxIn ↦ ?_
            exact Finset.disjoint_left.mp τ.disjoint_in_on (hface'.1 hxIn) hx
          have hne : x ≠ a.1 := fun h ↦ haNotU (Finset.mem_union_right _ (h ▸ hx))
          exact hOn_Ba x (Finset.mem_erase.mpr ⟨hne, hxOn⟩)
        · by_cases hxOn : x ∈ ρ.aOn
          · by_cases hEq : x = a.1
            · exact hEq ▸ ha_le
            · exact (hOn_Ba x (Finset.mem_erase.mpr ⟨hEq, hxOn⟩)).ge
          · have hxNotIn : x ∉ ρ.aIn := fun h ↦ hx1 (hface'.1 h)
            exact (hpr.2 x hxA hxNotIn hxOn).le
      have hS' := isConstrainedSphere_of_arrCell hp'_τ hnonneg'
      have hmin := (isSmallestConstrainedSphere_iff.mp hS_min_τ).2 _ hS'
      have hsq := pow_le_pow_left₀ (circumsphereOfFinset_radius_nonneg hOnNe hOnInd) hmin 2
      rw [Real.sq_sqrt hnonneg'] at hsq
      linarith
    · intro hwa_neg haIn_τ
      have hlt_a : dist a.1 S_a.center < S_a.radius := hsign.2.2.1.mpr hwa_neg
      have ha_ge : p'.2 ≤ tangentAffine a.1 p'.1 := by
        have : 0 < S_a.radius ^ 2 - dist a.1 S_a.center ^ 2 := by
          nlinarith [dist_nonneg (x := a.1) (y := S_a.center),
            circumsphereOfFinset_radius_nonneg hBane hBaind]
        nlinarith [ha_val]
      have hp'_τ : p' ∈ arrCell A τ.aIn τ.aOn := by
        rw [mem_arrCell_iff]
        refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hxA hx1 hx2 ↦ ?_⟩
        · by_cases hxIn : x ∈ ρ.aIn
          · exact (hpr.1 x hxIn).le
          · have hxOn : x ∈ ρ.aOn :=
              (Finset.mem_union.mp (hface'.2 (Finset.mem_union_left _ hx))).resolve_left hxIn
            by_cases hEq : x = a.1
            · exact hEq ▸ ha_ge
            · exact (hOn_Ba x (Finset.mem_erase.mpr ⟨hEq, hxOn⟩)).le
        · have hxOn : x ∈ ρ.aOn := by
            have hxU : x ∈ ρ.aIn ∪ ρ.aOn := hface'.2 (Finset.mem_union_right _ hx)
            refine (Finset.mem_union.mp hxU).resolve_left fun hxIn ↦ ?_
            exact Finset.disjoint_left.mp τ.disjoint_in_on (hface'.1 hxIn) hx
          have hne : x ≠ a.1 := fun h ↦
            Finset.disjoint_left.mp τ.disjoint_in_on haIn_τ (h ▸ hx)
          exact hOn_Ba x (Finset.mem_erase.mpr ⟨hne, hxOn⟩)
        · by_cases hxOn : x ∈ ρ.aOn
          · have hne : x ≠ a.1 := fun h ↦ hx1 (h ▸ haIn_τ)
            exact (hOn_Ba x (Finset.mem_erase.mpr ⟨hne, hxOn⟩)).ge
          · have hxNotIn : x ∉ ρ.aIn := fun h ↦ hx1 (hface'.1 h)
            exact (hpr.2 x hxA hxNotIn hxOn).le
      have hS' := isConstrainedSphere_of_arrCell hp'_τ hnonneg'
      have hmin := (isSmallestConstrainedSphere_iff.mp hS_min_τ).2 _ hS'
      have hsq := pow_le_pow_left₀ (circumsphereOfFinset_radius_nonneg hOnNe hOnInd) hmin 2
      rw [Real.sq_sqrt hnonneg'] at hsq
      linarith
  -- Deduce `v.IsFace τ`, i.e., `τ.aIn ⊆ ρ.aIn ∪ A_I` and `ρ.aIn ∪ A_I ⊆ τ.aIn ∪ τ.aOn`
  have hface' := Rhomboid.isFace_iff.mp hτρ
  rw [Rhomboid.isFace_iff, hvIn, hvOn, Finset.union_empty]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hxIn : x ∈ ρ.aIn
    · exact Finset.mem_union_left _ hxIn
    · have hxOn : x ∈ ρ.aOn :=
        (Finset.mem_union.mp (hface'.2 (Finset.mem_union_left _ hx))).resolve_left hxIn
      refine Finset.mem_union_right _ ((hAI_iff ⟨x, hxOn⟩).mpr ?_)
      rcases lt_trichotomy (w ⟨x, hxOn⟩) 0 with hneg | h0 | hpos
      · exact absurd hx ((hperturb_drop ⟨x, hxOn⟩).2 hneg)
      · exact absurd h0 (hw_ne0 ⟨x, hxOn⟩)
      · exact hpos
  · rcases Finset.mem_union.mp hx with hxIn | hxAI
    · exact Finset.mem_union_left _ (hface'.1 hxIn)
    · have hxOn : x ∈ ρ.aOn := hAI_sub hxAI
      exact (hperturb_drop ⟨x, hxOn⟩).1 ((hAI_iff ⟨x, hxOn⟩).mp hxAI)

/-- Every top-dimensional `(d + 1)`-rhomboid in general position is an upper bound of a radius
interval (`main.tex:1188`). -/
theorem topRhomboid_isRadiusUpperBound {A : Set (EuclideanSpace ℝ (Fin d))}
    (hgp : InGeneralPosition A) {ρ : Rhomboid A} (hdim : ρ.dim = d + 1) :
    IsRadiusUpperBound A ρ := by
  rw [isRadiusUpperBound_iff]
  intro ρ' hface _
  have hface' := Rhomboid.isFace_iff.mp hface
  have hle_dim : ρ.dim ≤ ρ'.dim := by
    have h1 := Finset.card_le_card hface'.1
    have h2 := Finset.card_le_card hface'.2
    rw [Finset.card_union_of_disjoint ρ.disjoint_in_on,
      Finset.card_union_of_disjoint ρ'.disjoint_in_on] at h2
    rw [Rhomboid.dim_eq, Rhomboid.dim_eq]
    omega
  have hdim' : ρ'.dim = d + 1 := le_antisymm (ρ'.dim_le_add_one hgp) (hdim ▸ hle_dim)
  have hInEq : ρ'.aIn = ρ.aIn := by
    have hcard_u := Finset.card_le_card hface'.2
    rw [Finset.card_union_of_disjoint ρ.disjoint_in_on,
      Finset.card_union_of_disjoint ρ'.disjoint_in_on] at hcard_u
    rw [Rhomboid.dim_eq] at hdim hdim'
    exact Finset.eq_of_subset_of_card_le hface'.1 (by omega)
  have hUEq : ρ.aIn ∪ ρ.aOn = ρ'.aIn ∪ ρ'.aOn := by
    refine Finset.eq_of_subset_of_card_le hface'.2 ?_
    rw [Finset.card_union_of_disjoint ρ.disjoint_in_on,
      Finset.card_union_of_disjoint ρ'.disjoint_in_on, hInEq]
    rw [Rhomboid.dim_eq] at hdim hdim'
    omega
  have hOnEq : ρ'.aOn = ρ.aOn := by
    ext x
    constructor
    · intro hx
      have hxU : x ∈ ρ.aIn ∪ ρ.aOn := hUEq ▸ Finset.mem_union_right _ hx
      exact (Finset.mem_union.mp hxU).resolve_left
        (hInEq ▸ Finset.disjoint_right.mp ρ'.disjoint_in_on hx)
    · intro hx
      have hxU : x ∈ ρ'.aIn ∪ ρ'.aOn := hUEq.symm ▸ Finset.mem_union_right _ hx
      exact (Finset.mem_union.mp hxU).resolve_left
        (hInEq.symm ▸ Finset.disjoint_right.mp ρ.disjoint_in_on hx)
  exact Rhomboid.ext hInEq hOnEq

/-- Decreasing-dimension marking invariant (`main.tex:1186-1192`): in general position, if a
rhomboid `ρ ∈ Rho(A)` does not belong to the constant-radius interval of any strictly
higher-dimensional radius upper bound `ρ'`, then `ρ` itself is a radius upper bound. -/
theorem isRadiusUpperBound_of_not_in_higher_interval {A : Set (EuclideanSpace ℝ (Fin d))}
    (hgp : InGeneralPosition A) (ρ : Rhomboid A)
    (hnot : ¬ ∃ ρ' : Rhomboid A, ρ.dim < ρ'.dim ∧ IsRadiusUpperBound A ρ' ∧
      ρ.IsFace ρ' ∧ sqRadiusFun A ρ = sqRadiusFun A ρ') :
    IsRadiusUpperBound A ρ := by
  -- Strong induction on `n = d + 1 - ρ.dim`
  have hstrong : ∀ n : ℕ, ∀ τ : Rhomboid A, d + 1 - τ.dim ≤ n →
      (¬ ∃ ρ' : Rhomboid A, τ.dim < ρ'.dim ∧ IsRadiusUpperBound A ρ' ∧
        τ.IsFace ρ' ∧ sqRadiusFun A τ = sqRadiusFun A ρ') →
      IsRadiusUpperBound A τ := by
    intro n
    induction n with
    | zero =>
      intro τ hle _
      have hdim_le := τ.dim_le_add_one hgp
      exact topRhomboid_isRadiusUpperBound hgp (by omega)
    | succ n ih =>
      intro τ hle hnotτ
      rw [isRadiusUpperBound_iff]
      intro τ₁ hface hrad
      by_contra hne
      have hlt : τ.dim < τ₁.dim := by
        have hface' := Rhomboid.isFace_iff.mp hface
        have h1 := Finset.card_le_card hface'.1
        have h2 := Finset.card_le_card hface'.2
        rw [Finset.card_union_of_disjoint τ.disjoint_in_on,
          Finset.card_union_of_disjoint τ₁.disjoint_in_on] at h2
        rw [Rhomboid.dim_eq, Rhomboid.dim_eq]
        by_contra hge
        have hEqDim : τ.aOn.card = τ₁.aOn.card := by omega
        have hInEq : τ₁.aIn = τ.aIn := Finset.eq_of_subset_of_card_le hface'.1 (by omega)
        have hUEq : τ.aIn ∪ τ.aOn = τ₁.aIn ∪ τ₁.aOn :=
          Finset.eq_of_subset_of_card_le hface'.2 (by
            rw [Finset.card_union_of_disjoint τ.disjoint_in_on,
              Finset.card_union_of_disjoint τ₁.disjoint_in_on, hInEq, hEqDim])
        have hOnEq : τ₁.aOn = τ.aOn := by
          ext x
          exact ⟨fun hx ↦ (Finset.mem_union.mp (hUEq ▸ Finset.mem_union_right _ hx)).resolve_left
              (hInEq ▸ Finset.disjoint_right.mp τ₁.disjoint_in_on hx),
            fun hx ↦ (Finset.mem_union.mp (hUEq.symm ▸ Finset.mem_union_right _ hx)).resolve_left
              (hInEq.symm ▸ Finset.disjoint_right.mp τ.disjoint_in_on hx)⟩
        exact hne (Rhomboid.ext hInEq hOnEq)
      by_cases hub₁ : IsRadiusUpperBound A τ₁
      · exact hnotτ ⟨τ₁, hlt, hub₁, hface, hrad.symm⟩
      · have hex : ∃ ρ' : Rhomboid A, τ₁.dim < ρ'.dim ∧ IsRadiusUpperBound A ρ' ∧
            τ₁.IsFace ρ' ∧ sqRadiusFun A τ₁ = sqRadiusFun A ρ' := by
          by_contra hno
          exact hub₁ (ih τ₁ (by omega) hno)
        obtain ⟨ρ', hlt', hub', hface', hrad'⟩ := hex
        have htrans : τ.IsFace ρ' := by
          have hf1 := Rhomboid.isFace_iff.mp hface
          have hf2 := Rhomboid.isFace_iff.mp hface'
          exact Rhomboid.isFace_iff.mpr ⟨hf2.1.trans hf1.1, hf1.2.trans hf2.2⟩
        exact hnotτ ⟨ρ', lt_trans hlt hlt', hub', htrans, by linarith⟩
  exact hstrong (d + 1 - ρ.dim) ρ (le_refl _) hnot

/-- Counterexample showing circumcenter general position (`∀ a ∈ A_on(ρ), a ∉ S_a`) is genuinely
needed for Section 6's interval algorithm (`main.tex:1174-1185`): on the right triangle
`A = {(0, 0), (2, 0), (0, 2)} ⊂ ℝ²`, `A` satisfies affine and spherical general position, yet
`ρ = (∅, A)` has two DISTINCT vertices `v₁ = ({(2, 0), (0, 2)}, ∅)` and `v₂ = (A, ∅)` with the
same smallest constrained sphere `S_min(ρ) = ⟨(1, 1), √2⟩` and `sqRadiusFun = 2`. -/
theorem counterexample_right_triangle_nonunique_interval_vertex :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 2))) (ρ v₁ v₂ : Rhomboid A)
      (S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))),
      IsLocallyFinite A ∧ InGeneralPosition A ∧ IsRadiusUpperBound A ρ ∧
      v₁.aOn = ∅ ∧ v₂.aOn = ∅ ∧ v₁ ≠ v₂ ∧ v₁.IsFace ρ ∧ v₂.IsFace ρ ∧
      IsSmallestConstrainedSphere A ρ.aIn ρ.aOn S ∧
      IsSmallestConstrainedSphere A v₁.aIn v₁.aOn S ∧
      IsSmallestConstrainedSphere A v₂.aIn v₂.aOn S ∧
      sqRadiusFun A v₁ = sqRadiusFun A ρ ∧ sqRadiusFun A v₂ = sqRadiusFun A ρ := by
  classical
  let p0 : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 0]
  let p2 : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 2]
  have h01 : p0 ≠ p1 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num [p0, p1] at this
  have h02 : p0 ≠ p2 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h; norm_num [p0, p2] at this
  have h12 : p1 ≠ p2 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num [p1, p2] at this
  let Af : Finset (EuclideanSpace ℝ (Fin 2)) := {p0, p1, p2}
  let A : Set (EuclideanSpace ℝ (Fin 2)) := Af
  let c : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
  let S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨c, Real.sqrt 2⟩
  have hdist_eq : ∀ x ∈ Af, dist x c = Real.sqrt 2 := by
    intro x hx
    simp only [Af, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
    · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp [p0, p1, p2, c, Real.dist_eq]
      norm_num
  -- Affine independence of `Af`
  have hp0_mem : p0 ∈ Af := by simp only [Af, Finset.mem_insert, true_or]
  have hp1_mem : p1 ∈ Af := by simp only [Af, Finset.mem_insert, true_or, or_true]
  have hp2_mem : p2 ∈ Af := by simp only [Af, Finset.mem_insert, Finset.mem_singleton, or_true]
  have hAf_ind : AffineIndependent ℝ ((↑) : Af → EuclideanSpace ℝ (Fin 2)) := by
    rw [affineIndependent_iff_of_fintype]
    intro w hwsum hwvsub
    let q0 : Af := ⟨p0, hp0_mem⟩
    let q1 : Af := ⟨p1, hp1_mem⟩
    let q2 : Af := ⟨p2, hp2_mem⟩
    have hq01 : q0 ≠ q1 := fun h ↦ h01 (congrArg Subtype.val h)
    have hq02 : q0 ≠ q2 := fun h ↦ h02 (congrArg Subtype.val h)
    have hq12 : q1 ≠ q2 := fun h ↦ h12 (congrArg Subtype.val h)
    have huniv : (Finset.univ : Finset Af) = {q0, q1, q2} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff, q0, q1, q2]
      simpa only [Af, Finset.mem_insert, Finset.mem_singleton] using hx
    have hq0_not : q0 ∉ ({q1, q2} : Finset Af) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hq01, hq02⟩
    have h0 : w q0 + w q1 + w q2 = 0 := by
      rw [huniv, Finset.sum_insert hq0_not, Finset.sum_pair hq12] at hwsum
      linarith
    have h1 : w q0 • p0 + w q1 • p1 + w q2 • p2 = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hwsum 0] at hwvsub
      simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero] at hwvsub
      rw [huniv, Finset.sum_insert hq0_not, Finset.sum_pair hq12] at hwvsub
      dsimp only [q0, q1, q2] at hwvsub
      rwa [add_assoc]
    have hc0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h1
    have hc1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, p0, p1, p2,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
    intro ⟨x, hx⟩
    simp only [Af, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
  have hAf_card : Af.card = 3 := by
    dsimp only [Af]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩),
      Finset.card_pair h12]
  have hgp : InGeneralPosition A := by
    rw [inGeneralPosition_iff]
    refine ⟨fun B hBA _ ↦ ?_,
      EuclideanSpace.inSphericalGeneralPosition_iff.mpr fun T hTA _ ↦ ?_⟩
    · exact affineIndependent_of_subset hAf_ind (fun x hx ↦ Finset.mem_coe.mp (hBA hx))
    · have hsub : T ⊆ Af := fun x hx ↦ Finset.mem_coe.mp (hTA hx)
      calc T.card ≤ Af.card := Finset.card_le_card hsub
        _ = 2 + 1 := by omega
  -- Construct `ρ = (∅, Af)`, `v₁ = ({p1, p2}, ∅)`, and `v₂ = (Af, ∅)`
  have hreal_ρ : IsRealizedBySphere A ∅ Af := by
    rw [isRealizedBySphere_iff]
    refine ⟨S, isRealizingSphere_iff.mpr ⟨Real.sqrt_nonneg 2, fun x hx ↦ ?_⟩⟩
    have hx' : x ∈ Af := Finset.mem_coe.mp hx
    have hd := hdist_eq x hx'
    exact ⟨⟨fun h ↦ by linarith, fun h ↦ absurd h (Finset.notMem_empty _)⟩,
      ⟨fun _ ↦ hx', fun _ ↦ hd⟩⟩
  let ρ : Rhomboid A := ⟨∅, Af, by simp, Set.Subset.rfl, Finset.disjoint_empty_left Af, hreal_ρ⟩
  have hρ_dim : ρ.dim = 2 + 1 := by rw [Rhomboid.dim_eq]; exact hAf_card
  have hρ_ub : IsRadiusUpperBound A ρ := topRhomboid_isRadiusUpperBound hgp hρ_dim
  have hAlf : IsLocallyFinite A := isLocallyFinite_finset Af
  have hsub1 : ({p1, p2} : Finset _) ⊆ ρ.aOn := by
    intro x hx; simp [ρ, Af] at hx ⊢; tauto
  obtain ⟨v₁, hv₁In, hv₁On, hv₁Face⟩ :=
    ρ.exists_face_of_partition (by norm_num) hAlf hgp hsub1 (Finset.empty_subset _)
      (Finset.disjoint_empty_right _)
  obtain ⟨v₂, hv₂In, hv₂On, hv₂Face⟩ :=
    ρ.exists_face_of_partition (by norm_num) hAlf hgp Finset.Subset.rfl (Finset.empty_subset _)
      (Finset.disjoint_empty_right _)
  have hv₁_ne_v₂ : v₁ ≠ v₂ := by
    intro hEq
    have hInEq : v₁.aIn = v₂.aIn := congrArg Rhomboid.aIn hEq
    rw [hv₁In, hv₂In] at hInEq
    have hp0_mem : p0 ∈ (∅ ∪ ({p1, p2} : Finset _)) := by
      rw [hInEq]; simp [ρ, Af]
    simp [h01, h02] at hp0_mem
  -- Check `S` is a smallest constrained sphere of `ρ`, `v₁`, and `v₂` (via diameter `dist p1 p2 =
  -- 2√2`)
  have hdist12 : dist p1 p2 ^ 2 = 8 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    simp [p1, p2, Real.dist_eq]; norm_num
  have hrad_ge : ∀ S' : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
      dist p1 S'.center ≤ S'.radius → dist p2 S'.center ≤ S'.radius → S.radius ≤ S'.radius := by
    intro S' h1 h2
    have htri : dist p1 p2 ≤ dist p1 S'.center + dist S'.center p2 := dist_triangle _ _ _
    rw [dist_comm S'.center p2] at htri
    have hle : dist p1 p2 ≤ 2 * S'.radius := by linarith
    have hsq : dist p1 p2 ^ 2 ≤ (2 * S'.radius) ^ 2 := pow_le_pow_left₀ dist_nonneg hle 2
    have hR2 : S.radius ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hr'_nonneg : 0 ≤ S'.radius := le_trans dist_nonneg h1
    nlinarith [Real.sqrt_nonneg 2]
  have hS_ρ : IsSmallestConstrainedSphere A ρ.aIn ρ.aOn S := by
    rw [isSmallestConstrainedSphere_iff]
    refine ⟨isConstrainedSphere_iff.mpr ⟨Real.sqrt_nonneg 2, by simp [ρ],
      fun x hx ↦ hdist_eq x hx, fun x hx _ hxOn ↦ absurd (Finset.mem_coe.mp hx) hxOn⟩,
      fun S' hS' ↦ ?_⟩
    have hS'c := isConstrainedSphere_iff.mp hS'
    exact hrad_ge S' (hS'c.2.2.1 p1 (by simp [ρ, Af])).le (hS'c.2.2.1 p2 (by simp [ρ, Af])).le
  have hS_v₁ : IsSmallestConstrainedSphere A v₁.aIn v₁.aOn S := by
    rw [isSmallestConstrainedSphere_iff]
    refine ⟨isConstrainedSphere_iff.mpr ⟨Real.sqrt_nonneg 2,
      fun x hx ↦ (hdist_eq x (Finset.mem_coe.mp (v₁.aIn_subset hx))).le,
      fun _ h ↦ absurd (hv₁On ▸ h) (Finset.notMem_empty _),
      fun x hx _ _ ↦ (hdist_eq x (Finset.mem_coe.mp hx)).ge⟩, fun S' hS' ↦ ?_⟩
    have hS'c := isConstrainedSphere_iff.mp hS'
    exact hrad_ge S' (hS'c.2.1 p1 (by rw [hv₁In]; simp)) (hS'c.2.1 p2 (by rw [hv₁In]; simp))
  have hS_v₂ : IsSmallestConstrainedSphere A v₂.aIn v₂.aOn S := by
    rw [isSmallestConstrainedSphere_iff]
    refine ⟨isConstrainedSphere_iff.mpr ⟨Real.sqrt_nonneg 2,
      fun x hx ↦ (hdist_eq x (Finset.mem_coe.mp (v₂.aIn_subset hx))).le,
      fun _ h ↦ absurd (hv₂On ▸ h) (Finset.notMem_empty _),
      fun x hx _ _ ↦ (hdist_eq x (Finset.mem_coe.mp hx)).ge⟩, fun S' hS' ↦ ?_⟩
    have hS'c := isConstrainedSphere_iff.mp hS'
    exact hrad_ge S' (hS'c.2.1 p1 (by rw [hv₂In]; simp [ρ, Af]))
      (hS'c.2.1 p2 (by rw [hv₂In]; simp [ρ, Af]))
  exact ⟨A, ρ, v₁, v₂, S, hAlf, hgp, hρ_ub, hv₁On, hv₂On, hv₁_ne_v₂, hv₁Face, hv₂Face,
    hS_ρ, hS_v₁, hS_v₂, by rw [(lem_rhomboid_radius hS_v₁).1, (lem_rhomboid_radius hS_ρ).1],
    by rw [(lem_rhomboid_radius hS_v₂).1, (lem_rhomboid_radius hS_ρ).1]⟩

end IntervalAlgorithm

end Papers.arxiv_2011_03617
