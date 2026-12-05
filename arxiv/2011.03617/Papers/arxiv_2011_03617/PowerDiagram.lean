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

public import Papers.arxiv_2011_03617.VertexTheorem

/-!
# Aurenhammer's Power Diagram Equivalence

This module formalizes Aurenhammer's lifting / Laguerre power-diagram reduction for order-`k`
Voronoi tessellations used in Sections 3 and 4 (`main.tex:448-458, 722-727`) of Herbert
Edelsbrunner and Georg Osang, *"A Simple Algorithm for Higher-order Delaunay Mosaics and Alpha
Shapes"* (`arXiv:2011.03617`).

## Main results

* `exists_isOrderKVertex_mem_orderVoronoiDomain`: for every locally finite `A ⊆ ℝ^d`,
  `1 ≤ k ≤ #A`, and `x ∈ ℝ^d`, there exists an order-`k` Delaunay vertex `Q` with
  `x ∈ orderVoronoiDomain A Q`.
* `weightedVoronoiCell_barycenter_eq_orderVoronoiDomain`: the closed Laguerre weighted Voronoi
  cell of `(barycenter Q, barycenterWeight Q)` over `V(Del_k(A))` equals `orderVoronoiDomain A Q`.
-/

open scoped RealInnerProductSpace

public section

namespace Papers.arxiv_2011_03617

section PowerDiagram

variable {d : ℕ}

/-- Given finitely many nonzero vectors `W ⊆ ℝ^d`, there exists `v ∈ ℝ^d` not orthogonal to any
vector in `W`. -/
private lemma exists_not_orthogonal_finset (W : Finset (EuclideanSpace ℝ (Fin d)))
    (hW : ∀ w ∈ W, w ≠ 0) :
    ∃ v : EuclideanSpace ℝ (Fin d), ∀ w ∈ W, ⟪v, w⟫ ≠ 0 := by
  classical
  induction W using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert w W hw ih =>
    have hw_ne : w ≠ 0 := hW w (Finset.mem_insert_self w W)
    obtain ⟨v, hv⟩ := ih fun u hu ↦ hW u (Finset.mem_insert_of_mem hu)
    let bad : Finset ℝ := (insert w W).image fun u ↦ -⟪v, u⟫ / ⟪w, u⟫
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨v + t • w, fun u hu heq ↦ ?_⟩
    rw [inner_add_left, real_inner_smul_left] at heq
    by_cases hwu : ⟪w, u⟫ = 0
    · rw [hwu, mul_zero, add_zero] at heq
      rcases Finset.mem_insert.mp hu with rfl | huW
      · exact hw_ne (inner_self_eq_zero.mp hwu)
      · exact hv u huW heq
    · apply ht
      refine Finset.mem_image.mpr ⟨u, hu, ?_⟩
      field_simp [hwu]
      linarith

/-- For every locally finite `A ⊆ ℝ^d`, `1 ≤ k ≤ #A`, and `x ∈ ℝ^d`, there exists an order-`k`
Delaunay vertex `Q` whose order-`k` Voronoi domain contains `x`. -/
theorem exists_isOrderKVertex_mem_orderVoronoiDomain {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsLocallyFinite A) {k : ℕ} (hk : 1 ≤ k) (hAcard : (k : ℕ∞) ≤ A.encard)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ Q : Finset (EuclideanSpace ℝ (Fin d)),
      IsOrderKVertex A k Q ∧ x ∈ orderVoronoiDomain A Q := by
  classical
  -- Pick `k` points `T ⊆ A` to bound a ball containing the `k` nearest points to `x`
  have hT_ex : ∃ T : Finset (EuclideanSpace ℝ (Fin d)), (T : Set _) ⊆ A ∧ T.card = k := by
    by_cases hfin : A.Finite
    · have hle : k ≤ hfin.toFinset.card := by
        rw [← ENat.natCast_le_natCast, ← Set.encard_coe_eq_coe_finsetCard,
          Set.Finite.coe_toFinset]
        exact hAcard
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
      exact ⟨T, fun a ha ↦ hfin.mem_toFinset.mp (hTsub ha), hTcard⟩
    · exact Set.Infinite.exists_subset_card_eq hfin k
  obtain ⟨T, hTA, hTcard⟩ := hT_ex
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  let R : ℝ := T.sup' hTne (fun a ↦ dist x a) + 1
  have hfin : (A ∩ Metric.closedBall x R).Finite := hA.finite_of_subset_closedBall x R
  let S : Finset (EuclideanSpace ℝ (Fin d)) := hfin.toFinset
  have hTS : T ⊆ S := by
    intro a ha
    refine hfin.mem_toFinset.mpr ⟨hTA ha, ?_⟩
    rw [Metric.mem_closedBall, dist_comm]
    have hle : dist x a ≤ T.sup' hTne (fun b ↦ dist x b) := Finset.le_sup' (fun b ↦ dist x b) ha
    dsimp only [R]; linarith
  have hSA : (S : Set _) ⊆ A := fun a ha ↦ (hfin.mem_toFinset.mp ha).1
  -- Choose a perturbation direction `v` breaking all bisector ties among points of `S`
  let pairs : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    (S ×ˢ S).filter fun p ↦ p.1 ≠ p.2
  let diffs : Finset (EuclideanSpace ℝ (Fin d)) := pairs.image fun p ↦ p.2 - p.1
  have hdiffs_ne : ∀ w ∈ diffs, w ≠ 0 := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    exact sub_ne_zero.mpr (Finset.mem_filter.mp hp).2.symm
  obtain ⟨v, hv⟩ := exists_not_orthogonal_finset diffs hdiffs_ne
  let roots : Finset ℝ :=
    pairs.image fun p ↦ (dist x p.2 ^ 2 - dist x p.1 ^ 2) / (2 * ⟪v, p.2 - p.1⟫)
  let posRoots : Finset ℝ := roots.filter (0 < ·)
  let bound₁ : ℝ := 1 / (4 * (‖v‖ + 1))
  let ε : ℝ := if h : posRoots.Nonempty then min bound₁ (posRoots.inf' h id) else bound₁
  have hbound₁_pos : 0 < bound₁ := by positivity
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with h
    · exact lt_min hbound₁_pos ((Finset.lt_inf'_iff h).mpr fun r hr ↦ (Finset.mem_filter.mp hr).2)
    · exact hbound₁_pos
  have hε_le_bound : ε ≤ bound₁ := by
    dsimp only [ε]; split_ifs; exacts [min_le_left _ _, le_refl _]
  have hε_lt_root : ∀ r ∈ posRoots, ε ≤ r := by
    intro r hr
    dsimp only [ε]
    rw [dite_eq_left ⟨r, hr⟩]
    exact le_trans (min_le_right _ _) (Finset.inf'_le id hr)
  -- For `t ∈ (0, ε)`, `y = x + t • v` has pairwise distinct distances to `S` and `T` closer than `A
  -- \ S`
  have hstep_good : ∀ t : ℝ, 0 < t → t < ε →
      ∃ Q ∈ S.powersetCard k, IsOrderKVertex A k Q ∧ x + t • v ∈ orderVoronoiDomain A Q := by
    intro t ht0 htε
    let y : EuclideanSpace ℝ (Fin d) := x + t • v
    have hxy_lt : ‖t • v‖ < 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      have h1 : t < 1 / (4 * (‖v‖ + 1)) := lt_of_lt_of_le htε hε_le_bound
      have hden : 0 < 4 * (‖v‖ + 1) := by positivity
      have h2 : t * (4 * (‖v‖ + 1)) < 1 := (lt_div_iff₀ hden).mp h1
      nlinarith [norm_nonneg v]
    have hdist_xy : dist y x < 1 / 4 := by
      rw [dist_eq_norm, show y - x = t • v by dsimp only [y]; abel]
      exact hxy_lt
    have hT_close : ∀ a ∈ T, dist y a < R - 3 / 4 := by
      intro a ha
      have htri : dist y a ≤ dist y x + dist x a := dist_triangle y x a
      have hle : dist x a ≤ T.sup' hTne (fun b ↦ dist x b) :=
        Finset.le_sup' (fun b ↦ dist x b) ha
      dsimp only [R]; linarith
    have hout_far : ∀ b ∈ A, b ∉ S → R - 1 / 4 < dist y b := by
      intro b hbA hbS
      have hgt : R < dist x b := by
        by_contra hle
        rw [not_lt] at hle
        apply hbS
        exact hfin.mem_toFinset.mpr ⟨hbA, by rw [Metric.mem_closedBall, dist_comm]; exact hle⟩
      have htri : dist x b ≤ dist x y + dist y b := dist_triangle x y b
      rw [dist_comm x y] at htri
      linarith
    have hdist_inj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → dist y a ≠ dist y b := by
      intro a ha b hb hab hEq
      have hp : (a, b) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
      have hne0 : ⟪v, b - a⟫ ≠ 0 := hv (b - a) (Finset.mem_image.mpr ⟨(a, b), hp, rfl⟩)
      have hsq : dist y a ^ 2 = dist y b ^ 2 := by rw [hEq]
      have hid : dist y a ^ 2 - dist y b ^ 2 =
          dist x a ^ 2 - dist x b ^ 2 + 2 * t * ⟪v, b - a⟫ := by
        dsimp only [y]
        simp only [dist_eq_norm, norm_sub_sq_real, norm_add_sq_real, inner_add_left,
          real_inner_smul_left, inner_sub_right]
        ring
      have hroot : t = (dist x b ^ 2 - dist x a ^ 2) / (2 * ⟪v, b - a⟫) := by
        have h2ne : 2 * ⟪v, b - a⟫ ≠ 0 := mul_ne_zero two_ne_zero hne0
        field_simp [h2ne]
        linarith
      have hmem_pos : t ∈ posRoots :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a, b), hp, hroot.symm⟩, ht0⟩
      linarith [hε_lt_root t hmem_pos]
    -- Choose `Q ∈ S.powersetCard k` minimizing `∑ a ∈ Q, dist y a`
    have hpow_ne : (S.powersetCard k).Nonempty :=
      ⟨T, Finset.mem_powersetCard.mpr ⟨hTS, hTcard⟩⟩
    obtain ⟨Q, hQmem, hQmin⟩ :=
      Finset.exists_min_image (S.powersetCard k) (fun P ↦ ∑ a ∈ P, dist y a) hpow_ne
    have hQS : Q ⊆ S := (Finset.mem_powersetCard.mp hQmem).1
    have hQcard : Q.card = k := (Finset.mem_powersetCard.mp hQmem).2
    have hQ_lt_S : ∀ q ∈ Q, ∀ b ∈ S, b ∉ Q → dist y q < dist y b := by
      intro q hq b hbS hbQ
      let Q' : Finset (EuclideanSpace ℝ (Fin d)) := insert b (Q.erase q)
      have hb_not_er : b ∉ Q.erase q := fun h ↦ hbQ (Finset.mem_of_mem_erase h)
      have hQ'mem : Q' ∈ S.powersetCard k := by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.insert_subset hbS ((Finset.erase_subset q Q).trans hQS), ?_⟩
        rw [Finset.card_insert_of_notMem hb_not_er, Finset.card_erase_of_mem hq, hQcard]
        omega
      have hle := hQmin Q' hQ'mem
      have hsumQ : ∑ a ∈ Q, dist y a = dist y q + ∑ a ∈ Q.erase q, dist y a :=
        (Finset.add_sum_erase Q (fun a ↦ dist y a) hq).symm
      have hsumQ' : ∑ a ∈ Q', dist y a = dist y b + ∑ a ∈ Q.erase q, dist y a :=
        Finset.sum_insert hb_not_er
      have hne : dist y q ≠ dist y b := hdist_inj q (hQS hq) b hbS fun h ↦ hbQ (h ▸ hq)
      exact lt_of_le_of_ne (by linarith) hne
    have hQ_lt_A : ∀ q ∈ Q, ∀ b ∈ A, b ∉ Q → dist y q < dist y b := by
      intro q hq b hbA hbQ
      by_cases hbS : b ∈ S
      · exact hQ_lt_S q hq b hbS hbQ
      · have hq_close : dist y q < R - 3 / 4 := by
          by_cases hqT : q ∈ T
          · exact hT_close q hqT
          · -- Since `#T = #Q = k` and `q ∈ Q \ T`, some `t₀ ∈ T \ Q` exists!
            have hex_t : ∃ t₀ ∈ T, t₀ ∉ Q := by
              by_contra hall
              push Not at hall
              have hsub : T ⊆ Q := hall
              have hEq : T = Q := Finset.eq_of_subset_of_card_le hsub (by omega)
              exact hqT (hEq ▸ hq)
            obtain ⟨t₀, ht₀T, ht₀NotQ⟩ := hex_t
            exact lt_trans (hQ_lt_S q hq t₀ (hTS ht₀T) ht₀NotQ) (hT_close t₀ ht₀T)
        exact lt_trans hq_close (by linarith [hout_far b hbA hbS])
    -- Construct a strict realizing sphere centered at `y` separating `Q` from `A \ Q`
    have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
    let rIn : ℝ := Q.sup' hQne (fun q ↦ dist y q)
    let rOut : ℝ :=
      if h : (S \ Q).Nonempty then min (R - 1 / 4) ((S \ Q).inf' h (fun b ↦ dist y b))
      else R - 1 / 4
    have hr_lt : rIn < rOut := by
      obtain ⟨q₀, hq₀, hq₀_eq⟩ := Finset.exists_mem_eq_sup' hQne (fun q ↦ dist y q)
      have hrIn_eq : rIn = dist y q₀ := hq₀_eq
      rw [hrIn_eq]
      have hq₀_close : dist y q₀ < R - 1 / 4 := by
        by_cases hqT : q₀ ∈ T
        · linarith [hT_close q₀ hqT]
        · have hex_t : ∃ t₀ ∈ T, t₀ ∉ Q := by
            by_contra hall; push Not at hall
            exact hqT ((Finset.eq_of_subset_of_card_le hall (by omega)) ▸ hq₀)
          obtain ⟨t₀, ht₀T, ht₀NotQ⟩ := hex_t
          linarith [hQ_lt_S q₀ hq₀ t₀ (hTS ht₀T) ht₀NotQ, hT_close t₀ ht₀T]
      dsimp only [rOut]
      split_ifs with h
      · refine lt_min hq₀_close ((Finset.lt_inf'_iff h).mpr fun b hb ↦ ?_)
        have hb' := Finset.mem_sdiff.mp hb
        exact hQ_lt_S q₀ hq₀ b hb'.1 hb'.2
      · exact hq₀_close
    let rMid : ℝ := (rIn + rOut) / 2
    have hrMid_nonneg : 0 ≤ rMid := by
      have : 0 ≤ rIn := le_trans dist_nonneg (Finset.le_sup' (fun q ↦ dist y q) hQne.choose_spec)
      dsimp only [rMid]; linarith
    have hSreal : IsRealizingSphere A Q ∅ ⟨y, rMid⟩ := by
      rw [isRealizingSphere_iff]
      refine ⟨hrMid_nonneg, fun a haA ↦ ?_⟩
      constructor
      · constructor
        · intro hlt
          by_contra haNotQ
          have hge : rOut ≤ dist a y := by
            rw [dist_comm]
            by_cases haS : a ∈ S
            · have haMem : a ∈ S \ Q := Finset.mem_sdiff.mpr ⟨haS, haNotQ⟩
              dsimp only [rOut]; rw [dite_eq_left ⟨a, haMem⟩]
              exact le_trans (min_le_right _ _) (Finset.inf'_le (fun b ↦ dist y b) haMem)
            · have hfar := hout_far a haA haS
              have hle : rOut ≤ R - 1 / 4 := by
                dsimp only [rOut]; split_ifs; exacts [min_le_left _ _, le_refl _]
              linarith
          dsimp only [rMid] at hlt; linarith
        · intro haQ
          have hle : dist a y ≤ rIn := by
            rw [dist_comm]; exact Finset.le_sup' (fun q ↦ dist y q) haQ
          dsimp only [rMid]; linarith
      · simp only [Finset.notMem_empty, iff_false]
        intro hEq
        by_cases haQ : a ∈ Q
        · have hle : dist a y ≤ rIn := by
            rw [dist_comm]; exact Finset.le_sup' (fun q ↦ dist y q) haQ
          dsimp only [rMid] at hEq; linarith
        · have hge : rOut ≤ dist a y := by
            rw [dist_comm]
            by_cases haS : a ∈ S
            · have haMem : a ∈ S \ Q := Finset.mem_sdiff.mpr ⟨haS, haQ⟩
              dsimp only [rOut]; rw [dite_eq_left ⟨a, haMem⟩]
              exact le_trans (min_le_right _ _) (Finset.inf'_le (fun b ↦ dist y b) haMem)
            · have hfar := hout_far a haA haS
              have hle : rOut ≤ R - 1 / 4 := by
                dsimp only [rOut]; split_ifs; exacts [min_le_left _ _, le_refl _]
              linarith
          dsimp only [rMid] at hEq; linarith
    refine ⟨Q, hQmem, ?_, ?_⟩
    · rw [isOrderKVertex_iff]
      exact ⟨(Finset.coe_subset.mpr hQS).trans hSA, hQcard,
        isRealizedBySphere_iff.mpr ⟨⟨y, rMid⟩, hSreal⟩⟩
    · rw [mem_orderVoronoiDomain_iff]
      intro q hq b hbA hbQ
      exact (hQ_lt_A q hq b hbA hbQ).le
  -- Apply pigeonhole across `t_n = ε / (n + 2)` to obtain a fixed `Q` with `x ∈ orderVoronoiDomain
  -- A Q`
  have hseq : ∀ n : ℕ, ∃ Q ∈ S.powersetCard k,
      IsOrderKVertex A k Q ∧ x + (ε / (n + 2 : ℝ)) • v ∈ orderVoronoiDomain A Q := fun n ↦
    hstep_good (ε / (n + 2 : ℝ)) (by positivity) (by
      have hgt : (1 : ℝ) < (n + 2 : ℝ) := by norm_cast; omega
      exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith))
  choose Qseq hQseq_mem hQseq_vtx hQseq_dom using hseq
  let f : ℕ → {Q // Q ∈ S.powersetCard k} := fun n ↦ ⟨Qseq n, hQseq_mem n⟩
  obtain ⟨⟨Q, hQmem⟩, hinf⟩ := Finite.exists_infinite_fiber f
  obtain ⟨n₀, hn₀⟩ := hinf.nonempty
  have hQ_eq₀ : Qseq n₀ = Q := congrArg Subtype.val hn₀
  refine ⟨Q, hQ_eq₀ ▸ hQseq_vtx n₀, ?_⟩
  rw [mem_orderVoronoiDomain_iff]
  intro q hq b hbA hbQ
  by_contra hgt
  rw [not_le] at hgt
  let δ : ℝ := dist x q - dist x b
  have hδ : 0 < δ := sub_pos.mpr hgt
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ε * (‖v‖ + 1) / δ)
  have hex_big : ∃ n ∈ f ⁻¹' {⟨Q, hQmem⟩}, N ≤ n := by
    by_contra hall
    push Not at hall
    have hsub : f ⁻¹' {⟨Q, hQmem⟩} ⊆ (Finset.range N : Set ℕ) :=
      fun n hn ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (hall n hn))
    exact (Set.infinite_coe_iff.mp hinf) ((Finset.range N).finite_toSet.subset hsub)
  obtain ⟨n, hn_mem, hNn⟩ := hex_big
  have hQn : Qseq n = Q := congrArg Subtype.val hn_mem
  have hdom_n := mem_orderVoronoiDomain_iff.mp (hQn ▸ hQseq_dom n) q hq b hbA hbQ
  let yn : EuclideanSpace ℝ (Fin d) := x + (ε / (n + 2 : ℝ)) • v
  have hdy : dist yn x < δ / 2 := by
    rw [dist_eq_norm, show yn - x = (ε / (n + 2 : ℝ)) • v by dsimp only [yn]; abel,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
    have hmul : 2 * ε * (‖v‖ + 1) / δ < (n + 2 : ℝ) := by linarith
    have hmul' : 2 * ε * (‖v‖ + 1) < (n + 2 : ℝ) * δ := (div_lt_iff₀ hδ).mp hmul
    have hden : 0 < (n + 2 : ℝ) := by positivity
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden two_pos]
    nlinarith [norm_nonneg v]
  have htri1 : dist x q ≤ dist x yn + dist yn q := dist_triangle x yn q
  have htri2 : dist yn b ≤ dist yn x + dist x b := dist_triangle yn x b
  rw [dist_comm x yn] at htri1
  dsimp only [δ] at hdy
  linarith

/-- **Aurenhammer's power-diagram equivalence (`main.tex:448-458, 722-727`)**:
For any locally finite `A ⊆ ℝ^d`, `1 ≤ k ≤ #A`, and order-`k` Delaunay vertex `Q`, the closed
Laguerre weighted Voronoi cell of `(barycenter Q, barycenterWeight Q)` over `V(Del_k(A))` equals
the closed order-`k` Voronoi domain `orderVoronoiDomain A Q`. -/
theorem weightedVoronoiCell_barycenter_eq_orderVoronoiDomain
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsLocallyFinite A)
    {k : ℕ} (hk : 1 ≤ k) (hAcard : (k : ℕ∞) ≤ A.encard)
    {Q : {P : Finset (EuclideanSpace ℝ (Fin d)) // IsOrderKVertex A k P}} :
    weightedVoronoiCell (fun P : {P // IsOrderKVertex A k P} ↦ barycenter P.1)
      (fun P : {P // IsOrderKVertex A k P} ↦ barycenterWeight P.1) Q =
      orderVoronoiDomain A Q.1 := by
  classical
  have hsum_le_of_dom : ∀ {P₁ P₂ : {P // IsOrderKVertex A k P}} {x : EuclideanSpace ℝ (Fin d)},
      x ∈ orderVoronoiDomain A P₁.1 →
      powerDist (barycenter P₁.1) (barycenterWeight P₁.1) x ≤
        powerDist (barycenter P₂.1) (barycenterWeight P₂.1) x := by
    intro P₁ P₂ x hx
    have h1 := isOrderKVertex_iff.mp P₁.2
    have h2 := isOrderKVertex_iff.mp P₂.2
    have hne1 : P₁.1.Nonempty := Finset.card_pos.mp (by omega)
    have hne2 : P₂.1.Nonempty := Finset.card_pos.mp (by omega)
    rw [powerDist_barycenter_eq hne1, powerDist_barycenter_eq hne2, h1.2.1, h2.2.1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- Split sums into `P₁ ∩ P₂` and the symmetric differences
    have hsplit1 : ∑ a ∈ P₁.1, dist x a ^ 2 =
        (∑ a ∈ P₁.1 ∩ P₂.1, dist x a ^ 2) + ∑ a ∈ P₁.1 \ P₂.1, dist x a ^ 2 := by
      rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter P₁.1 P₂.1),
        Finset.sdiff_union_inter]
    have hsplit2 : ∑ a ∈ P₂.1, dist x a ^ 2 =
        (∑ a ∈ P₂.1 ∩ P₁.1, dist x a ^ 2) + ∑ a ∈ P₂.1 \ P₁.1, dist x a ^ 2 := by
      rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter P₂.1 P₁.1),
        Finset.sdiff_union_inter]
    rw [hsplit1, hsplit2, Finset.inter_comm P₂.1 P₁.1]
    refine add_le_add (le_refl _) ?_
    by_cases hemp : (P₁.1 \ P₂.1).Nonempty
    · obtain ⟨qMax, hqMax, hqMax_eq⟩ := Finset.exists_mem_eq_sup' hemp (fun a ↦ dist x a ^ 2)
      have hcard_eq : (P₁.1 \ P₂.1).card = (P₂.1 \ P₁.1).card := by
        have hc1 := Finset.card_sdiff_add_card_inter P₁.1 P₂.1
        have hc2 := Finset.card_sdiff_add_card_inter P₂.1 P₁.1
        rw [Finset.inter_comm P₂.1 P₁.1] at hc2
        omega
      have hle_left : ∑ a ∈ P₁.1 \ P₂.1, dist x a ^ 2 ≤
          ((P₁.1 \ P₂.1).card : ℝ) * dist x qMax ^ 2 := by
        calc ∑ a ∈ P₁.1 \ P₂.1, dist x a ^ 2
            ≤ ∑ _a ∈ P₁.1 \ P₂.1, dist x qMax ^ 2 := Finset.sum_le_sum fun a ha ↦ by
              rw [← hqMax_eq]; exact Finset.le_sup' (fun b ↦ dist x b ^ 2) ha
          _ = ((P₁.1 \ P₂.1).card : ℝ) * dist x qMax ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hle_right : ((P₂.1 \ P₁.1).card : ℝ) * dist x qMax ^ 2 ≤
          ∑ b ∈ P₂.1 \ P₁.1, dist x b ^ 2 := by
        calc ((P₂.1 \ P₁.1).card : ℝ) * dist x qMax ^ 2
            = ∑ _b ∈ P₂.1 \ P₁.1, dist x qMax ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ b ∈ P₂.1 \ P₁.1, dist x b ^ 2 := Finset.sum_le_sum fun b hb ↦ by
              have hb' := Finset.mem_sdiff.mp hb
              have hq' := Finset.mem_sdiff.mp hqMax
              exact pow_le_pow_left₀ dist_nonneg
                (mem_orderVoronoiDomain_iff.mp hx qMax hq'.1 b (h2.1 hb'.1) hb'.2) 2
      rw [hcard_eq] at hle_left
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hcard_eq : (P₂.1 \ P₁.1).card = 0 := by
        have hc1 := Finset.card_sdiff_add_card_inter P₁.1 P₂.1
        have hc2 := Finset.card_sdiff_add_card_inter P₂.1 P₁.1
        rw [hemp, Finset.card_empty, zero_add] at hc1
        rw [Finset.inter_comm P₂.1 P₁.1] at hc2
        omega
      rw [hemp, Finset.card_eq_zero.mp hcard_eq]
  ext x
  constructor
  · intro hxW
    obtain ⟨Q₀, hQ₀vtx, hQ₀dom⟩ := exists_isOrderKVertex_mem_orderVoronoiDomain hA hk hAcard x
    let P₀ : {P // IsOrderKVertex A k P} := ⟨Q₀, hQ₀vtx⟩
    have hle1 := mem_weightedVoronoiCell_iff.mp hxW P₀
    have hle2 := hsum_le_of_dom (P₁ := P₀) (P₂ := Q) hQ₀dom
    have hEqPow : powerDist (barycenter Q.1) (barycenterWeight Q.1) x =
        powerDist (barycenter P₀.1) (barycenterWeight P₀.1) x := le_antisymm hle1 hle2
    have hQ_v := isOrderKVertex_iff.mp Q.2
    have hP₀_v := isOrderKVertex_iff.mp P₀.2
    have hQne : Q.1.Nonempty := Finset.card_pos.mp (by omega)
    have hP₀ne : P₀.1.Nonempty := Finset.card_pos.mp (by omega)
    rw [powerDist_barycenter_eq hQne, powerDist_barycenter_eq hP₀ne, hQ_v.2.1, hP₀_v.2.1] at hEqPow
    have hk_ne : ((k : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    have hEqSum : ∑ a ∈ Q.1, dist x a ^ 2 = ∑ a ∈ P₀.1, dist x a ^ 2 :=
      mul_left_cancel₀ hk_ne hEqPow
    have hsplitQ : ∑ a ∈ Q.1, dist x a ^ 2 =
        (∑ a ∈ Q.1 ∩ P₀.1, dist x a ^ 2) + ∑ a ∈ Q.1 \ P₀.1, dist x a ^ 2 := by
      rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter Q.1 P₀.1),
        Finset.sdiff_union_inter]
    have hsplitP₀ : ∑ a ∈ P₀.1, dist x a ^ 2 =
        (∑ a ∈ P₀.1 ∩ Q.1, dist x a ^ 2) + ∑ a ∈ P₀.1 \ Q.1, dist x a ^ 2 := by
      rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter P₀.1 Q.1),
        Finset.sdiff_union_inter]
    rw [hsplitQ, hsplitP₀, Finset.inter_comm P₀.1 Q.1] at hEqSum
    have hEqDiff : ∑ a ∈ Q.1 \ P₀.1, dist x a ^ 2 = ∑ a ∈ P₀.1 \ Q.1, dist x a ^ 2 := by
      linarith
    have hcard_eq : (Q.1 \ P₀.1).card = (P₀.1 \ Q.1).card := by
      have hc1 := Finset.card_sdiff_add_card_inter Q.1 P₀.1
      have hc2 := Finset.card_sdiff_add_card_inter P₀.1 Q.1
      rw [Finset.inter_comm P₀.1 Q.1] at hc2
      omega
    let M : ℝ := P₀.1.sup' hP₀ne (fun a ↦ dist x a)
    have hM_nonneg : 0 ≤ M :=
      le_trans dist_nonneg (Finset.le_sup' (fun a ↦ dist x a) hP₀ne.choose_spec)
    have hP₀_le_M : ∀ a ∈ P₀.1, dist x a ≤ M := fun a ha ↦ Finset.le_sup' (fun b ↦ dist x b) ha
    have hout_ge_M : ∀ b ∈ A, b ∉ P₀.1 → M ≤ dist x b := by
      intro b hbA hbNotP₀
      obtain ⟨q₀, hq₀, hq₀_eq⟩ := Finset.exists_mem_eq_sup' hP₀ne (fun a ↦ dist x a)
      rw [show M = dist x q₀ from hq₀_eq]
      exact mem_orderVoronoiDomain_iff.mp hQ₀dom q₀ hq₀ b hbA hbNotP₀
    have hQdiff_ge : ∀ a ∈ Q.1 \ P₀.1, M ^ 2 ≤ dist x a ^ 2 := fun a ha ↦ by
      have ha' := Finset.mem_sdiff.mp ha
      exact pow_le_pow_left₀ hM_nonneg (hout_ge_M a (hQ_v.1 ha'.1) ha'.2) 2
    have hP₀diff_le : ∀ a ∈ P₀.1 \ Q.1, dist x a ^ 2 ≤ M ^ 2 := fun a ha ↦ by
      have ha' := Finset.mem_sdiff.mp ha
      exact pow_le_pow_left₀ dist_nonneg (hP₀_le_M a ha'.1) 2
    have hsum1 : ((Q.1 \ P₀.1).card : ℝ) * M ^ 2 ≤ ∑ a ∈ Q.1 \ P₀.1, dist x a ^ 2 := by
      calc ((Q.1 \ P₀.1).card : ℝ) * M ^ 2 = ∑ _a ∈ Q.1 \ P₀.1, M ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ Q.1 \ P₀.1, dist x a ^ 2 := Finset.sum_le_sum hQdiff_ge
    have hsum2 : ∑ a ∈ P₀.1 \ Q.1, dist x a ^ 2 ≤ ((P₀.1 \ Q.1).card : ℝ) * M ^ 2 := by
      calc ∑ a ∈ P₀.1 \ Q.1, dist x a ^ 2 ≤ ∑ _a ∈ P₀.1 \ Q.1, M ^ 2 := Finset.sum_le_sum hP₀diff_le
        _ = ((P₀.1 \ Q.1).card : ℝ) * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hQdiff_eq : ∀ a ∈ Q.1 \ P₀.1, dist x a = M := by
      intro a ha
      have hsumEq : ∑ b ∈ Q.1 \ P₀.1, dist x b ^ 2 = ∑ _b ∈ Q.1 \ P₀.1, M ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        rw [hcard_eq] at hsum1 ⊢
        linarith
      have hsqEq : dist x a ^ 2 = M ^ 2 := by
        by_contra hne
        have hlt : M ^ 2 < dist x a ^ 2 := lt_of_le_of_ne (hQdiff_ge a ha) (Ne.symm hne)
        have hstrict := Finset.sum_lt_sum hQdiff_ge ⟨a, ha, hlt⟩
        linarith
      nlinarith [dist_nonneg (x := x) (y := a), hM_nonneg]
    have hP₀diff_eq : ∀ a ∈ P₀.1 \ Q.1, dist x a = M := by
      intro a ha
      have hsumEq : ∑ b ∈ P₀.1 \ Q.1, dist x b ^ 2 = ∑ _b ∈ P₀.1 \ Q.1, M ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        rw [hcard_eq] at hsum1
        linarith
      have hsqEq : dist x a ^ 2 = M ^ 2 := by
        by_contra hne
        have hlt : dist x a ^ 2 < M ^ 2 := lt_of_le_of_ne (hP₀diff_le a ha) hne
        have hstrict := Finset.sum_lt_sum hP₀diff_le ⟨a, ha, hlt⟩
        linarith
      nlinarith [dist_nonneg (x := x) (y := a), hM_nonneg]
    rw [mem_orderVoronoiDomain_iff]
    intro q hq b hbA hbQ
    have hq_le : dist x q ≤ M := by
      by_cases hqP₀ : q ∈ P₀.1
      · exact hP₀_le_M q hqP₀
      · exact (hQdiff_eq q (Finset.mem_sdiff.mpr ⟨hq, hqP₀⟩)).le
    have hb_ge : M ≤ dist x b := by
      by_cases hbP₀ : b ∈ P₀.1
      · exact (hP₀diff_eq b (Finset.mem_sdiff.mpr ⟨hbP₀, hbQ⟩)).ge
      · exact hout_ge_M b hbA hbP₀
    linarith
  · intro hxDom
    rw [mem_weightedVoronoiCell_iff]
    intro P
    exact hsum_le_of_dom hxDom

end PowerDiagram

end Papers.arxiv_2011_03617
