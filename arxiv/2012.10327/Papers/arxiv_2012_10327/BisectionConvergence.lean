module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huu-Quang Nguyen, Ruey-Lin Sheu, Yong Xia,
   "Solving a new type of quadratic optimization problem having a joint numerical range
   constraint", arXiv:2012.10327, https://arxiv.org/abs/2012.10327. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10327.BisectionInvariants

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Section 3.2 Bisection Convergence and Non-Closed Counterexample

Section 3.2 convergence results for Algorithm 2 of Huu-Quang Nguyen, Ruey-Lin
Sheu, and Yong Xia, *Solving a new type of quadratic optimization problem having a joint numerical
range constraint* (`arXiv:2012.10327`), under standard Lean axioms:
- 2D triangle and segment geometry: `checkZ_hatZ_det_neg`, `eq_lin_comb_of_det_ne_zero`,
  `mem_convexHull_triangle_iff`, `mem_segment_zero_iff`, `mem_segment_pair_iff`.
- Proposition 1: `proposition1_segment_inter_nonempty`.
- Theorem 3: `theorem3_bisection_approx_solution`.
- Non-closed counterexample: `bisection_nonclosed_counterexample`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2012_10327

section BisectionConvergence

/-- Determinant sign `(checkZ vbar u).1 * (hatZ vbar k l).2 -`
`(checkZ vbar u).2 * (hatZ vbar k l).1 < 0` when `0 < vbar`, `3 ≤ k`, and
`u - l = 2 * Real.pi / 2 ^ k`. -/
lemma checkZ_hatZ_det_neg {vbar l u : ℝ} {k : ℕ}
    (hvbar : 0 < vbar) (hk : 3 ≤ k) (hdiff : u - l = 2 * Real.pi / 2 ^ k) :
    (checkZ vbar u).1 * (hatZ vbar k l).2 - (checkZ vbar u).2 * (hatZ vbar k l).1 < 0 := by
  let Δ := 2 * Real.pi / (2 : ℝ) ^ k
  have h2pow_ge8 : (8 : ℝ) ≤ (2 : ℝ) ^ k :=
    (by norm_num : (8 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_right₀ (by norm_num) hk)
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_lt_half_pi : Δ < Real.pi / 2 :=
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) h2pow_ge8).trans_lt
      (by linarith [Real.pi_pos])
  have hsinΔ_pos : 0 < Real.sin Δ :=
    Real.sin_pos_of_pos_of_lt_pi hΔ_pos (by linarith [Real.pi_pos])
  have hcosΔ_pos : 0 < Real.cos Δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hΔ_lt_half_pi⟩
  rw [checkZ_def, hatZ_def]
  have hid :
      Real.sqrt vbar * Real.cos u * (Real.sqrt vbar / Real.cos (2 * Real.pi / 2 ^ k) * Real.sin l) -
        Real.sqrt vbar * Real.sin u *
          (Real.sqrt vbar / Real.cos (2 * Real.pi / 2 ^ k) * Real.cos l) =
      -(Real.sqrt vbar ^ 2 / Real.cos (2 * Real.pi / 2 ^ k)) * Real.sin (u - l) := by
    rw [Real.sin_sub]; ring
  rw [hid, Real.sq_sqrt hvbar.le, hdiff]
  change -(vbar / Real.cos Δ) * Real.sin Δ < 0
  linarith [mul_pos (div_pos hvbar hcosΔ_pos) hsinΔ_pos]

/-- Unique linear combination representation in `ℝ × ℝ` for any pair of vectors with nonzero
determinant. -/
lemma eq_lin_comb_of_det_ne_zero {cz hz : ℝ × ℝ}
    (hdet : cz.1 * hz.2 - cz.2 * hz.1 ≠ 0) (w : ℝ × ℝ) :
    ∃ x y : ℝ, w = x • cz + y • hz ∧ ∀ x' y' : ℝ, w = x' • cz + y' • hz → x' = x ∧ y' = y := by
  refine ⟨(w.1 * hz.2 - w.2 * hz.1) / (cz.1 * hz.2 - cz.2 * hz.1),
    (cz.1 * w.2 - cz.2 * w.1) / (cz.1 * hz.2 - cz.2 * hz.1), ?_, fun x' y' hxy ↦ ?_⟩
  · ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]; ring
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]; ring
  · have h1 : w.1 = x' * cz.1 + y' * hz.1 := by simpa [smul_eq_mul] using congrArg Prod.fst hxy
    have h2 : w.2 = x' * cz.2 + y' * hz.2 := by simpa [smul_eq_mul] using congrArg Prod.snd hxy
    exact ⟨(eq_div_iff hdet).mpr (by linear_combination -hz.2 * h1 + hz.1 * h2),
      (eq_div_iff hdet).mpr (by linear_combination cz.2 * h1 - cz.1 * h2)⟩

/-- Membership characterization for `x • cz + y • hz ∈ convexHull ℝ {0, cz, hz}` when
`cz.1 * hz.2 - cz.2 * hz.1 ≠ 0`. -/
lemma mem_convexHull_triangle_iff {cz hz : ℝ × ℝ}
    (hdet : cz.1 * hz.2 - cz.2 * hz.1 ≠ 0) {x y : ℝ} :
    x • cz + y • hz ∈ convexHull ℝ {(0 : ℝ × ℝ), cz, hz} ↔ 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 := by
  constructor
  · intro hmem
    rw [mem_convexHull_iff_exists_fintype] at hmem
    obtain ⟨ι, _, w, p, hw_nn, hw_sum, hp_mem, hcomb⟩ := hmem
    classical
    let cx : ℝ := ∑ i : ι, if p i = cz then w i else 0
    let cy : ℝ := ∑ i : ι, if p i = hz then w i else 0
    have hcz0 : cz ≠ 0 := fun h ↦ by apply hdet; simp [h]
    have hhz0 : hz ≠ 0 := fun h ↦ by apply hdet; simp [h]
    have hcz_hz : cz ≠ hz := fun h ↦ by apply hdet; rw [h]; ring
    have hterm : ∀ i : ι, w i • p i =
        (if p i = cz then w i else 0) • cz + (if p i = hz then w i else 0) • hz := fun i ↦ by
      rcases hp_mem i with h0 | h1 | h2 <;> split_ifs <;> simp_all
    have hsum_eq : x • cz + y • hz = cx • cz + cy • hz := by
      rw [← hcomb]; simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul]; rfl
    obtain ⟨_, _, _, huniq⟩ := eq_lin_comb_of_det_ne_zero hdet (cx • cz + cy • hz)
    obtain ⟨hx_eq, hy_eq⟩ := huniq x y hsum_eq.symm
    obtain ⟨hcx_eq, hcy_eq⟩ := huniq cx cy rfl
    have hcx_nn : 0 ≤ cx := Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hw_nn i; rfl]
    have hcy_nn : 0 ≤ cy := Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hw_nn i; rfl]
    have hsum_le : cx + cy ≤ 1 := by
      rw [← hw_sum]; dsimp [cx, cy]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with h1 h2 <;>
        [exact absurd (h1.symm.trans h2) hcz_hz; simp; simp; simpa using hw_nn i]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hx, hy, hxy⟩
    rw [mem_convexHull_iff_exists_fintype]
    refine ⟨Fin 3, inferInstance, ![1 - x - y, x, y], ![(0 : ℝ × ℝ), cz, hz], ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [hx, hy]; linarith
    · simp [Fin.sum_univ_three]; ring
    · intro i; fin_cases i <;> simp
    · simp [Fin.sum_univ_three]

/-- Membership characterization for `segment ℝ (0 : ℝ × ℝ) v`. -/
lemma mem_segment_zero_iff (v w : ℝ × ℝ) :
    w ∈ segment ℝ (0 : ℝ × ℝ) v ↔ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ w = s • v := by
  rw [segment_eq_image]; simp only [mem_image, mem_Icc, smul_zero, zero_add]; tauto

/-- Membership characterization for `x • cz + y • hz ∈ segment ℝ cz hz` when
`cz.1 * hz.2 - cz.2 * hz.1 ≠ 0`. -/
lemma mem_segment_pair_iff {cz hz : ℝ × ℝ}
    (hdet : cz.1 * hz.2 - cz.2 * hz.1 ≠ 0) {x y : ℝ} :
    x • cz + y • hz ∈ segment ℝ cz hz ↔ 0 ≤ x ∧ 0 ≤ y ∧ x + y = 1 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, hcomb⟩
    obtain ⟨_, _, _, huniq⟩ := eq_lin_comb_of_det_ne_zero hdet (a • cz + b • hz)
    obtain ⟨hxa, hyb⟩ := huniq x y hcomb
    obtain ⟨haa, hbb⟩ := huniq a b rfl
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hx, hy, hxy⟩; exact ⟨x, y, hx, hy, hxy, rfl⟩

private lemma cone_interior_coeffs_of_disjoint {Ω₀ : Set (ℝ × ℝ)} {cz hz zStar : ℝ × ℝ}
    (hdet : cz.1 * hz.2 - cz.2 * hz.1 ≠ 0) (hzStar : zStar ∈ Ω₀)
    (hzHull : zStar ∈ convexHull ℝ {(0 : ℝ × ℝ), cz, hz})
    (hDisj1 : segment ℝ (0 : ℝ × ℝ) cz ∩ Ω₀ = ∅)
    (hDisj2 : segment ℝ (0 : ℝ × ℝ) hz ∩ Ω₀ = ∅)
    (hDisj3 : segment ℝ cz hz ∩ Ω₀ = ∅) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β < 1 ∧ zStar = α • cz + β • hz := by
  obtain ⟨α, β, hzStar_eq, _⟩ := eq_lin_comb_of_det_ne_zero hdet zStar
  rw [hzStar_eq] at hzStar hzHull
  obtain ⟨hα_nn, hβ_nn, hαβ_le⟩ := (mem_convexHull_triangle_iff hdet).mp hzHull
  have hα_pos : 0 < α := lt_of_le_of_ne hα_nn fun hα0 ↦
    hDisj2.subset ⟨(mem_segment_zero_iff hz _).mpr ⟨β, hβ_nn, by linarith, by simp [← hα0]⟩, hzStar⟩
  have hβ_pos : 0 < β := lt_of_le_of_ne hβ_nn fun hβ0 ↦
    hDisj1.subset ⟨(mem_segment_zero_iff cz _).mpr ⟨α, hα_nn, by linarith, by simp [← hβ0]⟩, hzStar⟩
  have hαβ_lt : α + β < 1 := lt_of_le_of_ne hαβ_le fun h1 ↦
    hDisj3.subset ⟨(mem_segment_pair_iff hdet).mpr ⟨hα_nn, hβ_nn, h1⟩, hzStar⟩
  exact ⟨α, β, hα_pos, hβ_pos, hαβ_lt, hzStar_eq⟩

private lemma not_mem_of_sum_ge_one {Ω₀ : Set (ℝ × ℝ)} {u v : ℝ × ℝ} {α β a b : ℝ}
    (hdet : u.1 * v.2 - u.2 * v.1 ≠ 0) (hConv : Convex ℝ Ω₀)
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hzStar : α • u + β • v ∈ Ω₀)
    (hDisj3 : segment ℝ u v ∩ Ω₀ = ∅) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 1 ≤ a + b)
    (hp : a • u + b • v ∈ Ω₀) : False := by
  rcases eq_or_lt_of_le hab with h1 | hgt
  · exact hDisj3.subset ⟨(mem_segment_pair_iff hdet).mpr ⟨ha, hb, h1.symm⟩, hp⟩
  · let t := (1 - α - β) / (a + b - α - β)
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    have ht_le1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    have hq : (1 - t) • (α • u + β • v) + t • (a • u + b • v) ∈ Ω₀ :=
      hConv hzStar hp (sub_nonneg.mpr ht_le1) ht_pos.le (sub_add_cancel 1 t)
    rw [show (1 - t) • (α • u + β • v) + t • (a • u + b • v) =
        ((1 - t) * α + t * a) • u + ((1 - t) * β + t * b) • v by ext <;> simp <;> ring] at hq
    have hsum : ((1 - t) * α + t * a) + ((1 - t) * β + t * b) = 1 := by
      dsimp [t]; field_simp [show a + b - α - β ≠ 0 by linarith]; ring
    exact hDisj3.subset ⟨(mem_segment_pair_iff hdet).mpr ⟨by positivity, by positivity, hsum⟩, hq⟩

private lemma no_ray_of_disjoint {Ω₀ : Set (ℝ × ℝ)} {u v : ℝ × ℝ} {α β : ℝ}
    (hdet : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (hConv : Convex ℝ Ω₀) (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hzStar : α • u + β • v ∈ Ω₀)
    (hDisj1 : segment ℝ (0 : ℝ × ℝ) u ∩ Ω₀ = ∅)
    (hDisj2 : segment ℝ (0 : ℝ × ℝ) v ∩ Ω₀ = ∅)
    (hDisj3 : segment ℝ u v ∩ Ω₀ = ∅) :
    ∀ s : ℝ, s • u ∉ Ω₀ := by
  intro s hs
  by_cases hs0 : 0 ≤ s
  · by_cases hs1 : s ≤ 1
    · exact hDisj1.subset ⟨(mem_segment_zero_iff u _).mpr ⟨s, hs0, hs1, rfl⟩, hs⟩
    · exact not_mem_of_sum_ge_one hdet hConv hα hβ hαβ hzStar hDisj3 hs0 le_rfl (by linarith)
        (by simpa using hs)
  · push Not at hs0
    let t := α / (α - s)
    have ht_pos : 0 < t := div_pos hα (by linarith)
    have ht_lt1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
    have hq : (1 - t) • (α • u + β • v) + t • (s • u) ∈ Ω₀ :=
      hConv hzStar hs h1t_pos.le ht_pos.le (sub_add_cancel 1 t)
    have hx0 : (1 - t) * α + t * s = 0 := by
      dsimp [t]; field_simp [show α - s ≠ 0 by linarith]; ring
    have hq_eq : (1 - t) • (α • u + β • v) + t • (s • u) = ((1 - t) * β) • v := by
      ext <;> simp <;> [linear_combination u.1 * hx0; linear_combination u.2 * hx0]
    rw [hq_eq] at hq
    have hy_pos : 0 < (1 - t) * β := mul_pos h1t_pos hβ
    by_cases hy1 : (1 - t) * β ≤ 1
    · exact hDisj2.subset
        ⟨(mem_segment_zero_iff v _).mpr ⟨(1 - t) * β, hy_pos.le, hy1, rfl⟩, hq⟩
    · exact not_mem_of_sum_ge_one hdet hConv hα hβ hαβ hzStar hDisj3 le_rfl hy_pos.le
        (by linarith) (by simpa using hq)

private lemma pos_coord_of_no_ray {Ω₀ : Set (ℝ × ℝ)} {u v : ℝ × ℝ} {α β x y : ℝ}
    (hConv : Convex ℝ Ω₀) (hβ : 0 < β) (hzStar : α • u + β • v ∈ Ω₀)
    (hw : x • u + y • v ∈ Ω₀) (hNoRay : ∀ s : ℝ, s • u ∉ Ω₀) :
    0 < y := by
  by_contra! hy
  let t := β / (β - y)
  have ht_pos : 0 < t := div_pos hβ (by linarith)
  have ht_le1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hp : (1 - t) • (α • u + β • v) + t • (x • u + y • v) ∈ Ω₀ :=
    hConv hzStar hw (sub_nonneg.mpr ht_le1) ht_pos.le (sub_add_cancel 1 t)
  have hy0 : (1 - t) * β + t * y = 0 := by
    dsimp [t]; field_simp [show β - y ≠ 0 by linarith]; ring
  have hp_eq :
      (1 - t) • (α • u + β • v) + t • (x • u + y • v) = ((1 - t) * α + t * x) • u := by
    ext <;> simp <;> [linear_combination v.1 * hy0; linear_combination v.2 * hy0]
  exact hNoRay _ (hp_eq ▸ hp)

private lemma subset_convexHull_of_segment_disjoint {Ω₀ : Set (ℝ × ℝ)} {cz hz zStar : ℝ × ℝ}
    (hdet : cz.1 * hz.2 - cz.2 * hz.1 ≠ 0)
    (hConv : Convex ℝ Ω₀) (hzStar : zStar ∈ Ω₀)
    (hzHull : zStar ∈ convexHull ℝ {(0 : ℝ × ℝ), cz, hz})
    (hDisj1 : segment ℝ (0 : ℝ × ℝ) cz ∩ Ω₀ = ∅)
    (hDisj2 : segment ℝ (0 : ℝ × ℝ) hz ∩ Ω₀ = ∅)
    (hDisj3 : segment ℝ cz hz ∩ Ω₀ = ∅) :
    Ω₀ ⊆ convexHull ℝ {(0 : ℝ × ℝ), cz, hz} := by
  obtain ⟨α, β, hα_pos, hβ_pos, hαβ_lt, hzStar_eq⟩ :=
    cone_interior_coeffs_of_disjoint hdet hzStar hzHull hDisj1 hDisj2 hDisj3
  rw [hzStar_eq] at hzStar
  have hNoCz : ∀ s : ℝ, s • cz ∉ Ω₀ :=
    no_ray_of_disjoint hdet hConv hα_pos hβ_pos hαβ_lt hzStar hDisj1 hDisj2 hDisj3
  have hNoHz : ∀ s : ℝ, s • hz ∉ Ω₀ :=
    no_ray_of_disjoint (fun h ↦ hdet (by linear_combination -h)) hConv hβ_pos hα_pos (by linarith)
      (by rwa [add_comm]) hDisj2 hDisj1 (by rwa [segment_symm])
  intro w hw
  obtain ⟨x, y, rfl, _⟩ := eq_lin_comb_of_det_ne_zero hdet w
  have hy_pos : 0 < y := pos_coord_of_no_ray hConv hβ_pos hzStar hw hNoCz
  have hx_pos : 0 < x :=
    pos_coord_of_no_ray hConv hα_pos (by rwa [add_comm]) (by rwa [add_comm]) hNoHz
  have hxy_lt : x + y < 1 := by
    by_contra! hxy
    exact not_mem_of_sum_ge_one hdet hConv hα_pos hβ_pos hαβ_lt hzStar hDisj3
      hx_pos.le hy_pos.le hxy hw
  exact (mem_convexHull_triangle_iff hdet).mpr ⟨hx_pos.le, hy_pos.le, hxy_lt.le⟩

/-- **Proposition 1**: suppose `Ω₀` is convex,
`zStar ∈ Ω₀ ∩ conv{O, checkZ, hatZ}`, and `[O, checkZ] ∩ Ω₀ = ∅` and `[O, hatZ] ∩ Ω₀ = ∅`. If
either `Ω₀` is unbounded or `Ω₀` contains an open ball `Metric.ball y' r` with `ε < r ^ 2` (and
`vOpt ≤ z.1² + z.2²` on `Ω₀`), then `[checkZ, hatZ] ∩ Ω₀` is nonempty. -/
theorem proposition1_segment_inter_nonempty {Ω₀ : Set (ℝ × ℝ)}
    (hConv : Convex ℝ Ω₀) {vOpt vbar ε l u : ℝ} {zStar : ℝ × ℝ}
    (hvOpt : 0 ≤ vOpt) (hε : 0 < ε) (hle1 : vOpt ≤ vbar) (hle2 : vbar ≤ vOpt + ε / 2)
    (hΩ₀_lb : ∀ z ∈ Ω₀, vOpt ≤ z.1 ^ 2 + z.2 ^ 2)
    (hdiff : u - l = 2 * Real.pi / 2 ^ bisectionSteps vbar ε)
    (hzStar : zStar ∈ Ω₀)
    (hzHull : zStar ∈
      convexHull ℝ {(0 : ℝ × ℝ), checkZ vbar u, hatZ vbar (bisectionSteps vbar ε) l})
    (hDisj1 : segment ℝ (0 : ℝ × ℝ) (checkZ vbar u) ∩ Ω₀ = ∅)
    (hDisj2 : segment ℝ (0 : ℝ × ℝ) (hatZ vbar (bisectionSteps vbar ε) l) ∩ Ω₀ = ∅)
    (hReg : ¬ Bornology.IsBounded Ω₀ ∨
      ∃ (y' : ℝ × ℝ) (r : ℝ), 0 < r ∧ Metric.ball y' r ⊆ Ω₀ ∧ ε < r ^ 2) :
    (segment ℝ (checkZ vbar u) (hatZ vbar (bisectionSteps vbar ε) l) ∩ Ω₀).Nonempty := by
  let k := bisectionSteps vbar ε
  let cz := checkZ vbar u
  let hz := hatZ vbar k l
  have hvbar_nn : 0 ≤ vbar := hvOpt.trans hle1
  have h0_notMem : (0 : ℝ × ℝ) ∉ Ω₀ := fun h0 ↦ hDisj1.subset ⟨left_mem_segment _ _ _, h0⟩
  have hvbar_pos : 0 < vbar := lt_of_le_of_ne hvbar_nn fun hv0 ↦ by
    have hHull0 : convexHull ℝ {(0 : ℝ × ℝ), cz, hz} = {(0 : ℝ × ℝ)} := by
      rw [show cz = 0 by simp [cz, checkZ_def, ← hv0], show hz = 0 by simp [hz, hatZ_def, ← hv0]]
      simp [convexHull_singleton]
    rw [hHull0, mem_singleton_iff] at hzHull; exact h0_notMem (hzHull ▸ hzStar)
  obtain ⟨hk3, _, _, _⟩ := bisectionSteps_spec hvbar_nn hε
  have hdet : cz.1 * hz.2 - cz.2 * hz.1 ≠ 0 := (checkZ_hatZ_det_neg hvbar_pos hk3 hdiff).ne
  by_contra hEmpty; rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  have hSub : Ω₀ ⊆ convexHull ℝ {(0 : ℝ × ℝ), cz, hz} :=
    subset_convexHull_of_segment_disjoint hdet hConv hzStar hzHull hDisj1 hDisj2 hEmpty
  rcases hReg with hUnbdd | ⟨y', r, hr_pos, hBall, hε_lt⟩
  · exact hUnbdd ((isBounded_convexHull.mpr
      (Set.Finite.isBounded (by simp : ({(0 : ℝ × ℝ), cz, hz} : Set (ℝ × ℝ)).Finite))).subset hSub)
  · obtain ⟨x, y, hy'_eq, _⟩ := eq_lin_comb_of_det_ne_zero hdet y'
    obtain ⟨hx_nn, hy_nn, hxy_le⟩ := (mem_convexHull_triangle_iff hdet).mp
      (hy'_eq ▸ hSub (hBall (Metric.mem_ball_self hr_pos)))
    obtain ⟨hcz_sq, hhz_ub, _, _, hdot_hz, _⟩ :=
      norm_sq_le_on_segment_checkZ_hatZ hvOpt hε hle1 hle2 hdiff
    have hy'_ub : y'.1 ^ 2 + y'.2 ^ 2 ≤ vOpt + ε := by
      rw [hy'_eq]; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [show (x * cz.1 + y * hz.1) ^ 2 + (x * cz.2 + y * hz.2) ^ 2 =
          (x ^ 2 + 2 * x * y) * (cz.1 ^ 2 + cz.2 ^ 2) +
            2 * x * y * (cz.1 * hz.1 + cz.2 * hz.2 - (cz.1 ^ 2 + cz.2 ^ 2)) +
            y ^ 2 * (hz.1 ^ 2 + hz.2 ^ 2) by ring,
        hcz_sq, hdot_hz, sub_self, mul_zero, add_zero]
      nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg hx_nn hy_nn,
        show x ^ 2 + 2 * x * y + y ^ 2 ≤ 1 by nlinarith]
    let R := Real.sqrt (y'.1 ^ 2 + y'.2 ^ 2)
    have hR_sq : R ^ 2 = y'.1 ^ 2 + y'.2 ^ 2 := Real.sq_sqrt (by positivity)
    have hCoord : |y'.1| ≤ R ∧ |y'.2| ≤ R :=
      ⟨Real.sqrt_sq_eq_abs _ ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg y'.2]),
        Real.sqrt_sq_eq_abs _ ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg y'.1])⟩
    have hr_le_R : r ≤ R := by
      have h0_notBall : (0 : ℝ × ℝ) ∉ Metric.ball y' r := fun h ↦ h0_notMem (hBall h)
      rw [Metric.mem_ball, Prod.dist_eq, not_lt] at h0_notBall
      simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, zero_sub, abs_neg] at h0_notBall
      exact h0_notBall.trans (max_le hCoord.1 hCoord.2)
    have hR_pos : 0 < R := hr_pos.trans_le hr_le_R
    have hsqrt_eps_lt : Real.sqrt ε < r :=
      Real.sqrt_sq hr_pos.le ▸ Real.sqrt_lt_sqrt hε.le hε_lt
    let s := (Real.sqrt ε + r) / 2
    have hs_pos : 0 < s := by positivity
    have hs_lt_r : s < r := by dsimp [s]; linarith
    let zs : ℝ × ℝ := (1 - s / R) • y'
    have hzs_ball : zs ∈ Metric.ball y' r := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      have hSub_le : ∀ c : ℝ, |c| ≤ R → |(1 - s / R) * c - c| < r := fun c hc ↦ by
        rw [show (1 - s / R) * c - c = -(s / R) * c by ring, abs_mul, abs_neg,
          abs_of_pos (div_pos hs_pos hR_pos)]
        have hmul := mul_le_mul_of_nonneg_left hc (div_pos hs_pos hR_pos).le
        rw [div_mul_cancel₀ s hR_pos.ne'] at hmul; exact hmul.trans_lt hs_lt_r
      exact ⟨hSub_le y'.1 hCoord.1, hSub_le y'.2 hCoord.2⟩
    have hzs_sq : zs.1 ^ 2 + zs.2 ^ 2 = (R - s) ^ 2 := by
      dsimp [zs]
      rw [show ((1 - s / R) * y'.1) ^ 2 + ((1 - s / R) * y'.2) ^ 2 =
        (1 - s / R) ^ 2 * (y'.1 ^ 2 + y'.2 ^ 2) by ring, ← hR_sq]
      field_simp [hR_pos.ne']
    have hsqrt_vOpt_le : Real.sqrt vOpt ≤ R - s :=
      Real.sqrt_sq (sub_nonneg.mpr (hs_lt_r.le.trans hr_le_R)) ▸
        Real.sqrt_le_sqrt ((hΩ₀_lb zs (hBall hzs_ball)).trans_eq hzs_sq)
    have hsq_lt : (Real.sqrt vOpt + Real.sqrt ε) ^ 2 < R ^ 2 :=
      pow_lt_pow_left₀ (by dsimp [s] at *; linarith) (by positivity) (by norm_num : 2 ≠ 0)
    have hvOpt_eps_le : vOpt + ε ≤ (Real.sqrt vOpt + Real.sqrt ε) ^ 2 := by
      nlinarith [Real.sq_sqrt hvOpt, Real.sq_sqrt hε.le,
        mul_nonneg (Real.sqrt_nonneg vOpt) (Real.sqrt_nonneg ε)]
    linarith

/-- **Theorem 3**: suppose `F(z) = z₁² + z₂²`, `C = jointRange P p p₀ Q q q₀`
is convex, `Ω₀ = po4FeasibleSet P p p₀ Q q q₀ a b c` is closed and nonempty with finite optimal
value `vOpt`, `vOpt ≤ vbar ≤ vOpt + ε / 2` for `ε > 0`, and `Ω₀` is either unbounded or contains
a ball `Metric.ball y' r` with `ε < r ^ 2`. Then after `k = bisectionSteps vbar ε` iterations of
Algorithm 2, Step 2.5 yields a nearest point `zbar ∈ Ω₀` in each of its three branches satisfying
`vOpt ≤ zbar.1 ^ 2 + zbar.2 ^ 2 ≤ vOpt + ε`. -/
theorem theorem3_bisection_approx_solution {n : Type*} [Fintype n] {m : ℕ}
    {P : Matrix n n ℝ} {p : n → ℝ} {p₀ : ℝ}
    {Q : Matrix n n ℝ} {q : n → ℝ} {q₀ : ℝ}
    {a b c : Fin m → ℝ} {vOpt vbar ε : ℝ}
    (hC : Convex ℝ (jointRange P p p₀ Q q q₀))
    (hClosed : IsClosed (po4FeasibleSet P p p₀ Q q q₀ a b c))
    (hNonempty : (po4FeasibleSet P p p₀ Q q q₀ a b c).Nonempty)
    (hvOpt : po4OptEReal P p p₀ Q q q₀ 1 0 1 0 0 a b c = (vOpt : EReal))
    (hε : 0 < ε) (hle1 : vOpt ≤ vbar) (hle2 : vbar ≤ vOpt + ε / 2)
    (hReg : ¬ Bornology.IsBounded (po4FeasibleSet P p p₀ Q q q₀ a b c) ∨
      ∃ (y' : ℝ × ℝ) (r : ℝ),
        0 < r ∧ Metric.ball y' r ⊆ po4FeasibleSet P p p₀ Q q q₀ a b c ∧ ε < r ^ 2) :
    let Ω₀ := po4FeasibleSet P p p₀ Q q q₀ a b c
    let k := bisectionSteps vbar ε
    let st := runBisection vOpt Ω₀ k
    let cz := checkZ vbar st.upper
    let hz := hatZ vbar k st.lower
    ((segment ℝ (0 : ℝ × ℝ) cz ∩ Ω₀).Nonempty →
        ∃ zbar ∈ {z : ℝ × ℝ | cz.2 * z.1 - cz.1 * z.2 = 0} ∩ Ω₀,
          (∀ z ∈ {z : ℝ × ℝ | cz.2 * z.1 - cz.1 * z.2 = 0} ∩ Ω₀,
            zbar.1 ^ 2 + zbar.2 ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2) ∧
          vOpt ≤ zbar.1 ^ 2 + zbar.2 ^ 2 ∧ zbar.1 ^ 2 + zbar.2 ^ 2 ≤ vOpt + ε) ∧
      ((segment ℝ (0 : ℝ × ℝ) hz ∩ Ω₀).Nonempty →
        ∃ zbar ∈ {z : ℝ × ℝ | hz.2 * z.1 - hz.1 * z.2 = 0} ∩ Ω₀,
          (∀ z ∈ {z : ℝ × ℝ | hz.2 * z.1 - hz.1 * z.2 = 0} ∩ Ω₀,
            zbar.1 ^ 2 + zbar.2 ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2) ∧
          vOpt ≤ zbar.1 ^ 2 + zbar.2 ^ 2 ∧ zbar.1 ^ 2 + zbar.2 ^ 2 ≤ vOpt + ε) ∧
      (segment ℝ (0 : ℝ × ℝ) cz ∩ Ω₀ = ∅ ∧ segment ℝ (0 : ℝ × ℝ) hz ∩ Ω₀ = ∅ →
        ∃ zbar ∈ {z : ℝ × ℝ | cz.1 * z.1 + cz.2 * z.2 = vbar} ∩ Ω₀,
          (∀ z ∈ {z : ℝ × ℝ | cz.1 * z.1 + cz.2 * z.2 = vbar} ∩ Ω₀,
            (zbar.1 - cz.1) ^ 2 + (zbar.2 - cz.2) ^ 2 ≤ (z.1 - cz.1) ^ 2 + (z.2 - cz.2) ^ 2) ∧
          vOpt ≤ zbar.1 ^ 2 + zbar.2 ^ 2 ∧ zbar.1 ^ 2 + zbar.2 ^ 2 ≤ vOpt + ε) ∧
      ∃ zbar ∈ Ω₀, vOpt ≤ zbar.1 ^ 2 + zbar.2 ^ 2 ∧ zbar.1 ^ 2 + zbar.2 ^ 2 ≤ vOpt + ε := by
  intro Ω₀ k st cz hz
  have hConv : Convex ℝ Ω₀ := convex_po4FeasibleSet a b c hC
  have hvOpt_eq_inf : (⨅ z ∈ Ω₀, ((z.1 ^ 2 + z.2 ^ 2 : ℝ) : EReal)) = (vOpt : EReal) := by
    have h := hvOpt; rw [po4OptEReal_def] at h; convert h using 4; simp [bivarQuad_apply]
  have hΩ₀_lb : ∀ z ∈ Ω₀, vOpt ≤ z.1 ^ 2 + z.2 ^ 2 := fun z hz ↦
    EReal.coe_le_coe_iff.mp (hvOpt_eq_inf ▸ iInf₂_le z hz)
  have hvOpt_nn : 0 ≤ vOpt := EReal.coe_le_coe_iff.mp <| hvOpt_eq_inf ▸
    le_iInf fun z ↦ le_iInf fun _ ↦ EReal.coe_le_coe_iff.mpr (by positivity)
  have hvbar_nn : 0 ≤ vbar := hvOpt_nn.trans hle1
  obtain ⟨hk3, _, _, _⟩ := bisectionSteps_spec hvbar_nn hε
  obtain ⟨_, _, _, hdiff, _, _, hsub, _, zStar, hzStar_dom, _, hzStar_hull⟩ :=
    runBisection_invariant hConv hClosed hNonempty hvOpt hle1 k (by omega)
  obtain ⟨hcz_sq, _, _, _, hdot_hz, hseg_le⟩ :=
    norm_sq_le_on_segment_checkZ_hatZ hvOpt_nn hε hle1 hle2 hdiff
  have hBranchRay : ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 ≤ vOpt + ε →
      (segment ℝ (0 : ℝ × ℝ) w ∩ Ω₀).Nonempty →
      ∃ zbar ∈ {z : ℝ × ℝ | w.2 * z.1 - w.1 * z.2 = 0} ∩ Ω₀,
        (∀ z ∈ {z : ℝ × ℝ | w.2 * z.1 - w.1 * z.2 = 0} ∩ Ω₀,
          zbar.1 ^ 2 + zbar.2 ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2) ∧
        vOpt ≤ zbar.1 ^ 2 + zbar.2 ^ 2 ∧ zbar.1 ^ 2 + zbar.2 ^ 2 ≤ vOpt + ε := by
    intro w hw_ub ⟨z₁, hz₁_seg, hz₁_Ω₀⟩
    let L := {z : ℝ × ℝ | w.2 * z.1 - w.1 * z.2 = 0}
    have hL_closed : IsClosed L := isClosed_eq (by fun_prop) continuous_const
    obtain ⟨s, hs0, hs1, rfl⟩ := (mem_segment_zero_iff w z₁).mp hz₁_seg
    have hz₁_L : s • w ∈ L := by
      change w.2 * (s • w).1 - w.1 * (s • w).2 = 0
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have hz₁_norm : (s • w).1 ^ 2 + (s • w).2 ^ 2 ≤ vOpt + ε := by
      rw [show (s • w).1 ^ 2 + (s • w).2 ^ 2 = s ^ 2 * (w.1 ^ 2 + w.2 ^ 2) by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring]
      exact (mul_le_of_le_one_left (by positivity) (by nlinarith)).trans hw_ub
    obtain ⟨zbar, hzbar_mem, hzbar_min⟩ :=
      exists_normSq_minimizer_of_isClosed (hL_closed.inter hClosed) ⟨s • w, hz₁_L, hz₁_Ω₀⟩ 0
    have hzbar_min' : ∀ z ∈ L ∩ Ω₀, zbar.1 ^ 2 + zbar.2 ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 :=
      fun z hz ↦ by simpa using hzbar_min z hz
    refine ⟨zbar, hzbar_mem, hzbar_min', hΩ₀_lb zbar hzbar_mem.2,
      (hzbar_min' (s • w) ⟨hz₁_L, hz₁_Ω₀⟩).trans hz₁_norm⟩
  have hB1 := hBranchRay cz (by linarith)
  have hB2 := hBranchRay hz (by linarith)
  have hB3 : segment ℝ (0 : ℝ × ℝ) cz ∩ Ω₀ = ∅ ∧ segment ℝ (0 : ℝ × ℝ) hz ∩ Ω₀ = ∅ →
      ∃ zbar ∈ {z : ℝ × ℝ | cz.1 * z.1 + cz.2 * z.2 = vbar} ∩ Ω₀,
        (∀ z ∈ {z : ℝ × ℝ | cz.1 * z.1 + cz.2 * z.2 = vbar} ∩ Ω₀,
          (zbar.1 - cz.1) ^ 2 + (zbar.2 - cz.2) ^ 2 ≤ (z.1 - cz.1) ^ 2 + (z.2 - cz.2) ^ 2) ∧
        vOpt ≤ zbar.1 ^ 2 + zbar.2 ^ 2 ∧ zbar.1 ^ 2 + zbar.2 ^ 2 ≤ vOpt + ε := by
    rintro ⟨hDisj1, hDisj2⟩
    obtain ⟨z₃, hz₃_seg, hz₃_Ω₀⟩ :=
      proposition1_segment_inter_nonempty hConv hvOpt_nn hε hle1 hle2
        hΩ₀_lb hdiff (hsub hzStar_dom) (hzStar_hull hk3) hDisj1 hDisj2 hReg
    let L₃ := {z : ℝ × ℝ | cz.1 * z.1 + cz.2 * z.2 = vbar}
    have hL₃_closed : IsClosed L₃ := isClosed_eq (by fun_prop) continuous_const
    have hz₃_L₃ : z₃ ∈ L₃ := by
      obtain ⟨a, b, _, _, hab, rfl⟩ := hz₃_seg
      change cz.1 * (a • cz + b • hz).1 + cz.2 * (a • cz + b • hz).2 = vbar
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [show cz.1 * (a * cz.1 + b * hz.1) + cz.2 * (a * cz.2 + b * hz.2) =
          a * (cz.1 ^ 2 + cz.2 ^ 2) + b * (cz.1 * hz.1 + cz.2 * hz.2) by ring, hcz_sq, hdot_hz]
      linear_combination vbar * hab
    obtain ⟨zbar, hzbar_mem, hzbar_min⟩ :=
      exists_normSq_minimizer_of_isClosed (hL₃_closed.inter hClosed) ⟨z₃, hz₃_L₃, hz₃_Ω₀⟩ cz
    have hPyth : ∀ z ∈ L₃, (z.1 - cz.1) ^ 2 + (z.2 - cz.2) ^ 2 = z.1 ^ 2 + z.2 ^ 2 - vbar :=
      fun z (hdot : cz.1 * z.1 + cz.2 * z.2 = vbar) ↦ by
        rw [show (z.1 - cz.1) ^ 2 + (z.2 - cz.2) ^ 2 =
            (z.1 ^ 2 + z.2 ^ 2) - 2 * (cz.1 * z.1 + cz.2 * z.2) +
              (cz.1 ^ 2 + cz.2 ^ 2) by ring, hdot, hcz_sq]; ring
    have hzbar_le_z₃ : zbar.1 ^ 2 + zbar.2 ^ 2 ≤ z₃.1 ^ 2 + z₃.2 ^ 2 := by
      have h1 := hzbar_min z₃ ⟨hz₃_L₃, hz₃_Ω₀⟩
      rw [hPyth zbar hzbar_mem.1, hPyth z₃ hz₃_L₃] at h1; linarith
    exact ⟨zbar, hzbar_mem, hzbar_min, hΩ₀_lb zbar hzbar_mem.2,
      hzbar_le_z₃.trans (hseg_le z₃ hz₃_seg).2⟩
  refine ⟨hB1, hB2, hB3, ?_⟩
  by_cases h1 : (segment ℝ (0 : ℝ × ℝ) cz ∩ Ω₀).Nonempty
  · obtain ⟨zbar, hzbar, _, hlo, hhi⟩ := hB1 h1; exact ⟨zbar, hzbar.2, hlo, hhi⟩
  · by_cases h2 : (segment ℝ (0 : ℝ × ℝ) hz ∩ Ω₀).Nonempty
    · obtain ⟨zbar, hzbar, _, hlo, hhi⟩ := hB2 h2; exact ⟨zbar, hzbar.2, hlo, hhi⟩
    · rw [Set.not_nonempty_iff_eq_empty] at h1 h2
      obtain ⟨zbar, hzbar, _, hlo, hhi⟩ := hB3 ⟨h1, h2⟩; exact ⟨zbar, hzbar.2, hlo, hhi⟩

/-- **Non-closed counterexample for Theorem 3 & Theorem 4**:
for `n = 2`, `m = 0`, `f(x) = -x₀² - 1`, `g(x) = x₀ x₁ + 2`, `{P, Q}` is linearly independent and
`Ω₀ = jointRange P 0 (-1) Q 0 2 = {(-1, 2)} ∪ {z | z₁ < -1}` is convex, unbounded, and has
nonempty interior (with `vOpt = 1`), yet `Ω₀` is not closed; for `vbar = 5 / 4`, `ε = 1`,
`[O, checkZ] ∩ Ω₀` is nonempty while `{z | checkZ.2 * z.1 - checkZ.1 * z.2 = 0} ∩ Ω₀` has
no point nearest to `O` and Theorem 4's `argmin` set is empty. -/
theorem bisection_nonclosed_counterexample :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 1 / 2, 0]
    let Ω₀ := po4FeasibleSet P 0 (-1) Q 0 2 (0 : Fin 0 → ℝ) 0 0
    let vbar : ℝ := 5 / 4
    let ε : ℝ := 1
    let k := bisectionSteps vbar ε
    let cz := checkZ vbar (runBisection 1 Ω₀ k).upper
    LinearIndependent ℝ ![P, Q] ∧
      ¬ IsClosed Ω₀ ∧
      Convex ℝ Ω₀ ∧
      ¬ Bornology.IsBounded Ω₀ ∧
      (∃ (y' : ℝ × ℝ) (r : ℝ), 0 < r ∧ Metric.ball y' r ⊆ Ω₀) ∧
      po4OptEReal P 0 (-1) Q 0 2 1 0 1 0 0 (0 : Fin 0 → ℝ) 0 0 = (1 : EReal) ∧
      (segment ℝ (0 : ℝ × ℝ) cz ∩ Ω₀).Nonempty ∧
      (¬ ∃ zbar ∈ {z : ℝ × ℝ | cz.2 * z.1 - cz.1 * z.2 = 0} ∩ Ω₀,
        ∀ z ∈ {z : ℝ × ℝ | cz.2 * z.1 - cz.1 * z.2 = 0} ∩ Ω₀,
          zbar.1 ^ 2 + zbar.2 ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2) ∧
      {x : Fin 2 → ℝ |
        cz.2 * Matrix.inhomogQuad P 0 (-1) x - cz.1 * Matrix.inhomogQuad Q 0 2 x = 0 ∧
        IsMinOn
          (fun y ↦ cz.1 * Matrix.inhomogQuad P 0 (-1) y +
            cz.2 * Matrix.inhomogQuad Q 0 2 y)
          {y : Fin 2 → ℝ | cz.2 * Matrix.inhomogQuad P 0 (-1) y -
            cz.1 * Matrix.inhomogQuad Q 0 2 y = 0} x} = ∅ := by
  intro P Q Ω₀ vbar ε k cz
  have hf : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad P 0 (-1) x = -x 0 ^ 2 - 1 := fun x ↦ by
    simp [P, Matrix.inhomogQuad_apply, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; ring
  have hg : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad Q 0 2 x = x 0 * x 1 + 2 := fun x ↦ by
    simp [Q, Matrix.inhomogQuad_apply, dotProduct, mulVec, Fin.sum_univ_two]; ring
  have hMem_iff : ∀ z : ℝ × ℝ, z ∈ Ω₀ ↔ z = (-1, 2) ∨ z.1 < -1 := fun z ↦ by
    dsimp only [Ω₀]; rw [po4FeasibleSet_def]
    simp only [mem_inter_iff, mem_jointRange_iff, Set.mem_ofPred_eq,
      and_iff_left (fun i : Fin 0 ↦ Fin.elim0 i)]
    constructor
    · rintro ⟨x, hx1, hx2⟩; rw [hf] at hx1; rw [hg] at hx2
      by_cases hx0 : x 0 = 0
      · left; ext <;> [linarith [sq_eq_zero_iff.mpr hx0]; linarith [mul_eq_zero_of_left hx0 (x 1)]]
      · right; linarith [sq_pos_of_ne_zero hx0]
    · rintro (rfl | hz1)
      · exact ⟨![0, 0], by rw [hf]; norm_num, by rw [hg]; norm_num⟩
      · let t := Real.sqrt (-z.1 - 1)
        have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
        have htsq : t ^ 2 = -z.1 - 1 := Real.sq_sqrt (by linarith)
        refine ⟨![t, (z.2 - 2) / t], ?_, ?_⟩
        · rw [hf]; simp only [Matrix.cons_val_zero]; linarith
        · rw [hg]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          field_simp [ht_pos.ne']; ring
  have hLI : LinearIndependent ℝ ![P, Q] := by
    rw [Fintype.linearIndependent_iff]; intro coeff hsum i
    have h00 : (∑ j : Fin 2, coeff j • ![P, Q] j) 0 0 = 0 := by rw [hsum]; rfl
    have h01 : (∑ j : Fin 2, coeff j • ![P, Q] j) 0 1 = 0 := by rw [hsum]; rfl
    simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, P, Q, Matrix.diagonal_apply_eq,
      Matrix.of_apply, Matrix.cons_val'] at h00 h01
    rw [Matrix.diagonal_apply_ne _ (by decide)] at h01
    fin_cases i <;> simp <;> linarith
  have hNotClosed : ¬ IsClosed Ω₀ := fun hCl ↦ by
    let u : ℕ → ℝ × ℝ := fun n ↦ (-1 - 1 / ((n : ℝ) + 1), 0)
    have hu_lim : Filter.Tendsto u Filter.atTop (nhds ((-1 : ℝ), (0 : ℝ))) := by
      simpa [u] using ((tendsto_const_nhds (x := (-1 : ℝ))).sub
        tendsto_one_div_add_atTop_nhds_zero_nat).prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
    rcases (hMem_iff _).mp (hCl.mem_of_tendsto hu_lim (Filter.Eventually.of_forall fun n ↦
        (hMem_iff _).mpr (Or.inr (by
          dsimp [u]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])))) with h1 | h2
    · exact absurd (congrArg Prod.snd h1) (by norm_num)
    · norm_num at h2
  have hConv : Convex ℝ Ω₀ := fun x hx y hy a b ha hb hab ↦ by
    rw [hMem_iff] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | _
    · simpa [show b = 1 by linarith] using hy
    · rcases eq_or_lt_of_le hb with rfl | _
      · simpa [show a = 1 by linarith] using hx
      · rcases hx with rfl | hx1 <;> rcases hy with rfl | hy1
        · left; ext <;> simp <;> linarith
        all_goals right; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith
  have hUnbdd : ¬ Bornology.IsBounded Ω₀ := fun hBdd ↦ by
    obtain ⟨R, hR⟩ := hBdd.exists_norm_le
    have hmem : (-(|R| + 2), (0 : ℝ)) ∈ Ω₀ :=
      (hMem_iff _).mpr (Or.inr (by linarith [abs_nonneg R]))
    have h1 : |-(|R| + 2)| ≤ R :=
      (le_max_left _ _).trans (Prod.norm_def (-(|R| + 2), (0 : ℝ)) ▸ hR _ hmem)
    rw [abs_neg, abs_of_nonneg (by positivity)] at h1; linarith [le_abs_self R]
  have hInt : ∃ (y' : ℝ × ℝ) (r : ℝ), 0 < r ∧ Metric.ball y' r ⊆ Ω₀ :=
    ⟨(-3, 0), 1, zero_lt_one, fun z hz ↦ (hMem_iff z).mpr (Or.inr (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hz; linarith [(abs_lt.mp hz.1).2]))⟩
  have hInf_eq_one : ∀ S : Set (ℝ × ℝ), S ⊆ Ω₀ →
      (∀ r : ℝ, 1 < r → ∃ z ∈ S, z.1 ^ 2 + z.2 ^ 2 ≤ r) →
      (⨅ z ∈ S, ((z.1 ^ 2 + z.2 ^ 2 : ℝ) : EReal)) = (1 : EReal) := by
    intro S hSub hNear
    refine le_antisymm ?_ (le_iInf fun z ↦ le_iInf fun hz ↦ EReal.coe_le_coe_iff.mpr (by
      rcases (hMem_iff z).mp (hSub hz) with rfl | hz1 <;> [norm_num; nlinarith [sq_nonneg z.2]]))
    by_contra! hgt
    obtain ⟨r, hr1, hr_lt⟩ := EReal.exists_between_coe_real hgt
    obtain ⟨z, hzS, hz_val⟩ := hNear r (EReal.coe_lt_coe_iff.mp hr1)
    exact absurd ((iInf₂_le z hzS).trans (EReal.coe_le_coe_iff.mpr hz_val)) hr_lt.not_ge
  have hNear_one : ∀ r : ℝ, 1 < r → ∃ x : ℝ, x < -1 ∧ x ^ 2 ≤ r := fun r hr ↦ by
    let δ := min 1 ((r - 1) / 3)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith)
    exact ⟨-1 - δ, by linarith, by
      nlinarith [min_le_left (1 : ℝ) ((r - 1) / 3), min_le_right (1 : ℝ) ((r - 1) / 3)]⟩
  have hvOpt : po4OptEReal P 0 (-1) Q 0 2 1 0 1 0 0 (0 : Fin 0 → ℝ) 0 0 = (1 : EReal) := by
    rw [show po4OptEReal P 0 (-1) Q 0 2 1 0 1 0 0 (0 : Fin 0 → ℝ) 0 0 =
        ⨅ z ∈ Ω₀, ((z.1 ^ 2 + z.2 ^ 2 : ℝ) : EReal) by
      rw [po4OptEReal_def]; congr 1; ext z; congr 1; ext _; simp [bivarQuad_apply]]
    refine hInf_eq_one Ω₀ Subset.rfl fun r hr ↦ ?_
    obtain ⟨x, hx1, hx2⟩ := hNear_one r hr
    exact ⟨(x, 0), (hMem_iff _).mpr (Or.inr hx1), by simpa using hx2⟩
  have hTest₀ : (⨅ z ∈ Ω₀ ∩ {z : ℝ × ℝ | 0 ≤ Real.sin ((0 + 2 * Real.pi) / 2) * z.1 -
      Real.cos ((0 + 2 * Real.pi) / 2) * z.2},
      ((z.1 ^ 2 + z.2 ^ 2 : ℝ) : EReal)) ≤ (1 : EReal) := by
    refine (hInf_eq_one _ inter_subset_left fun r hr ↦ ?_).le
    obtain ⟨x, hx1, hx2⟩ := hNear_one r hr
    exact ⟨(x, 0), ⟨(hMem_iff _).mpr (Or.inr hx1), by
      simp only [Set.mem_ofPred_eq, show (0 + 2 * Real.pi) / 2 = Real.pi by ring,
        Real.sin_pi, Real.cos_pi]; linarith⟩, by simpa using hx2⟩
  have hRun_pi : ∀ n : ℕ,
      let st := runBisection 1 Ω₀ (n + 1)
      st.lower < Real.pi ∧ st.upper = Real.pi ∧ st.domain ⊆ Ω₀ ∧
        (1 ≤ n → Real.pi / 2 ≤ st.lower) := by
    intro n; induction n with
    | zero =>
      rw [runBisection_succ, runBisection_zero, bisectStep_def]; dsimp only
      split_ifs with hTest
      · rw [show (0 + 2 * Real.pi) / 2 = Real.pi by ring]
        exact ⟨Real.pi_pos, rfl, inter_subset_left, fun h ↦ by omega⟩
      · exact absurd hTest₀ (by simpa using hTest)
    | succ n ih =>
      obtain ⟨hl_lt, hu_eq, hSubΩ₀, hl_ge⟩ := ih
      rcases n with _ | n
      · rw [runBisection_succ, bisectStep_def]; dsimp only
        have hl0 : (runBisection 1 Ω₀ 1).lower = 0 := by
          rw [runBisection_succ, runBisection_zero, bisectStep_def]; dsimp only
          split_ifs with hTest
          · rfl
          · exact absurd hTest₀ (by simpa using hTest)
        have hφ_pi2 : ((runBisection 1 Ω₀ 1).lower + (runBisection 1 Ω₀ 1).upper) / 2 =
            Real.pi / 2 := by rw [hl0, hu_eq]; ring
        have hEmpty : (runBisection 1 Ω₀ 1).domain ∩ {z : ℝ × ℝ |
            0 ≤ Real.sin (((runBisection 1 Ω₀ 1).lower + (runBisection 1 Ω₀ 1).upper) / 2) * z.1 -
              Real.cos (((runBisection 1 Ω₀ 1).lower + (runBisection 1 Ω₀ 1).upper) / 2) * z.2} =
            ∅ := by
          ext z; simp only [mem_inter_iff, Set.mem_ofPred_eq, hφ_pi2, Real.sin_pi_div_two,
            Real.cos_pi_div_two, one_mul, zero_mul, sub_zero, mem_empty_iff_false, iff_false,
            not_and, not_le]
          intro hz
          rcases (hMem_iff z).mp (hSubΩ₀ hz) with rfl | hz1
          · norm_num
          · linarith
        split_ifs with hTest
        · rw [hEmpty] at hTest; simp only [mem_empty_iff_false, iInf_false, iInf_top,
            top_le_iff] at hTest
          exact absurd hTest (EReal.coe_ne_top 1)
        · exact ⟨by rw [hφ_pi2]; linarith [Real.pi_pos], hu_eq, inter_subset_left.trans hSubΩ₀,
            fun _ ↦ by rw [hφ_pi2]⟩
      · rw [runBisection_succ, bisectStep_def]; dsimp only
        let st := runBisection 1 Ω₀ (n + 1 + 1)
        let φ := (st.lower + st.upper) / 2
        have hφ_gt : Real.pi / 2 < φ := by
          dsimp [φ]; rw [hu_eq]; linarith [hl_ge (by omega)]
        have hφ_lt : φ < Real.pi := by dsimp [φ]; rw [hu_eq]; linarith
        have hsin_pos : 0 < Real.sin φ :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hφ_lt
        split_ifs with hTest
        · have h1 : ((1 + Real.sin φ ^ 2 : ℝ) : EReal) ≤
              ⨅ z ∈ st.domain ∩ {z : ℝ × ℝ | 0 ≤ Real.sin φ * z.1 - Real.cos φ * z.2},
                ((z.1 ^ 2 + z.2 ^ 2 : ℝ) : EReal) := by
            refine le_iInf fun z ↦ le_iInf fun ⟨hz_dom, hz_sign⟩ ↦ EReal.coe_le_coe_iff.mpr ?_
            change 0 ≤ Real.sin φ * z.1 - Real.cos φ * z.2 at hz_sign
            rcases (hMem_iff z).mp (hSubΩ₀ hz_dom) with rfl | hz1
            · nlinarith [Real.sin_sq_le_one φ]
            · have h1 : Real.sin φ ≤ -Real.cos φ * z.2 := by
                nlinarith [le_mul_of_one_le_right hsin_pos.le (by linarith : 1 ≤ -z.1)]
              nlinarith [sq_nonneg (-Real.cos φ * z.2 - Real.sin φ),
                mul_le_of_le_one_left (sq_nonneg z.2) (Real.cos_sq_le_one φ),
                show 1 < z.1 ^ 2 by nlinarith]
          linarith [EReal.coe_le_coe_iff.mp (h1.trans hTest), sq_pos_of_pos hsin_pos]
        · exact ⟨hφ_lt, hu_eq, inter_subset_left.trans hSubΩ₀, fun _ ↦ hφ_gt.le⟩
  obtain ⟨hk3, _, _, _⟩ := bisectionSteps_spec (by norm_num : (0 : ℝ) ≤ vbar) zero_lt_one
  have hu_pi : (runBisection 1 Ω₀ k).upper = Real.pi := by
    have hk_ne : k ≠ 0 := by
      have hk_ge : 3 ≤ k := hk3
      omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    change (runBisection 1 Ω₀ k).upper = Real.pi
    rw [hm]
    exact (hRun_pi m).2.1
  let s := Real.sqrt (5 / 4)
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_gt1 : 1 < s := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hcz_eq : cz = (-s, 0) := by
    dsimp [cz, vbar, s]; rw [checkZ_def, hu_pi, Real.cos_pi, Real.sin_pi]; ext <;> simp
  refine ⟨hLI, hNotClosed, hConv, hUnbdd, hInt, hvOpt, ?_, ?_, ?_⟩
  · rw [hcz_eq]
    refine ⟨(-(1 + s) / 2, 0), (mem_segment_zero_iff (-s, 0) _).mpr
      ⟨(1 + s) / (2 * s), by positivity, (div_le_one (by positivity)).mpr (by linarith), ?_⟩,
      (hMem_iff _).mpr (Or.inr (by linarith))⟩
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero]
    field_simp [hs_pos.ne']
  · rintro ⟨zbar, ⟨hz_line, hz_Ω₀⟩, hz_min⟩
    rw [hcz_eq] at hz_line
    have hz2 : zbar.2 = 0 := (mul_eq_zero.mp (by
      linarith [show (0 : ℝ) * zbar.1 - (-s) * zbar.2 = 0 from hz_line])).resolve_left hs_pos.ne'
    have hz1 : zbar.1 < -1 := by
      rcases (hMem_iff zbar).mp hz_Ω₀ with rfl | hlt <;> [norm_num at hz2; exact hlt]
    have hlt := hz_min ((zbar.1 - 1) / 2, 0)
      ⟨by rw [hcz_eq]; simp, (hMem_iff _).mpr (Or.inr (by linarith))⟩
    rw [hz2] at hlt; nlinarith
  · ext x; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hx_con hx_min
    rw [hcz_eq, hf, hg] at hx_con
    have hx_prod : x 0 * x 1 + 2 = 0 := (mul_eq_zero.mp (by
      linarith [show (0 : ℝ) * (-x 0 ^ 2 - 1) - (-s) * (x 0 * x 1 + 2) = 0 from hx_con]
      )).resolve_left hs_pos.ne'
    have hx0_ne : x 0 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hx_prod; norm_num at hx_prod
    have hle := hx_min (show ![x 0 / 2, -4 / x 0] ∈ {y : Fin 2 → ℝ |
        cz.2 * Matrix.inhomogQuad P 0 (-1) y - cz.1 * Matrix.inhomogQuad Q 0 2 y = 0} by
      simp only [Set.mem_ofPred_eq, hcz_eq, hf, hg, zero_mul, neg_mul, zero_sub, neg_eq_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [mul_eq_zero]; right; field_simp [hx0_ne]; ring)
    dsimp only [Set.mem_ofPred_eq] at hle
    rw [hcz_eq, hf, hg, hf, hg] at hle
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, add_zero] at hle
    nlinarith [sq_pos_of_ne_zero hx0_ne]

end BisectionConvergence

end Papers.arxiv_2012_10327
