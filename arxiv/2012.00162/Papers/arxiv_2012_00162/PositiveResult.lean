module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Hruška, "A note on directional Lipschitz continuity in the Euclidean plane",
arXiv:2012.00162 (v1), https://arxiv.org/abs/2012.00162 (Real Anal. Exchange 46(2): 441-450, 2021,
DOI 10.14321/realanalexch.46.2.0441). Original paper copyright (c) 2020 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2012_00162.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Positive Result: Zajíček's Sector Lemma and $\sigma$-Porosity in the Plane

This module formalizes Section 2 of Hruška's note (`arXiv:2012.00162v1`):
1. **Zajíček's sector lemma** (`isSigmaPorous_setOf_lipschitzRel_sector_not_rel`):
   for every $d \ge 2$, $f : \mathbb{R}^d \to \mathbb{R}$, and $M \subseteq \mathbb{R}^d$, the set
   of points $x \in M$ at which $f$ is Lipschitz relative to $M \cap C(x, u, \delta, r)$ for some
   open circular sector $C(x, u, \delta, r)$ but not Lipschitz relative to $M$ is $\sigma$-porous.
2. **Main positive theorem**
   (`Papers.arxiv_2012_00162.isSigmaPorous_not_lipschitzRel_of_residual_directional`):
   for every $f : \mathbb{R}^2 \to \mathbb{R}$, letting $E$ be the set of points in
   $\mathbb{R}^2$ where $f$ is Lipschitz in residual many directions, the set
   $\{x \in E \mid f \text{ is not Lipschitz at } x \text{ relative to } E\}$ is $\sigma$-porous.
3. **Conjecture 1 (Ash--Catoiu) as a corollary**
   (`Papers.arxiv_2012_00162.volume_eq_zero_of_isSigmaPorous`,
   `volume_not_lipschitzRel_of_every_directional`): every $\sigma$-porous set in
   $\mathbb{R}^d$ has Lebesgue measure zero, confirming Conjecture 1 of `arXiv:2012.00162v1`.

## Main declarations

- `isSigmaPorous_setOf_lipschitzRel_sector_not_rel`: Lemma 1 (Zajíček's sector
  lemma) for $d \ge 2$.
- `Papers.arxiv_2012_00162.isSigmaPorous_not_lipschitzRel_of_residual_directional`: Theorem 1 of
  `arXiv:2012.00162v1`.
- `Papers.arxiv_2012_00162.volume_eq_zero_of_isPorous`,
  `Papers.arxiv_2012_00162.volume_eq_zero_of_isSigmaPorous`:
  porous and $\sigma$-porous subsets of $\mathbb{R}^d$ are Lebesgue null sets.
- `Papers.arxiv_2012_00162.volume_not_lipschitzRel_of_every_directional`: Conjecture 1 (Ash--Catoiu)
  confirmed as a consequence of Theorem 1.

## Source correspondence

- Source file: `main.tex` (`arXiv:2012.00162v1`):
  - Lemma `\label{zajicek_prop}`: `isSigmaPorous_setOf_lipschitzRel_sector_not_rel`.
  - Theorem `\label{thm1}`: `isSigmaPorous_not_lipschitzRel_of_residual_directional`.
  - Conjecture `\label{domn}`: `volume_not_lipschitzRel_of_every_directional`.
-/

public section

noncomputable section

open Filter Metric Set Topology MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2012_00162

section ZajicekLemma

/-- For `d ≥ 1`, the unit sphere `sphere (0 : EuclideanSpace ℝ (Fin d)) 1` is nonempty. -/
private lemma sphere_nonempty_of_pos {d : ℕ} (hd : 0 < d) :
    (sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := by
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  refine ⟨e0, ?_⟩
  simp [e0]

/-- Each angular-and-radius piece `A_{k,p,n,m}` in the decomposition of Zajíček's sector
exceptional set is porous. -/
private lemma isPorous_piece {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))}
    (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (k p m : ℕ)
    (hk : 0 < k) (hp : 0 < p) (hm : 0 < m) :
    IsPorous {x ∈ M | ¬ IsLipschitzAtRel f M x ∧
      ∀ y ∈ M, y ≠ x → ‖y - x‖ < (1 : ℝ) / p →
        ‖‖y - x‖⁻¹ • (y - x) - (v : EuclideanSpace ℝ (Fin d))‖ < (1 : ℝ) / m →
        |f y - f x| / ‖y - x‖ < k} := by
  set S := {x ∈ M | ¬ IsLipschitzAtRel f M x ∧
    ∀ y ∈ M, y ≠ x → ‖y - x‖ < (1 : ℝ) / p →
      ‖‖y - x‖⁻¹ • (y - x) - (v : EuclideanSpace ℝ (Fin d))‖ < (1 : ℝ) / m →
      |f y - f x| / ‖y - x‖ < k}
  rw [isPorous_iff]
  intro x hx
  rcases hx with ⟨hxM, hxNotLip, hxBound⟩
  rw [isPorousAt_iff]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hv_norm : ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  -- Porosity constant `1 / (6 * m) ∈ (0, 1)`.
  refine ⟨1 / (6 * (m : ℝ)), by positivity, ?_, fun ε hε ↦ ?_⟩
  · rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  -- Extract a sequence `y_i → x` in `M \ {x}` with difference quotient `> k * (12 * m + 4)`.
  obtain ⟨y, hy_tend, hy_prop⟩ :=
    exists_seq_of_not_isLipschitzAtRel hxNotLip ((k : ℝ) * (12 * (m : ℝ) + 4))
  -- Choose `i` large enough that `6 * m * ‖y i - x‖ < ε` and `(6 * m + 2) * ‖y i - x‖ < 1 / p`.
  let δ : ℝ := min (ε / (6 * (m : ℝ))) ((1 / (p : ℝ)) / (6 * (m : ℝ) + 2))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  rw [Metric.tendsto_atTop] at hy_tend
  obtain ⟨i, hi⟩ := hy_tend δ hδ
  have hy_dist : ‖y i - x‖ < δ := by
    simpa [dist_eq_norm] using hi i le_rfl
  rcases hy_prop i with ⟨hyiM, hyix, hyi_quot⟩
  set r : ℝ := ‖y i - x‖
  have hr_pos : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hyix)
  have hr_eps : 6 * (m : ℝ) * r < ε := by
    have h1 : r < ε / (6 * (m : ℝ)) := lt_of_lt_of_le hy_dist (min_le_left _ _)
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * (m : ℝ))).1 h1
    linarith
  have hr_p : (6 * (m : ℝ) + 2) * r < 1 / (p : ℝ) := by
    have h1 : r < (1 / (p : ℝ)) / (6 * (m : ℝ) + 2) := lt_of_lt_of_le hy_dist (min_le_right _ _)
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * (m : ℝ) + 2)).1 h1
    linarith
  set xi : EuclideanSpace ℝ (Fin d) := x - (6 * (m : ℝ) * r) • (v : EuclideanSpace ℝ (Fin d))
  have hxxi : x - xi = (6 * (m : ℝ) * r) • (v : EuclideanSpace ℝ (Fin d)) := by
    simp [xi]
  have hnorm_xxi : ‖x - xi‖ = 6 * (m : ℝ) * r := by
    rw [hxxi, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hv_norm, mul_one]
  have hxxi_ne : x ≠ xi := by
    intro h
    have : ‖x - xi‖ = 0 := by simp [h]
    linarith [hnorm_xxi, show (0 : ℝ) < 6 * (m : ℝ) * r by positivity]
  have hxi_ball : xi ∈ ball x ε := by
    rw [mem_ball, dist_comm, dist_eq_norm, hnorm_xxi]
    exact hr_eps
  have hrad_eq : (1 / (6 * (m : ℝ))) * ‖x - xi‖ = r := by
    rw [hnorm_xxi]
    field_simp [hm_pos.ne']
  refine ⟨xi, hxi_ball, hxxi_ne, ?_⟩
  rw [hrad_eq, eq_empty_iff_forall_notMem]
  intro z ⟨hz_ball, hzS⟩
  rcases hzS with ⟨_, _, hzBound⟩
  have hz_dist : ‖z - xi‖ < r := by
    simpa [mem_ball, dist_eq_norm] using hz_ball
  have hxz_lo : 6 * (m : ℝ) * r - r < ‖x - z‖ := by
    have htri : ‖x - xi‖ ≤ ‖x - z‖ + ‖z - xi‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - xi)
    linarith [hnorm_xxi, hz_dist]
  have hxz_hi : ‖x - z‖ < 6 * (m : ℝ) * r + r := by
    have htri : ‖x - z‖ ≤ ‖x - xi‖ + ‖xi - z‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - xi) (xi - z)
    rw [norm_sub_rev xi z] at htri
    linarith [hnorm_xxi, hz_dist]
  have hyz_lo : 6 * (m : ℝ) * r - 2 * r < ‖y i - z‖ := by
    have htri : ‖x - z‖ ≤ ‖y i - x‖ + ‖y i - z‖ := by
      have h1 : x - z = (x - y i) + (y i - z) := by abel
      rw [h1]
      calc
        ‖(x - y i) + (y i - z)‖ ≤ ‖x - y i‖ + ‖y i - z‖ := norm_add_le _ _
        _ = ‖y i - x‖ + ‖y i - z‖ := by rw [norm_sub_rev]
    linarith [hxz_lo]
  have hyz_hi : ‖y i - z‖ < 6 * (m : ℝ) * r + 2 * r := by
    have htri : ‖y i - z‖ ≤ ‖y i - x‖ + ‖x - z‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y i - x) (x - z)
    linarith [hxz_hi]
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hxz_pos : 0 < ‖x - z‖ := by nlinarith
  have hyz_pos : 0 < ‖y i - z‖ := by nlinarith
  have hxz_ne : x ≠ z := sub_ne_zero.1 (norm_pos_iff.1 hxz_pos)
  have hyz_ne : y i ≠ z := sub_ne_zero.1 (norm_pos_iff.1 hyz_pos)
  have hxz_p : ‖x - z‖ < 1 / (p : ℝ) := by nlinarith
  have hyz_p : ‖y i - z‖ < 1 / (p : ℝ) := by nlinarith
  -- Unit vector of `x - xi` equals `v`.
  have hunit_xxi : ‖x - xi‖⁻¹ • (x - xi) = (v : EuclideanSpace ℝ (Fin d)) := by
    rw [hnorm_xxi, hxxi, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hxxi_sub_ne : x - xi ≠ 0 := sub_ne_zero.2 hxxi_ne
  -- Angular estimate for `x - z`.
  have hang_x : ‖‖x - z‖⁻¹ • (x - z) - (v : EuclideanSpace ℝ (Fin d))‖ < 1 / (m : ℝ) := by
    rw [← hunit_xxi]
    calc
      ‖‖x - z‖⁻¹ • (x - z) - ‖x - xi‖⁻¹ • (x - xi)‖
        ≤ (2 / ‖x - xi‖) * ‖(x - z) - (x - xi)‖ :=
          norm_div_norm_sub_div_norm_le (sub_ne_zero.2 hxz_ne) hxxi_sub_ne
      _ = (2 / (6 * (m : ℝ) * r)) * ‖xi - z‖ := by
          rw [hnorm_xxi]
          congr 2
          abel
      _ < (2 / (6 * (m : ℝ) * r)) * r := by
          rw [norm_sub_rev]
          exact mul_lt_mul_of_pos_left hz_dist (by positivity)
      _ = 1 / (3 * (m : ℝ)) := by field_simp [hm_pos.ne', hr_pos.ne']; ring
      _ < 1 / (m : ℝ) := by
          rw [one_div_lt_one_div (by positivity) hm_pos]
          linarith
  -- Angular estimate for `y i - z`.
  have hang_y : ‖‖y i - z‖⁻¹ • (y i - z) - (v : EuclideanSpace ℝ (Fin d))‖ < 1 / (m : ℝ) := by
    rw [← hunit_xxi]
    have hdiff : ‖(y i - z) - (x - xi)‖ < 2 * r := by
      have h1 : (y i - z) - (x - xi) = (y i - x) + (xi - z) := by abel
      rw [h1]
      calc
        ‖(y i - x) + (xi - z)‖ ≤ ‖y i - x‖ + ‖xi - z‖ := norm_add_le _ _
        _ = r + ‖z - xi‖ := by rw [norm_sub_rev xi z]
        _ < r + r := by linarith [hz_dist]
        _ = 2 * r := by ring
    calc
      ‖‖y i - z‖⁻¹ • (y i - z) - ‖x - xi‖⁻¹ • (x - xi)‖
        ≤ (2 / ‖x - xi‖) * ‖(y i - z) - (x - xi)‖ :=
          norm_div_norm_sub_div_norm_le (sub_ne_zero.2 hyz_ne) hxxi_sub_ne
      _ < (2 / (6 * (m : ℝ) * r)) * (2 * r) := by
          rw [hnorm_xxi]
          exact mul_lt_mul_of_pos_left hdiff (by positivity)
      _ = 2 / (3 * (m : ℝ)) := by field_simp [hm_pos.ne', hr_pos.ne']; ring
      _ < 1 / (m : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) hm_pos]
          linarith
  -- Apply the sector Lipschitz bound at `z` to both `x` and `y i`.
  have hfxz : |f x - f z| < (k : ℝ) * ‖x - z‖ :=
    (div_lt_iff₀ hxz_pos).1 (hzBound x hxM hxz_ne hxz_p hang_x)
  have hfyz : |f (y i) - f z| < (k : ℝ) * ‖y i - z‖ :=
    (div_lt_iff₀ hyz_pos).1 (hzBound (y i) hyiM hyz_ne hyz_p hang_y)
  have hfxy : r * ((k : ℝ) * (12 * (m : ℝ) + 4)) < |f (y i) - f x| := by
    have := (lt_div_iff₀ hr_pos).1 hyi_quot
    linarith
  have htri_f : |f (y i) - f x| ≤ |f (y i) - f z| + |f x - f z| := by
    have h1 : f (y i) - f x = (f (y i) - f z) - (f x - f z) := by ring
    rw [h1]
    exact abs_sub _ _
  have hfinal : |f (y i) - f x| < (k : ℝ) * (12 * (m : ℝ) * r + 3 * r) := by
    nlinarith
  nlinarith

/-- Zajíček's sector lemma: for $d \ge 2$, any function $f : \mathbb{R}^d \to \mathbb{R}$, and
any subset $M \subseteq \mathbb{R}^d$, the set of points $x \in M$ for which there exists an
open circular sector $C(x, u, \delta, r)$ ($\delta, r > 0$) such that $f$ is Lipschitz at $x$
relative to $M \cap C(x, u, \delta, r)$ but not Lipschitz at $x$ relative to $M$ is
$\sigma$-porous. -/
theorem isSigmaPorous_setOf_lipschitzRel_sector_not_rel {d : ℕ} (hd : 2 ≤ d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : Set (EuclideanSpace ℝ (Fin d))) :
    IsSigmaPorous {x ∈ M |
      (∃ (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (δ : ℝ) (r : ℝ),
        0 < δ ∧ 0 < r ∧ IsLipschitzAtRel f (M ∩ circularSector x u δ r) x) ∧
      ¬ IsLipschitzAtRel f M x} := by
  set A := {x ∈ M |
    (∃ (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (δ : ℝ) (r : ℝ),
      0 < δ ∧ 0 < r ∧ IsLipschitzAtRel f (M ∩ circularSector x u δ r) x) ∧
    ¬ IsLipschitzAtRel f M x}
  -- Choose a countable dense sequence `v : ℕ → sphere 0 1`.
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (sphere_nonempty_of_pos (by omega)).to_subtype
  obtain ⟨v, hv_dense⟩ :=
    TopologicalSpace.exists_dense_seq (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
  let S : (ℕ × ℕ × ℕ × ℕ) → Set (EuclideanSpace ℝ (Fin d)) := fun ⟨k, p, n, m⟩ ↦
    {x ∈ M | ¬ IsLipschitzAtRel f M x ∧
      ∀ y ∈ M, y ≠ x → ‖y - x‖ < (1 : ℝ) / ((p + 1 : ℕ) : ℝ) →
        ‖‖y - x‖⁻¹ • (y - x) - (v n : EuclideanSpace ℝ (Fin d))‖ < (1 : ℝ) / ((m + 1 : ℕ) : ℝ) →
        |f y - f x| / ‖y - x‖ < ((k + 1 : ℕ) : ℝ)}
  have hS_porous : ∀ idx, IsPorous (S idx) := fun ⟨k, p, n, m⟩ ↦
    isPorous_piece (f := f) (M := M) (v n) (k + 1) (p + 1) (m + 1)
      (Nat.succ_pos k) (Nat.succ_pos p) (Nat.succ_pos m)
  have hsub : A ⊆ ⋃ idx, S idx := by
    intro x ⟨hxM, ⟨u, δ, r, hδ, hr, hLipSec⟩, hxNotLip⟩
    rw [isLipschitzAtRel_iff_exists_bound] at hLipSec
    rcases hLipSec with ⟨C, hC, r', hr', hbd⟩
    obtain ⟨k, hk⟩ := exists_nat_gt C
    obtain ⟨p, hp⟩ := exists_nat_one_div_lt (lt_min hr hr')
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hδ)
    -- Pick `n` so that `‖v n - u‖ < 1 / (m + 1)`.
    have hopen : IsOpen (ball u ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) := isOpen_ball
    have hne : (ball u ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))).Nonempty :=
      ⟨u, mem_ball_self (by positivity)⟩
    obtain ⟨_, hvn, n, rfl⟩ := hv_dense.inter_open_nonempty _ hopen hne
    have hvn_dist : ‖(v n : EuclideanSpace ℝ (Fin d)) - (u : EuclideanSpace ℝ (Fin d))‖ <
        (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      simpa [mem_ball, Subtype.dist_eq, dist_eq_norm] using hvn
    refine mem_iUnion.2 ⟨(k, p, n, m), hxM, hxNotLip, fun y hyM hyx hyr hyang ↦ ?_⟩
    have hp' : (1 : ℝ) / ((p + 1 : ℕ) : ℝ) < min r r' := by
      simpa [Nat.cast_add, Nat.cast_one] using hp
    have hm' : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) < δ / 2 := by
      simpa [Nat.cast_add, Nat.cast_one] using hm
    have hyr_r : ‖y - x‖ < r :=
      hyr.trans (hp'.trans_le (min_le_left _ _))
    have hyr_r' : ‖y - x‖ < r' :=
      hyr.trans (hp'.trans_le (min_le_right _ _))
    have hyang_u : ‖‖y - x‖⁻¹ • (y - x) - (u : EuclideanSpace ℝ (Fin d))‖ < δ := by
      have htri : ‖‖y - x‖⁻¹ • (y - x) - (u : EuclideanSpace ℝ (Fin d))‖ ≤
          ‖‖y - x‖⁻¹ • (y - x) - (v n : EuclideanSpace ℝ (Fin d))‖ +
            ‖(v n : EuclideanSpace ℝ (Fin d)) - (u : EuclideanSpace ℝ (Fin d))‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (‖y - x‖⁻¹ • (y - x) - (v n : EuclideanSpace ℝ (Fin d)))
            ((v n : EuclideanSpace ℝ (Fin d)) - (u : EuclideanSpace ℝ (Fin d)))
      linarith
    have hy_sec : y ∈ M ∩ circularSector x u δ r :=
      ⟨hyM, mem_circularSector_iff.2 ⟨hyx, hyang_u, hyr_r⟩⟩
    have hlt_C := hbd y hy_sec hyx hyr_r'
    exact hlt_C.trans (by exact_mod_cast hk.trans_le (by exact_mod_cast Nat.le_succ k))
  exact (isSigmaPorous_iUnion_of_countable hS_porous).subset hsub

end ZajicekLemma

section PlanarPositiveTheorem

/-- Determinant of two planar vectors in `EuclideanSpace ℝ (Fin 2)`. -/
private def det2 (a b : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a 0 * b 1 - a 1 * b 0

/-- Two vectors in `ℝ²` with `det2 a b = 0` and `a ≠ 0` are proportional: `b = c • a`. -/
private lemma exists_smul_eq_of_det2_eq_zero {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ≠ 0) (hdet : det2 a b = 0) : ∃ c : ℝ, b = c • a := by
  have ha01 : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply ha
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hd : a 0 * b 1 = a 1 * b 0 := sub_eq_zero.1 hdet
  rcases ha01 with h0 | h1
  · refine ⟨b 0 / a 0, ?_⟩
    ext i
    fin_cases i
    · change b 0 = (b 0 / a 0) * a 0
      field_simp [h0]
    · change b 1 = (b 0 / a 0) * a 1
      field_simp [h0]
      linarith
  · refine ⟨b 1 / a 1, ?_⟩
    ext i
    fin_cases i
    · change b 0 = (b 1 / a 1) * a 0
      field_simp [h1]
      linarith
    · change b 1 = (b 1 / a 1) * a 1
      field_simp [h1]

/-- For unit vectors `u, w ∈ sphere 0 1` in `ℝ²`, if `u ≠ w` and `u ≠ -w`, then `det2 u w ≠ 0`. -/
private lemma det2_ne_zero_of_ne_pm {u w : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hne : u ≠ w) (hne_neg : u ≠ -w) :
    det2 u w ≠ 0 := by
  intro hdet
  have hu_ne : u ≠ 0 := by intro h; simp [h] at hu
  obtain ⟨c, hc⟩ := exists_smul_eq_of_det2_eq_zero hu_ne hdet
  have hc_abs : |c| = 1 := by
    have h1 : ‖w‖ = |c| * ‖u‖ := by rw [hc, norm_smul, Real.norm_eq_abs]
    rw [hu, hw, mul_one] at h1
    exact h1.symm
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 hc_abs with rfl | rfl
  · exact hne (by simpa using hc.symm)
  · exact hne_neg (by simp [hc])

/-- If `S ⊆ sphere 0 1` is dense in an open ball around `w₀ = (y - x)/‖y - x‖` in `ℝ²` and `u` is
a unit vector not parallel to `y - x`, then for every `ε > 0` there exist `t ∈ (0, ε)`, `w ∈ S`,
and `s > 0` such that `y + t • u - x = s • w`. -/
private lemma exists_small_pos_ray_mem {x y u : EuclideanSpace ℝ (Fin 2)}
    {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    {v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    {δ : ℝ} (hdense : ball v δ ⊆ closure S)
    (hyx : y ≠ x)
    (hy_ang : ‖‖y - x‖⁻¹ • (y - x) - (v : EuclideanSpace ℝ (Fin 2))‖ < δ)
    (hu_norm : ‖u‖ = 1)
    (hu_ne1 : u ≠ ‖y - x‖⁻¹ • (y - x))
    (hu_ne2 : u ≠ -(‖y - x‖⁻¹ • (y - x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ ∃ w ∈ S, ∃ s : ℝ, 0 < s ∧
      y + t • u - x = s • (w : EuclideanSpace ℝ (Fin 2)) := by
  set a : EuclideanSpace ℝ (Fin 2) := y - x
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
  set w0_vec : EuclideanSpace ℝ (Fin 2) := ‖a‖⁻¹ • a
  have hw0_norm : ‖w0_vec‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha_pos), inv_mul_cancel₀ ha_pos.ne']
  set w0 : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨w0_vec, by simpa [mem_sphere_zero_iff_norm]⟩
  have hdet_w0u : det2 w0_vec u ≠ 0 := det2_ne_zero_of_ne_pm hw0_norm hu_norm hu_ne1.symm
    (fun h ↦ hu_ne2 (by rw [h, neg_neg]))
  have hdet_au : det2 a u ≠ 0 := by
    have h1 : det2 w0_vec u = ‖a‖⁻¹ * det2 a u := by
      simp only [det2, w0_vec, PiLp.smul_apply, smul_eq_mul]
      ring
    intro h0
    rw [h0, mul_zero] at h1
    exact hdet_w0u h1
  have hlin_ne : ∀ t : ℝ, a + t • u ≠ 0 := by
    intro t ht
    have : det2 (a + t • u) u = 0 := by simp [ht, det2]
    have h2 : det2 (a + t • u) u = det2 a u := by
      simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h2] at this
    exact hdet_au this
  let γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun t ↦
    ⟨‖a + t • u‖⁻¹ • (a + t • u), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 (norm_pos_iff.2 (hlin_ne t))),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hlin_ne t))]⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun t : ℝ ↦ a + t • u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (h1.norm.inv₀ fun t ↦ norm_ne_zero_iff.2 (hlin_ne t)).smul h1
  have hγ0 : γ 0 = w0 := by
    ext i
    simp [γ, w0, w0_vec]
  have hw0_in : w0 ∈ ball v δ := by
    simpa [mem_ball, Subtype.dist_eq, dist_eq_norm, w0, w0_vec] using hy_ang
  have hopen_pre : IsOpen (γ ⁻¹' ball v δ) := isOpen_ball.preimage hγ_cont
  have h0_in : (0 : ℝ) ∈ γ ⁻¹' ball v δ := by simpa [hγ0] using hw0_in
  rcases Metric.isOpen_iff.1 hopen_pre 0 h0_in with ⟨η, hη, hη_sub⟩
  let t₁ : ℝ := min (ε / 2) (η / 2)
  have ht₁_pos : 0 < t₁ := lt_min (half_pos hε) (half_pos hη)
  have ht₁_lt_ε : t₁ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have ht₁_lt_η : t₁ < η := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη)
  set t₀ : ℝ := t₁ / 2
  have ht₀_pos : 0 < t₀ := half_pos ht₁_pos
  have ht₀_lt : t₀ < t₁ := half_lt_self ht₁_pos
  set w₁ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := γ t₀
  have hw₁_in : w₁ ∈ ball v δ := by
    apply hη_sub
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact ht₀_lt.trans ht₁_lt_η
  have hdet_w₁u : det2 (w₁ : EuclideanSpace ℝ (Fin 2)) u =
      ‖a + t₀ • u‖⁻¹ * det2 a u := by
    simp only [w₁, γ, det2, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hdet_w₁u_ne : det2 (w₁ : EuclideanSpace ℝ (Fin 2)) u ≠ 0 := by
    rw [hdet_w₁u]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (hlin_ne t₀))) hdet_au
  have hdet_aw₁ : det2 a (w₁ : EuclideanSpace ℝ (Fin 2)) =
      ‖a + t₀ • u‖⁻¹ * (t₀ * det2 a u) := by
    simp only [w₁, γ, det2, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hnorm_t₀_ne : ‖a + t₀ • u‖ ≠ 0 := norm_ne_zero_iff.2 (hlin_ne t₀)
  have ht_val : det2 a (w₁ : EuclideanSpace ℝ (Fin 2)) /
      det2 (w₁ : EuclideanSpace ℝ (Fin 2)) u = t₀ := by
    rw [hdet_aw₁, hdet_w₁u]
    field_simp [hnorm_t₀_ne, hdet_au]
  have hs_val : det2 a u / det2 (w₁ : EuclideanSpace ℝ (Fin 2)) u = ‖a + t₀ • u‖ := by
    rw [hdet_w₁u]
    field_simp [hnorm_t₀_ne, hdet_au]
  let tFun : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ :=
    fun w ↦ det2 a (w : EuclideanSpace ℝ (Fin 2)) / det2 (w : EuclideanSpace ℝ (Fin 2)) u
  let sFun : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ :=
    fun w ↦ det2 a u / det2 (w : EuclideanSpace ℝ (Fin 2)) u
  have hcont_coord : ∀ i : Fin 2, Continuous (fun w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (w : EuclideanSpace ℝ (Fin 2)) i) := fun i ↦
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  have hcont_det_aw : Continuous (fun w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      det2 a (w : EuclideanSpace ℝ (Fin 2))) :=
    (continuous_const.mul (hcont_coord 1)).sub (continuous_const.mul (hcont_coord 0))
  have hcont_det_wu : Continuous (fun w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      det2 (w : EuclideanSpace ℝ (Fin 2)) u) :=
    ((hcont_coord 0).mul continuous_const).sub ((hcont_coord 1).mul continuous_const)
  have htFun_cont : ContinuousAt tFun w₁ :=
    hcont_det_aw.continuousAt.div hcont_det_wu.continuousAt hdet_w₁u_ne
  have hsFun_cont : ContinuousAt sFun w₁ :=
    continuousAt_const.div hcont_det_wu.continuousAt hdet_w₁u_ne
  let U : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ball v δ ∩ {w | det2 (w : EuclideanSpace ℝ (Fin 2)) u ≠ 0} ∩
      (tFun ⁻¹' Ioo 0 t₁) ∩ (sFun ⁻¹' Ioi 0)
  have htFun_w₁ : tFun w₁ = t₀ := ht_val
  have hsFun_w₁ : sFun w₁ = ‖a + t₀ • u‖ := hs_val
  have hU_mem : U ∈ 𝓝 w₁ := by
    refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem ?_ ?_) ?_) ?_
    · exact isOpen_ball.mem_nhds hw₁_in
    · exact (isOpen_ne.preimage hcont_det_wu).mem_nhds hdet_w₁u_ne
    · exact htFun_cont.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by rw [htFun_w₁]; exact ⟨ht₀_pos, ht₀_lt⟩))
    · exact hsFun_cont.preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (by rw [hsFun_w₁]; exact norm_pos_iff.2 (hlin_ne t₀)))
  have hw₁_cl : w₁ ∈ closure S := hdense hw₁_in
  rw [mem_closure_iff_nhds] at hw₁_cl
  obtain ⟨w, hwU, hwS⟩ := hw₁_cl U hU_mem
  rcases hwU with ⟨⟨⟨_, hw_det_ne⟩, ⟨ht_pos, ht_lt⟩⟩, hs_pos⟩
  have hdet_ne : det2 (w : EuclideanSpace ℝ (Fin 2)) u ≠ 0 := hw_det_ne
  refine ⟨tFun w, ht_pos, ht_lt.trans ht₁_lt_ε, w, hwS, sFun w, hs_pos, ?_⟩
  -- Algebraic identity: `a + tFun w • u = sFun w • w` in `ℝ²` (Cramer's rule).
  have hcr0 : a 0 + tFun w * u 0 = sFun w * (w : EuclideanSpace ℝ (Fin 2)) 0 := by
    have hD : (w : EuclideanSpace ℝ (Fin 2)) 0 * u 1 - (w : EuclideanSpace ℝ (Fin 2)) 1 * u 0 ≠ 0 :=
      hdet_ne
    dsimp only [tFun, sFun, det2]
    field_simp [hD]
    ring
  have hcr1 : a 1 + tFun w * u 1 = sFun w * (w : EuclideanSpace ℝ (Fin 2)) 1 := by
    have hD : (w : EuclideanSpace ℝ (Fin 2)) 0 * u 1 - (w : EuclideanSpace ℝ (Fin 2)) 1 * u 0 ≠ 0 :=
      hdet_ne
    dsimp only [tFun, sFun, det2]
    field_simp [hD]
    ring
  ext i
  fin_cases i
  · change y 0 + tFun w * u 0 - x 0 = sFun w * (w : EuclideanSpace ℝ (Fin 2)) 0
    have ha0 : a 0 = y 0 - x 0 := rfl
    linarith [hcr0, ha0]
  · change y 1 + tFun w * u 1 - x 1 = sFun w * (w : EuclideanSpace ℝ (Fin 2)) 1
    have ha1 : a 1 = y 1 - x 1 := rfl
    linarith [hcr1, ha1]

/-- In `ℝ²`, the unit sphere `sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` is a `BaireSpace`
(being a closed subset of the complete metric space `EuclideanSpace ℝ (Fin 2)`). -/
private lemma baireSpace_sphere_fin2 :
    BaireSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have : CompleteSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isClosed_sphere.completeSpace_coe
  infer_instance

/-- Every singleton in the planar unit sphere `sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` is nowhere
dense. -/
private lemma isNowhereDense_singleton_sphere_fin2
    (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : IsNowhereDense ({z} : Set _) := by
  rw [isClosed_singleton.isNowhereDense_iff, eq_empty_iff_forall_notMem]
  intro z' hz'
  have hzz : z' = z := interior_subset hz'
  subst hzz
  rcases Metric.isOpen_iff.1 isOpen_interior z' hz' with ⟨ρ, hρ, hρ_sub⟩
  let θ : ℝ := min (ρ / 2) (1 / 2)
  have hθ_pos : 0 < θ := lt_min (half_pos hρ) (by norm_num)
  have hθ_lt_ρ : θ < ρ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ)
  let z_rot_vec : EuclideanSpace ℝ (Fin 2) :=
    WithLp.equiv 2 (Fin 2 → ℝ) |>.symm
      ![Real.cos θ * (z' : EuclideanSpace ℝ (Fin 2)) 0 -
          Real.sin θ * (z' : EuclideanSpace ℝ (Fin 2)) 1,
        Real.sin θ * (z' : EuclideanSpace ℝ (Fin 2)) 0 +
          Real.cos θ * (z' : EuclideanSpace ℝ (Fin 2)) 1]
  have hz'_sq : ((z' : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
      ((z' : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1 := by
    have h1 : ‖(z' : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      have := mem_sphere_zero_iff_norm.1 z'.property
      rw [this, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h1
  have hrot_sq : (z_rot_vec 0) ^ 2 + (z_rot_vec 1) ^ 2 = 1 := by
    have hsc := Real.sin_sq_add_cos_sq θ
    change (Real.cos θ * (z' : EuclideanSpace ℝ (Fin 2)) 0 -
        Real.sin θ * (z' : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 +
      (Real.sin θ * (z' : EuclideanSpace ℝ (Fin 2)) 0 +
        Real.cos θ * (z' : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1
    nlinarith [hsc, hz'_sq]
  have hrot_norm : ‖z_rot_vec‖ = 1 := by
    have hsq : ‖z_rot_vec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hrot_sq
    nlinarith [norm_nonneg z_rot_vec]
  let z_rot : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨z_rot_vec, by simpa [mem_sphere_zero_iff_norm]⟩
  have hdist_sq : ‖z_rot_vec - (z' : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      2 - 2 * Real.cos θ := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hsc := Real.sin_sq_add_cos_sq θ
    change (Real.cos θ * (z' : EuclideanSpace ℝ (Fin 2)) 0 -
        Real.sin θ * (z' : EuclideanSpace ℝ (Fin 2)) 1 -
        (z' : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
      (Real.sin θ * (z' : EuclideanSpace ℝ (Fin 2)) 0 +
        Real.cos θ * (z' : EuclideanSpace ℝ (Fin 2)) 1 -
        (z' : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 2 - 2 * Real.cos θ
    nlinarith [hsc, hz'_sq]
  have hcos_lt : Real.cos θ < 1 := by
    have hθ_lt_pi : θ < Real.pi := by
      have : θ ≤ 1 / 2 := min_le_right _ _
      linarith [Real.two_le_pi]
    have h := Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le)
      ⟨hθ_pos.le, hθ_lt_pi.le⟩ hθ_pos
    simpa using h
  have hcos_ge : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
  have hdist_lt : ‖z_rot_vec - (z' : EuclideanSpace ℝ (Fin 2))‖ < ρ := by
    have hsq_le : ‖z_rot_vec - (z' : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ θ ^ 2 := by
      linarith [hdist_sq, hcos_ge]
    have hle : ‖z_rot_vec - (z' : EuclideanSpace ℝ (Fin 2))‖ ≤ θ := by
      nlinarith [norm_nonneg (z_rot_vec - (z' : EuclideanSpace ℝ (Fin 2))), hθ_pos]
    exact hle.trans_lt hθ_lt_ρ
  have hrot_ne : z_rot ≠ z' := by
    intro heq
    have : ‖z_rot_vec - (z' : EuclideanSpace ℝ (Fin 2))‖ = 0 := by
      have hveq : z_rot_vec = (z' : EuclideanSpace ℝ (Fin 2)) := congrArg Subtype.val heq
      simp [hveq]
    rw [this] at hdist_sq
    linarith
  have hrot_in : z_rot ∈ ball z' ρ := by
    simpa [mem_ball, Subtype.dist_eq, dist_eq_norm, z_rot] using hdist_lt
  exact hrot_ne (interior_subset (hρ_sub hrot_in))

/-- Planar residual-directional Lipschitz theorem: for $f : \mathbb{R}^2 \to \mathbb{R}$, let
$E = \{x \in \mathbb{R}^2 \mid f \text{ is Lipschitz at } x \text{ in residual many directions}\}$.
Then the set
$$F = \{x \in E \mid f \text{ is not Lipschitz at } x \text{ relative to } E\}$$
is $\sigma$-porous. -/
theorem isSigmaPorous_not_lipschitzRel_of_residual_directional
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    let E := {x : EuclideanSpace ℝ (Fin 2) | IsResidualDirectionalLipschitzAt f x}
    IsSigmaPorous {x ∈ E | ¬ IsLipschitzAtRel f E x} := by
  intro E
  have : BaireSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := baireSpace_sphere_fin2
  have hsector : ∀ x ∈ E,
      ∃ (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (δ : ℝ) (r : ℝ),
        0 < δ ∧ 0 < r ∧ IsLipschitzAtRel f (E ∩ circularSector x v δ r) x := by
    intro x hxE
    let S : ℕ → Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun n ↦
      {u | ∀ h : ℝ, 0 < h → h < (1 : ℝ) / ((n + 1 : ℕ) : ℝ) →
        |f (x + h • (u : EuclideanSpace ℝ (Fin 2))) - f x| / h < ((n + 1 : ℕ) : ℝ)}
    let S0 : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      {u | ¬ IsDirectionalLipschitzAt f x u}
    have hS0_meagre : IsMeagre S0 := isResidualDirectionalLipschitzAt_iff.1 hxE
    have hcover : (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) ⊆
        S0 ∪ ⋃ n : ℕ, S n := by
      intro u _
      by_cases hu : IsDirectionalLipschitzAt f x u
      · right
        rw [isDirectionalLipschitzAt_iff_exists_nat] at hu
        rcases hu with ⟨n, hn, hbd⟩
        cases n with
        | zero => omega
        | succ k => exact mem_iUnion.2 ⟨k, hbd⟩
      · exact Or.inl hu
    have hex_not_nd : ∃ n : ℕ, ¬ IsNowhereDense (S n) := by
      by_contra h_all
      push Not at h_all
      have hU_meagre : IsMeagre (⋃ n : ℕ, S n) :=
        isMeagre_iUnion fun n ↦ (h_all n).isMeagre
      have huniv_meagre : IsMeagre (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
        (hS0_meagre.union hU_meagre).mono hcover
      have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
        (sphere_nonempty_of_pos (by omega : 0 < 2)).to_subtype
      exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty huniv_meagre
    rcases hex_not_nd with ⟨n, hn⟩
    rw [IsNowhereDense] at hn
    obtain ⟨v, hv_int⟩ := Set.nonempty_iff_ne_empty.2 hn
    rcases Metric.isOpen_iff.1 isOpen_interior v hv_int with ⟨δ, hδ, hball_sub⟩
    have hdense : ball v δ ⊆ closure (S n) := hball_sub.trans interior_subset
    refine ⟨v, δ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ), hδ, by positivity, ?_⟩
    rw [isLipschitzAtRel_iff_exists_bound]
    refine ⟨(n + 2 : ℝ), by positivity, (1 : ℝ) / ((n + 1 : ℕ) : ℝ), by positivity,
      fun y ⟨hyE, hyC⟩ hyx _ ↦ ?_⟩
    rw [mem_circularSector_iff] at hyC
    rcases hyC with ⟨_, hy_ang, hy_rad⟩
    let w_vec : EuclideanSpace ℝ (Fin 2) := ‖y - x‖⁻¹ • (y - x)
    have hnorm_yx : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
    have hw_norm : ‖w_vec‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hnorm_yx),
        inv_mul_cancel₀ hnorm_yx.ne']
    let w_pt : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨w_vec, by simpa [mem_sphere_zero_iff_norm]⟩
    let nw_pt : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨-w_vec, by simpa [mem_sphere_zero_iff_norm, norm_neg]⟩
    have hyE_meagre : IsMeagre {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        ¬ IsDirectionalLipschitzAt f y u} :=
      isResidualDirectionalLipschitzAt_iff.1 hyE
    have hbad_meagre : IsMeagre ({u | ¬ IsDirectionalLipschitzAt f y u} ∪ {w_pt} ∪ {nw_pt}) :=
      (hyE_meagre.union (isNowhereDense_singleton_sphere_fin2 w_pt).isMeagre).union
        (isNowhereDense_singleton_sphere_fin2 nw_pt).isMeagre
    have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (sphere_nonempty_of_pos (by omega : 0 < 2)).to_subtype
    have hnot_univ : ({u | ¬ IsDirectionalLipschitzAt f y u} ∪ {w_pt} ∪ {nw_pt}) ≠ univ := by
      intro h
      rw [h] at hbad_meagre
      exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty hbad_meagre
    obtain ⟨u, hu_not_bad⟩ := Set.ne_univ_iff_exists_notMem _ |>.1 hnot_univ
    simp only [mem_union, mem_ofPred_eq, mem_singleton_iff, not_or, not_not] at hu_not_bad
    rcases hu_not_bad with ⟨⟨hu_lip, hu_ne_w⟩, hu_ne_nw⟩
    have hu_norm : ‖(u : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
      mem_sphere_zero_iff_norm.1 u.property
    have hu_ne1 : (u : EuclideanSpace ℝ (Fin 2)) ≠ w_vec :=
      fun h ↦ hu_ne_w (Subtype.ext h)
    have hu_ne2 : (u : EuclideanSpace ℝ (Fin 2)) ≠ -w_vec :=
      fun h ↦ hu_ne_nw (Subtype.ext h)
    have hgap : 0 < (1 : ℝ) / ((n + 1 : ℕ) : ℝ) - ‖y - x‖ := sub_pos.2 hy_rad
    have hstep : ∀ i : ℕ, ∃ t : ℝ, 0 < t ∧
        t < min ((1 : ℝ) / (i + 1)) (((1 : ℝ) / ((n + 1 : ℕ) : ℝ) - ‖y - x‖) / 2) ∧
        |f (y + t • (u : EuclideanSpace ℝ (Fin 2))) - f x| /
          ‖y + t • (u : EuclideanSpace ℝ (Fin 2)) - x‖ < ((n + 1 : ℕ) : ℝ) := by
      intro i
      let εi : ℝ := min ((1 : ℝ) / (i + 1)) (((1 : ℝ) / ((n + 1 : ℕ) : ℝ) - ‖y - x‖) / 2)
      have hεi : 0 < εi := lt_min (by positivity) (half_pos hgap)
      obtain ⟨t, ht0, htε, w, hwS, s, hs0, heq⟩ :=
        exists_small_pos_ray_mem hdense hyx hy_ang hu_norm hu_ne1 hu_ne2 hεi
      have hwnorm : ‖(w : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
        mem_sphere_zero_iff_norm.1 w.property
      have hs_eq : ‖y + t • (u : EuclideanSpace ℝ (Fin 2)) - x‖ = s := by
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hwnorm, mul_one]
      have hs_lt : s < (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        rw [← hs_eq]
        have h1 : y + t • (u : EuclideanSpace ℝ (Fin 2)) - x =
            (y - x) + t • (u : EuclideanSpace ℝ (Fin 2)) := by abel
        rw [h1]
        calc
          ‖(y - x) + t • (u : EuclideanSpace ℝ (Fin 2))‖
            ≤ ‖y - x‖ + ‖t • (u : EuclideanSpace ℝ (Fin 2))‖ := norm_add_le _ _
          _ = ‖y - x‖ + t := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hu_norm, mul_one]
          _ < ‖y - x‖ + (((1 : ℝ) / ((n + 1 : ℕ) : ℝ) - ‖y - x‖) / 2) := by
              linarith [lt_of_lt_of_le htε (min_le_right _ _)]
          _ < (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by linarith
      have hy_eq : y + t • (u : EuclideanSpace ℝ (Fin 2)) =
          x + s • (w : EuclideanSpace ℝ (Fin 2)) := by
        rw [← heq]
        abel
      refine ⟨t, ht0, htε, ?_⟩
      rw [hs_eq, hy_eq]
      exact hwS s hs0 hs_lt
    choose t ht0 htε hbd_t using hstep
    have ht_tend : Tendsto t atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall ht0)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun i hi ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (ht0 i)]
      calc
        t i < (1 : ℝ) / ((i : ℝ) + 1) := lt_of_lt_of_le (htε i) (min_le_left _ _)
        _ ≤ (1 : ℝ) / ((N : ℝ) + 1) := by gcongr
        _ < ε := hN
    have hf_tend : Tendsto (fun i ↦ f (y + t i • (u : EuclideanSpace ℝ (Fin 2)))) atTop (𝓝 (f y)) :=
      hu_lip.tendsto_nhdsGT.comp ht_tend
    have hnorm_tend : Tendsto (fun i ↦ ‖y + t i • (u : EuclideanSpace ℝ (Fin 2)) - x‖)
        atTop (𝓝 ‖y - x‖) := by
      have ht0_tend : Tendsto t atTop (𝓝 0) := ht_tend.mono_right nhdsWithin_le_nhds
      have hvec : Tendsto (fun i ↦ y + t i • (u : EuclideanSpace ℝ (Fin 2)) - x)
          atTop (𝓝 (y - x)) := by
        have hsmul := ht0_tend.smul_const (u : EuclideanSpace ℝ (Fin 2))
        simpa using (tendsto_const_nhds.add hsmul).sub tendsto_const_nhds
      exact hvec.norm
    have hquot_tend : Tendsto
        (fun i ↦ |f (y + t i • (u : EuclideanSpace ℝ (Fin 2))) - f x| /
          ‖y + t i • (u : EuclideanSpace ℝ (Fin 2)) - x‖)
        atTop (𝓝 (|f y - f x| / ‖y - x‖)) :=
      ((hf_tend.sub tendsto_const_nhds).abs).div hnorm_tend hnorm_yx.ne'
    have hle : |f y - f x| / ‖y - x‖ ≤ ((n + 1 : ℕ) : ℝ) :=
      le_of_tendsto hquot_tend (Eventually.of_forall fun i ↦ (hbd_t i).le)
    have hlt : ((n + 1 : ℕ) : ℝ) < (n + 2 : ℝ) := by push_cast; linarith
    exact hle.trans_lt hlt
  have hlem := isSigmaPorous_setOf_lipschitzRel_sector_not_rel (d := 2) (by omega) f E
  refine hlem.subset ?_
  intro x ⟨hxE, hxNotLip⟩
  exact ⟨hxE, hsector x hxE, hxNotLip⟩

end PlanarPositiveTheorem

section PorousNullAndConjecture

/-- Every porous subset of `EuclideanSpace ℝ (Fin d)` (for `d ≥ 1`) has Lebesgue measure zero,
by Lebesgue's density theorem (`Besicovitch.ae_tendsto_measure_inter_div`). -/
theorem volume_eq_zero_of_isPorous {d : ℕ} (hd : 1 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsPorous A) :
    volume A = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hdens :=
    Besicovitch.ae_tendsto_measure_inter_div (volume : Measure (EuclideanSpace ℝ (Fin d))) A
  have hnot_dens : ∀ x ∈ A,
      ¬ Tendsto (fun r ↦ volume (A ∩ closedBall x r) / volume (closedBall x r))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    intro x hx htend
    rcases isPorousAt_iff.1 (isPorous_iff.1 hA x hx) with ⟨p, hp0, hp1, hpor⟩
    let c : ℝ := 1 - (p / (1 + p)) ^ d
    have hp_ratio_pos : 0 < p / (1 + p) := div_pos hp0 (by linarith)
    have hp_ratio_lt1 : p / (1 + p) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have hc_lt1 : c < 1 := by
      have : 0 < (p / (1 + p)) ^ d := pow_pos hp_ratio_pos d
      linarith
    have hc_nonneg : 0 ≤ c := by
      have : (p / (1 + p)) ^ d ≤ 1 := pow_le_one₀ hp_ratio_pos.le hp_ratio_lt1.le
      linarith
    have hlt_one : ENNReal.ofReal c < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hc_lt1
    have hev := htend.eventually (Ioi_mem_nhds hlt_one)
    rw [(nhdsGT_basis (0 : ℝ)).eventually_iff] at hev
    rcases hev with ⟨δ, hδ, hsub⟩
    obtain ⟨y, hyb, hxy, hdisj⟩ := hpor (δ / (1 + p)) (div_pos hδ (by linarith))
    have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have hnorm_lt : ‖x - y‖ < δ / (1 + p) := by
      rw [mem_ball, dist_comm, dist_eq_norm] at hyb
      exact hyb
    let r : ℝ := (1 + p) * ‖x - y‖
    have hr_pos : 0 < r := mul_pos (by linarith) hnorm_pos
    have hr_lt : r < δ := by
      have := (lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + p)).1 hnorm_lt
      linarith
    have hgt : ENNReal.ofReal c < volume (A ∩ closedBall x r) / volume (closedBall x r) :=
      hsub ⟨hr_pos, hr_lt⟩
    have hball_sub : ball y (p * ‖x - y‖) ⊆ closedBall x r := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_closedBall, dist_eq_norm]
      calc
        ‖z - x‖ = ‖(z - y) + (y - x)‖ := by congr 1; abel
        _ ≤ ‖z - y‖ + ‖y - x‖ := norm_add_le _ _
        _ = ‖z - y‖ + ‖x - y‖ := by rw [norm_sub_rev y x]
        _ ≤ p * ‖x - y‖ + ‖x - y‖ := by linarith
        _ = r := by ring
    have hsub_compl : A ∩ closedBall x r ⊆ closedBall x r \ ball y (p * ‖x - y‖) := by
      intro z ⟨hzA, hzC⟩
      refine ⟨hzC, fun hzb ↦ ?_⟩
      have : z ∈ ball y (p * ‖x - y‖) ∩ A := ⟨hzb, hzA⟩
      rw [hdisj] at this
      exact this
    have hvol_le : volume (A ∩ closedBall x r) + volume (ball y (p * ‖x - y‖)) ≤
        volume (closedBall x r) := by
      calc
        volume (A ∩ closedBall x r) + volume (ball y (p * ‖x - y‖))
          ≤ volume (closedBall x r \ ball y (p * ‖x - y‖)) + volume (ball y (p * ‖x - y‖)) := by
            gcongr
        _ = volume (closedBall x r) := by
            rw [measure_sdiff hball_sub measurableSet_ball.nullMeasurableSet
              (measure_ball_lt_top.ne), tsub_add_cancel_of_le (measure_mono hball_sub)]
    have hvol_r : volume (closedBall x r) =
        ENNReal.ofReal r ^ d * ENNReal.ofReal (Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1)) := by
      rw [EuclideanSpace.volume_closedBall, Fintype.card_fin]
    have hvol_y : volume (ball y (p * ‖x - y‖)) =
        ENNReal.ofReal (p * ‖x - y‖) ^ d *
          ENNReal.ofReal (Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1)) := by
      rw [EuclideanSpace.volume_ball, Fintype.card_fin]
    have hgamma_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hK_pos : 0 < Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) :=
      div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) d) hgamma_pos
    set K : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))
    have hK_ne0 : K ≠ 0 := (ENNReal.ofReal_pos.2 hK_pos).ne'
    have hK_top : K ≠ ∞ := ENNReal.ofReal_ne_top
    have hvol_r_ne0 : volume (closedBall x r) ≠ 0 := by
      rw [hvol_r]
      exact mul_ne_zero (pow_ne_zero d (ENNReal.ofReal_pos.2 hr_pos).ne') hK_ne0
    have hvol_r_top : volume (closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
    have hratio_y : volume (ball y (p * ‖x - y‖)) / volume (closedBall x r) =
        ENNReal.ofReal ((p / (1 + p)) ^ d) := by
      rw [hvol_y, hvol_r, ENNReal.mul_div_mul_right _ _ hK_ne0 hK_top]
      rw [← ENNReal.ofReal_pow (mul_nonneg hp0.le hnorm_pos.le),
        ← ENNReal.ofReal_pow hr_pos.le,
        ← ENNReal.ofReal_div_of_pos (pow_pos hr_pos d),
        ← div_pow]
      congr 2
      exact mul_div_mul_right p (1 + p) hnorm_pos.ne'
    have hratio_le : volume (A ∩ closedBall x r) / volume (closedBall x r) ≤ ENNReal.ofReal c := by
      have hadd : volume (A ∩ closedBall x r) / volume (closedBall x r) +
          volume (ball y (p * ‖x - y‖)) / volume (closedBall x r) ≤ 1 := by
        rw [← ENNReal.add_div]
        exact (ENNReal.div_le_iff_le_mul (Or.inl hvol_r_ne0) (Or.inl hvol_r_top)).2
          (by simpa using hvol_le)
      rw [hratio_y] at hadd
      have h1 : ENNReal.ofReal c + ENNReal.ofReal ((p / (1 + p)) ^ d) = 1 := by
        rw [← ENNReal.ofReal_add hc_nonneg (pow_nonneg hp_ratio_pos.le d)]
        simp [c]
      rw [← h1] at hadd
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hadd
    exact not_lt_of_ge hratio_le hgt
  have hsub : A ⊆ {x | ¬ Tendsto (fun r ↦ volume (A ∩ closedBall x r) / volume (closedBall x r))
      (𝓝[>] (0 : ℝ)) (𝓝 1)} := hnot_dens
  have hzero : (volume.restrict A)
      {x | ¬ Tendsto (fun r ↦ volume (A ∩ closedBall x r) / volume (closedBall x r))
        (𝓝[>] (0 : ℝ)) (𝓝 1)} = 0 :=
    ae_iff.1 hdens
  have hle : volume A ≤ (volume.restrict A) A := by
    rw [Measure.restrict_apply_self]
  exact nonpos_iff_eq_zero.1 ((hle.trans (measure_mono hsub)).trans hzero.le)

/-- Every $\sigma$-porous subset of `EuclideanSpace ℝ (Fin d)` (for `d ≥ 1`) has Lebesgue measure
zero. -/
theorem volume_eq_zero_of_isSigmaPorous {d : ℕ} (hd : 1 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsSigmaPorous A) :
    volume A = 0 := by
  rcases isSigmaPorous_iff.1 hA with ⟨S, hS, rfl⟩
  exact measure_iUnion_null fun n ↦ volume_eq_zero_of_isPorous hd (hS n)

/-- Ash--Catoiu directional Lipschitz nullity theorem: for $f : \mathbb{R}^2 \to \mathbb{R}$,
let $E = \{x \in \mathbb{R}^2 \mid f \text{ is Lipschitz at } x \text{ in every direction}\}$.
Then $F = \{x \in E \mid f \text{ is not Lipschitz at } x \text{ relative to } E\}$ is a Lebesgue
null set. -/
theorem volume_not_lipschitzRel_of_every_directional (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    let E := {x : EuclideanSpace ℝ (Fin 2) |
      ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, IsDirectionalLipschitzAt f x u}
    volume {x ∈ E | ¬ IsLipschitzAtRel f E x} = 0 := by
  intro E
  set E_res := {x : EuclideanSpace ℝ (Fin 2) | IsResidualDirectionalLipschitzAt f x}
  have hE_sub : E ⊆ E_res := by
    intro x hx
    rw [mem_ofPred_eq, isResidualDirectionalLipschitzAt_iff]
    have hempty : {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        ¬ IsDirectionalLipschitzAt f x u} = ∅ := by
      ext u
      simp [hx u]
    rw [hempty]
    exact IsMeagre.empty
  have hF_sub :
      {x ∈ E | ¬ IsLipschitzAtRel f E x} ⊆ {x ∈ E_res | ¬ IsLipschitzAtRel f E_res x} := by
    intro x ⟨hxE, hxNotLip⟩
    refine ⟨hE_sub hxE, fun hLip ↦ hxNotLip ?_⟩
    rw [isLipschitzAtRel_iff_exists_bound] at hLip ⊢
    rcases hLip with ⟨C, hC, r, hr, hbd⟩
    exact ⟨C, hC, r, hr, fun y hyE ↦ hbd y (hE_sub hyE)⟩
  have hsig : IsSigmaPorous {x ∈ E | ¬ IsLipschitzAtRel f E x} :=
    (isSigmaPorous_not_lipschitzRel_of_residual_directional f).subset hF_sub
  exact volume_eq_zero_of_isSigmaPorous (by omega) hsig

end PorousNullAndConjecture

end Papers.arxiv_2012_00162

end
end
