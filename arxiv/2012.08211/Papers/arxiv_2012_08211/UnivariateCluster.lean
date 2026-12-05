module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Wright, "The H and J functionals in
   the theory of complete exponential sums", arXiv:2012.08211v1, https://arxiv.org/abs/2012.08211v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08211.UnivariateFirst
public import Papers.arxiv_2012_08211.SublevelMeasure

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Basic.Real.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Section 13 Hensel Cluster Covering of the Ordered Derivative Chain

Formalizes the Section 13 Hensel cluster decomposition of
`univarFStar P H sStar` into `p ^ (-(sStar - 1))`-balls (`univarFStarReps`, `univarClusters`,
`univarFStar_eq_biUnion_balls`, `univarFStarReps_eq_image_clusters`, and `card_univarClusters_le`)
for `arXiv:2012.08211v1` under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_08211

open Polynomial Set

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
private lemma p_pos : (0 : ℝ) < p := zero_lt_one.trans one_lt_p

private lemma norm_natCast_le_one (m : ℕ) : ‖(m : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) (m : ℤ)

private lemma norm_factorial_eq_one {k : ℕ} (hk : k < p) : ‖(k.factorial : ℚ_[p])‖ = 1 :=
  inv_eq_one.mp (inv_norm_factorial_padic_eq_one_of_lt_prime (p := p) hk)

private lemma norm_nat_eq_one {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) : ‖(k : ℚ_[p])‖ = 1 := by
  have h1 := norm_factorial_eq_one (p := p) hkp
  have h2 := norm_factorial_eq_one (p := p) (Nat.lt_of_le_of_lt (Nat.sub_le k 1) hkp)
  have hfac : k.factorial = k * (k - 1).factorial := by
    cases k with | zero => omega | succ m => simp [Nat.factorial_succ]
  rw [hfac, Nat.cast_mul, norm_mul, h2, mul_one] at h1; exact h1

private lemma norm_iterate_deriv_eq_hasse {P : ℚ_[p][X]} {k : ℕ} (hk : k < p) (z : ℚ_[p]) :
    ‖(derivative^[k] P).eval z‖ = ‖(P.hasseDeriv k).eval z‖ := by
  rw [← hasseDeriv_eval_mul_factorial, norm_mul, norm_factorial_eq_one hk, mul_one]

private lemma padic_norm_le_zpow_of_lt_succ {x : ℚ_[p]} {m : ℤ}
    (hx : ‖x‖ < (p : ℝ) ^ (m + 1)) : ‖x‖ ≤ (p : ℝ) ^ m := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [norm_zero]; exact (zpow_pos (p_pos (p := p)) m).le
  · rw [Padic.norm_eq_zpow_neg_valuation hx0] at hx ⊢
    have := (zpow_lt_zpow_iff_right₀ (one_lt_p (p := p))).mp hx
    exact zpow_le_zpow_right₀ (one_lt_p (p := p)).le (by omega)

private lemma padic_zpow_le_norm_of_pred_lt {x : ℚ_[p]} {m : ℤ}
    (hx : (p : ℝ) ^ (m - 1) < ‖x‖) : (p : ℝ) ^ m ≤ ‖x‖ := by
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [norm_zero] at hx; linarith [zpow_pos (p_pos (p := p)) (m - 1)]
  rw [Padic.norm_eq_zpow_neg_valuation hx0] at hx ⊢
  have := (zpow_lt_zpow_iff_right₀ (one_lt_p (p := p))).mp hx
  exact zpow_le_zpow_right₀ (one_lt_p (p := p)).le (by omega)

private lemma norm_hasseDeriv_maxGaussIndex_self (P : ℚ_[p][X]) {z : ℚ_[p]}
    (hz : z ∈ padicIntSet p) :
    ‖(P.hasseDeriv (maxGaussIndex P)).eval z‖ = padicGaussNorm P := by
  rcases eq_or_ne P 0 with rfl | hP0
  · simp
  · set n := maxGaussIndex P
    have hdeg : (P.hasseDeriv n).natDegree < P.natDegree + 1 :=
      Nat.lt_succ_of_le ((natDegree_hasseDeriv_le P n).trans (Nat.sub_le _ _))
    rw [eval_eq_sum_range' hdeg, Finset.sum_range_succ']
    simp only [hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero,
      mul_one]
    have hz1 := mem_padicIntSet_iff.mp hz
    have hrem : ‖∑ i ∈ Finset.range P.natDegree,
        (((i + 1 + n).choose n : ℕ) : ℚ_[p]) * P.coeff (i + 1 + n) * z ^ (i + 1)‖ <
        padicGaussNorm P :=
      norm_sum_padic_lt _ _ (padicGaussNorm_pos_iff.mpr hP0) fun i _ ↦ by
        rw [norm_mul, norm_mul, norm_pow]
        have h1 := mul_le_of_le_one_left (norm_nonneg (P.coeff (i + 1 + n)))
          (norm_natCast_le_one (p := p) ((i + 1 + n).choose n))
        have h2 := mul_le_of_le_one_right (norm_nonneg (P.coeff (i + 1 + n)))
          (pow_le_one₀ (norm_nonneg z) hz1 (n := i + 1))
        exact ((mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg z) (i + 1))).trans
          h2).trans_lt (norm_coeff_lt_padicGaussNorm_of_gt_maxGaussIndex hP0 (by omega))
    rw [add_comm, Padic.add_eq_max_of_ne (by rw [norm_coeff_maxGaussIndex]; exact hrem.ne'),
      norm_coeff_maxGaussIndex, max_eq_left hrem.le]

private lemma hensel_deriv_ball_univ {P : ℚ_[p][X]} {d sStar m : ℕ} {z : ℚ_[p]}
    (hdeg : P.natDegree ≤ d) (hdp : d < p) (hz : z ∈ padicIntSet p)
    (hm1 : 1 ≤ m) (hmn : m < maxGaussIndex P)
    (hpos : ∀ j, m + 1 ≤ j → j ≤ maxGaussIndex P → (P.hasseDeriv j).eval z ≠ 0)
    (hratio : ‖(P.hasseDeriv m).eval z‖ / ‖(P.hasseDeriv (m + 1)).eval z‖ <
      (p : ℝ) ^ (-(sStar : ℤ) + 2))
    (hδ1 : m + 2 ≤ maxGaussIndex P →
      (‖(P.hasseDeriv (m + 2)).eval z‖ / ‖(P.hasseDeriv (m + 1)).eval z‖) *
        (‖(P.hasseDeriv m).eval z‖ / ‖(P.hasseDeriv (m + 1)).eval z‖) < 1)
    (hδk : ∀ k, 2 ≤ k → m + k + 1 ≤ maxGaussIndex P →
      (‖(P.hasseDeriv (m + k + 1)).eval z‖ / ‖(P.hasseDeriv (m + k)).eval z‖) *
        (‖(P.hasseDeriv m).eval z‖ / ‖(P.hasseDeriv (m + 1)).eval z‖) ≤ 1)
    (hprod_lt : padicGaussNormPlus (derivative^[m] P) *
      (‖(P.hasseDeriv m).eval z‖ / ‖(P.hasseDeriv (m + 1)).eval z‖) * (padicGaussNorm P)⁻¹ < 1) :
    ∃ w : ℚ_[p], ‖w‖ ≤ 1 ∧ (derivative^[m] P).eval w = 0 ∧
      ‖z - w‖ ≤ (p : ℝ) ^ (-(sStar : ℤ) + 1) := by
  set n := maxGaussIndex P; set φ : ℚ_[p][X] := derivative^[m] P
  let t₀ : ℤ_[p] := Padic.lift z (mem_padicIntSet_iff.mp hz)
  have ht₀ : (t₀ : ℚ_[p]) = z := PadicInt.coe_lift _
  have hn_lt_p : n < p := (maxGaussIndex_le_natDegree P).trans_lt (hdeg.trans_lt hdp)
  have hnorm_iter : ∀ k, m + k ≤ n →
      ‖(derivative^[k] φ).eval z‖ = ‖(P.hasseDeriv (m + k)).eval z‖ := fun k hk ↦ by
    rw [show derivative^[k] φ = derivative^[m + k] P by
      rw [← Function.iterate_add_apply, add_comm]]
    exact norm_iterate_deriv_eq_hasse (hk.trans_lt hn_lt_p) z
  have hnorm_hasse_L : ‖(φ.hasseDeriv (n - m)).eval z‖ = padicGaussNorm P := by
    have hnorm := congr_arg norm (hasseDeriv_eval_mul_factorial φ (n - m) z)
    rw [norm_mul, norm_factorial_eq_one (by omega), mul_one, hnorm_iter (n - m) (by omega),
      Nat.add_sub_of_le hmn.le, norm_hasseDeriv_maxGaussIndex_self P hz] at hnorm
    exact hnorm
  have hr_eq : ‖φ.eval z * (φ.derivative.eval z)⁻¹‖ =
      ‖(P.hasseDeriv m).eval z‖ / ‖(P.hasseDeriv (m + 1)).eval z‖ := by
    rw [norm_mul, norm_inv, ← div_eq_mul_inv, show φ.eval z = (derivative^[0] φ).eval z from rfl,
      show φ.derivative.eval z = (derivative^[1] φ).eval z from rfl, hnorm_iter 0 (by omega),
      hnorm_iter 1 (by omega), add_zero]
  have hgd : padicGaussNormPlus φ *
      ‖φ.eval z * (φ.derivative.eval z)⁻¹ * ((φ.hasseDeriv (n - m)).eval z)⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, hnorm_hasse_L, hr_eq, ← mul_assoc]
    exact hprod_lt
  have hstep_norm : ∀ k, 1 ≤ k → k ≤ n - m - 1 →
      ‖((derivative^[k + 1] φ).eval z * ((derivative^[k] φ).eval z)⁻¹ / (k + 1 : ℚ_[p])) *
        (φ.eval z * (φ.derivative.eval z)⁻¹)‖ =
      (‖(P.hasseDeriv (m + k + 1)).eval z‖ / ‖(P.hasseDeriv (m + k)).eval z‖) *
        (‖(P.hasseDeriv m).eval z‖ / ‖(P.hasseDeriv (m + 1)).eval z‖) := fun k hk1 hkL ↦ by
    rw [norm_mul, hr_eq, norm_div, norm_mul, norm_inv,
      show (k + 1 : ℚ_[p]) = ((k + 1 : ℕ) : ℚ_[p]) by push_cast; rfl,
      norm_nat_eq_one (by omega) (by omega), div_one, hnorm_iter (k + 1) (by omega),
      hnorm_iter k (by omega), ← add_assoc, ← div_eq_mul_inv]
  obtain ⟨w, hw1, hw0, hwdist⟩ := exists_root_of_higher_hensel φ t₀ (L := n - m) (by omega)
    (fun k hk1 hkL ↦ by
      rw [ht₀, ← norm_ne_zero_iff, hnorm_iter k (by omega), norm_ne_zero_iff]
      exact hpos (m + k) (by omega) (by omega))
    (fun k hk2 hkL ↦ by rw [ht₀, hstep_norm k (by omega) hkL]; exact hδk k hk2 (by omega))
    (fun hL2 ↦ ⟨by rw [ht₀]; exact hgd.le, by
      rw [ht₀, hstep_norm 1 le_rfl (by omega)]; exact hδ1 (by omega)⟩)
    (fun _ ↦ by rw [ht₀]; exact hgd)
  rw [ht₀, hr_eq] at hwdist
  refine ⟨w, hw1, hw0, ?_⟩
  rw [norm_sub_rev]
  exact padic_norm_le_zpow_of_lt_succ
    (by simpa [sub_eq_add_neg, add_assoc] using hwdist.trans_lt hratio)

end Helpers

section ClusterCovering

variable {p : ℕ} [Fact p.Prime]

/-- Representatives in `{0, ..., p^s - 1}` whose `p^{-s}`-balls cover `univarFStar P H s`. -/
def univarFStarReps (P : ℚ_[p][X]) (H : ℝ) (sStar : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (p ^ sStar)).filter fun r ↦ (r : ℚ_[p]) ∈ univarFStar P H sStar

/-- Defining formula for `univarFStarReps`. -/
theorem univarFStarReps_def (P : ℚ_[p][X]) (H : ℝ) (sStar : ℕ) :
    univarFStarReps P H sStar = by
      classical
      exact (Finset.range (p ^ sStar)).filter fun r ↦ (r : ℚ_[p]) ∈ univarFStar P H sStar := by
  rfl

/-- Membership characterization for `univarFStarReps`. -/
@[simp, grind =]
theorem mem_univarFStarReps_iff {P : ℚ_[p][X]} {H : ℝ} {sStar r : ℕ} :
    r ∈ univarFStarReps P H sStar ↔ r < p ^ sStar ∧ (r : ℚ_[p]) ∈ univarFStar P H sStar := by
  classical
  rw [univarFStarReps_def, Finset.mem_filter, Finset.mem_range]

/-- Representatives in `{0, ..., p^{s-1} - 1}` of `p^{-(s-1)}`-clusters containing at least one
point of `univarFStar P H s`. -/
def univarClusters (P : ℚ_[p][X]) (H : ℝ) (sStar : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (p ^ (sStar - 1))).filter fun r₀ ↦
    ∃ w ∈ Finset.range p, ((r₀ + p ^ (sStar - 1) * w : ℕ) : ℚ_[p]) ∈ univarFStar P H sStar

/-- Defining formula for `univarClusters`. -/
theorem univarClusters_def (P : ℚ_[p][X]) (H : ℝ) (sStar : ℕ) :
    univarClusters P H sStar = by
      classical
      exact (Finset.range (p ^ (sStar - 1))).filter fun r₀ ↦
        ∃ w ∈ Finset.range p,
          ((r₀ + p ^ (sStar - 1) * w : ℕ) : ℚ_[p]) ∈ univarFStar P H sStar := by
  rfl

/-- Membership characterization for `univarClusters`. -/
@[simp, grind =]
theorem mem_univarClusters_iff {P : ℚ_[p][X]} {H : ℝ} {sStar r₀ : ℕ} :
    r₀ ∈ univarClusters P H sStar ↔
      r₀ < p ^ (sStar - 1) ∧
        ∃ w < p, ((r₀ + p ^ (sStar - 1) * w : ℕ) : ℚ_[p]) ∈ univarFStar P H sStar := by
  classical
  rw [univarClusters_def, Finset.mem_filter, Finset.mem_range]
  simp only [Finset.mem_range]

/-- Exact disjoint-ball covering of `univarFStar P H sStar` by `univarFStarReps`. -/
theorem univarFStar_eq_biUnion_balls {P : ℚ_[p][X]} {H : ℝ} {sStar : ℕ}
    (hs1 : 1 ≤ sStar) (h0 : P.coeff 0 = 0) (hgt : ∃ j, 2 ≤ j ∧ 1 < ‖P.coeff j‖) :
    univarFStar P H sStar =
      ⋃ r ∈ univarFStarReps P H sStar, padicBall p (r : ℚ_[p]) ((p : ℝ) ^ (-(sStar : ℤ))) := by
  ext z; simp only [mem_iUnion, mem_univarFStarReps_iff]
  constructor
  · intro hz
    have hz_int : z ∈ padicIntSet p := (mem_univarDiagSet_iff.mp (mem_univarFStar_iff.mp hz).1).1
    obtain ⟨r, hr, hzr⟩ :=
      mem_iUnion₂.mp (padicIntSet_eq_biUnion_padicBall (p := p) sStar ▸ hz_int)
    have hrz : (r : ℚ_[p]) ∈ padicBall p z ((p : ℝ) ^ (-(sStar : ℤ))) := by
      simpa [mem_padicBall_iff, norm_sub_rev] using hzr
    exact ⟨r, ⟨Finset.mem_range.mp hr,
      (univarFStar_hasseDeriv_const_on_ball hs1 h0 hgt hz hrz).2⟩, hzr⟩
  · rintro ⟨r, ⟨_, hrF⟩, hzr⟩
    exact (univarFStar_hasseDeriv_const_on_ball hs1 h0 hgt hrF hzr).2

/-- Decomposition of `univarFStarReps P H sStar` into `p^{-(sStar-1)}`-clusters indexed by
`univarClusters P H sStar`. -/
theorem univarFStarReps_eq_image_clusters {P : ℚ_[p][X]} {H : ℝ} {sStar : ℕ}
    (hs1 : 1 ≤ sStar) :
    univarFStarReps P H sStar = by
      classical
      exact (univarClusters P H sStar).biUnion fun r₀ ↦
        ((Finset.range p).filter fun w ↦
            ((r₀ + p ^ (sStar - 1) * w : ℕ) : ℚ_[p]) ∈ univarFStar P H sStar).image
          fun w ↦ r₀ + p ^ (sStar - 1) * w := by
  classical
  have hp_pos : 0 < p ^ (sStar - 1) := pow_pos (Fact.out : p.Prime).pos _
  have hpow_eq : p ^ sStar = p ^ (sStar - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel hs1]
  ext r
  simp only [mem_univarFStarReps_iff, Finset.mem_biUnion, mem_univarClusters_iff,
    Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hr, hrF⟩
    let r₀ := r % p ^ (sStar - 1); let w := r / p ^ (sStar - 1)
    have hr_eq : r₀ + p ^ (sStar - 1) * w = r := Nat.mod_add_div r (p ^ (sStar - 1))
    have hw_lt : w < p := Nat.div_lt_of_lt_mul (by rwa [← hpow_eq])
    exact ⟨r₀, ⟨Nat.mod_lt r hp_pos, ⟨w, hw_lt, by rwa [hr_eq]⟩⟩, w, ⟨hw_lt, by rwa [hr_eq]⟩,
      hr_eq⟩
  · rintro ⟨r₀, ⟨hr₀, _⟩, w, ⟨hw, hwF⟩, rfl⟩
    refine ⟨?_, hwF⟩
    rw [hpow_eq]
    calc r₀ + p ^ (sStar - 1) * w < p ^ (sStar - 1) + p ^ (sStar - 1) * w :=
          Nat.add_lt_add_right hr₀ _
      _ = p ^ (sStar - 1) * (w + 1) := by ring
      _ ≤ p ^ (sStar - 1) * p := Nat.mul_le_mul_left _ hw

/-- Section 13 Hensel covering: the number of `p^{-(sStar-1)}`-clusters intersecting
`univarFStar P H sStar` is at most `d * (d - 1) / 2`. -/
theorem card_univarClusters_le {d sStar : ℕ} {P : ℚ_[p][X]} {H : ℝ}
    (hdeg : P.natDegree ≤ d) (hdp : d < p) (hs1 : 1 ≤ sStar)
    (h0 : P.coeff 0 = 0) (hgt : ∃ j, 2 ≤ j ∧ 1 < ‖P.coeff j‖) :
    (univarClusters P H sStar).card ≤ d * (d - 1) / 2 := by
  classical
  rcases eq_or_lt_of_le hs1 with rfl | hs2
  · by_cases hne : (univarClusters P H 1).Nonempty
    · obtain ⟨r₀, hr₀⟩ := hne
      obtain ⟨w, _, hwF⟩ := (mem_univarClusters_iff.mp hr₀).2
      have hn2 := two_le_maxGaussIndex_of_nonempty_univarDiagSet h0 hgt
        ⟨_, (mem_univarFStar_iff.mp hwF).1⟩
      have hd2 : 2 ≤ d := hn2.trans ((maxGaussIndex_le_natDegree P).trans hdeg)
      have hsub : univarClusters P H 1 ⊆ ({0} : Finset ℕ) := fun x hx ↦ by
        have := (mem_univarClusters_iff.mp hx).1
        simp only [Nat.sub_self, pow_zero] at this
        simp [Nat.lt_one_iff.mp this]
      have h1 : (univarClusters P H 1).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      have h2 : 1 ≤ d * (d - 1) / 2 :=
        Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr
          (by simpa using Nat.mul_le_mul hd2 (Nat.sub_le_sub_right hd2 1))
      exact h1.trans h2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  · by_cases hne : (univarClusters P H sStar).Nonempty
    · obtain ⟨r₀_ex, hr₀_ex⟩ := hne
      obtain ⟨w_ex, _, hw_exF⟩ := (mem_univarClusters_iff.mp hr₀_ex).2
      set n := maxGaussIndex P
      have hn2 := two_le_maxGaussIndex_of_nonempty_univarDiagSet h0 hgt
        ⟨_, (mem_univarFStar_iff.mp hw_exF).1⟩
      have hg1 : 1 < padicGaussNorm P := by
        obtain ⟨j, -, hj1⟩ := hgt; exact hj1.trans_le (norm_coeff_le_padicGaussNorm P j)
      have hn_lt_p : n < p := (maxGaussIndex_le_natDegree P).trans_lt (hdeg.trans_lt hdp)
      let S_roots : Finset ℚ_[p] :=
        (Finset.Icc 1 (n - 1)).biUnion fun j ↦ (derivative^[j] P).roots.toFinset
      have hmap : ∀ r₀ ∈ univarClusters P H sStar, ∃ t_star ∈ S_roots,
          t_star ∈ padicBall p (r₀ : ℚ_[p]) ((p : ℝ) ^ (-((sStar - 1 : ℕ) : ℤ))) := by
        intro r₀ hr₀
        obtain ⟨w, _, hzF⟩ := (mem_univarClusters_iff.mp hr₀).2
        let t : ℚ_[p] := ((r₀ + p ^ (sStar - 1) * w : ℕ) : ℚ_[p])
        have ht_int : t ∈ padicIntSet p :=
          (mem_univarDiagSet_iff.mp (mem_univarFStar_iff.mp hzF).1).1
        obtain ⟨hd1, hd2, _, _⟩ := univarFStar_deriv_one_two h0 hgt hzF
        have hd1_t : ‖P.derivative.eval t‖ = (p : ℝ) ^ (sStar : ℤ) := hd1
        have hd2_t : ‖(P.hasseDeriv 2).eval t‖ = (p : ℝ) ^ (2 * (sStar : ℤ) - 1) := hd2
        have hle_all : ∀ k, 1 ≤ k → k ≤ n →
            ‖(P.hasseDeriv k).eval t‖ ≤ (p : ℝ) ^ ((k : ℤ) * (sStar : ℤ) - ((k : ℤ) - 1)) :=
          fun k hk1 _ ↦ univarFStar_hasseDeriv_le hs1 h0 hgt hzF hk1
        have hpos_all : ∀ j, 1 ≤ j → j ≤ n → (P.hasseDeriv j).eval t ≠ 0 := fun j hj1 hjn ↦ by
          rcases eq_or_lt_of_le hj1 with rfl | hj2
          · rw [hasseDeriv_one, ← norm_ne_zero_iff, hd1_t]
            exact (zpow_pos (p_pos (p := p)) _).ne'
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj2) with rfl | hj3
            · rw [← norm_ne_zero_iff, hd2_t]; exact (zpow_pos (p_pos (p := p)) _).ne'
            · have hnn : 0 < ‖(P.hasseDeriv j).eval t‖ := by
                obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hjn
                induction r generalizing j with
                | zero =>
                  rw [show j = n by omega, norm_hasseDeriv_maxGaussIndex_self P ht_int]
                  exact zero_lt_one.trans hg1
                | succ r ih =>
                  have hlt := (univarFStar_hasseDeriv_ratio_lt hzF (k := j + 1) (by omega)
                    (by omega)).1
                  simp only [Nat.add_sub_cancel] at hlt
                  have h1 := ih (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
                  have hlt_t : ‖(P.hasseDeriv (j + 1)).eval t‖ <
                      (p : ℝ) ^ (sStar : ℤ) * ‖(P.hasseDeriv j).eval t‖ := hlt
                  by_contra! hle
                  rw [le_antisymm hle (norm_nonneg _), mul_zero] at hlt_t; linarith
              exact norm_ne_zero_iff.mp hnn.ne'
        have hrt_dist : ‖t - (r₀ : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((sStar - 1 : ℕ) : ℤ)) := by
          rw [show t - (r₀ : ℚ_[p]) = (p : ℚ_[p]) ^ (sStar - 1) * (w : ℚ_[p]) by
                dsimp [t]; push_cast; ring,
            norm_mul, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
          exact mul_le_of_le_one_right (zpow_pos (p_pos (p := p)) _).le (norm_natCast_le_one w)
        have finish_ball : ∀ {m : ℕ} {t_star : ℚ_[p]},
            1 ≤ m → m ≤ n - 1 → ‖t_star‖ ≤ 1 → (derivative^[m] P).eval t_star = 0 →
            ‖t - t_star‖ ≤ (p : ℝ) ^ (-(sStar : ℤ) + 1) →
            ∃ t_s ∈ S_roots,
              t_s ∈ padicBall p (r₀ : ℚ_[p]) ((p : ℝ) ^ (-((sStar - 1 : ℕ) : ℤ))) := by
          intro m t_star hm1 hmn hw1 hw0 htd
          have hP_iter_ne : derivative^[m] P ≠ 0 := by
            intro h0'; have h1 := hpos_all m hm1 (by omega)
            have hnorm0 : ‖(derivative^[m] P).eval t‖ = ‖(P.hasseDeriv m).eval t‖ :=
              norm_iterate_deriv_eq_hasse (by omega) t
            rw [h0', eval_zero, norm_zero] at hnorm0; exact h1 (norm_eq_zero.mp hnorm0.symm)
          refine ⟨t_star, Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmn⟩,
            Multiset.mem_toFinset.mpr ((mem_roots hP_iter_ne).mpr hw0)⟩,
            mem_padicBall_iff.mpr ?_⟩
          have h1 : ‖t_star - t‖ ≤ (p : ℝ) ^ (-((sStar - 1 : ℕ) : ℤ)) := by
            rw [norm_sub_rev, show -((sStar - 1 : ℕ) : ℤ) = -(sStar : ℤ) + 1 by omega]
            exact htd
          rw [show t_star - (r₀ : ℚ_[p]) = (t_star - t) + (t - (r₀ : ℚ_[p])) by ring]
          exact (Padic.nonarchimedean _ _).trans (max_le h1 hrt_dist)
        by_cases hG : ∃ k ∈ Finset.Icc 3 n,
            ‖(P.hasseDeriv k).eval t‖ ≤ (p : ℝ) ^ ((k : ℤ) * (sStar : ℤ) - (k : ℤ))
        · let G := (Finset.Icc 3 n).filter fun k ↦
            ‖(P.hasseDeriv k).eval t‖ ≤ (p : ℝ) ^ ((k : ℤ) * (sStar : ℤ) - (k : ℤ))
          have hGne : G.Nonempty := let ⟨k, hk1, hk2⟩ := hG; ⟨k, Finset.mem_filter.mpr ⟨hk1, hk2⟩⟩
          let k := G.min' hGne
          have hk_mem := Finset.mem_filter.mp (Finset.min'_mem G hGne)
          obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk_mem.1
          have heq_lt : ∀ l, 1 ≤ l → l < k →
              ‖(P.hasseDeriv l).eval t‖ =
                (p : ℝ) ^ ((l : ℤ) * (sStar : ℤ) - ((l : ℤ) - 1)) := fun l hl1 hlk ↦ by
            rcases eq_or_lt_of_le hl1 with rfl | hl2
            · simpa [hasseDeriv_one] using hd1_t
            · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl2) with rfl | hl3
              · simpa using hd2_t
              · have hnot : l ∉ G := fun hlG ↦
                  not_lt_of_ge (Finset.min'_le G l hlG) hlk
                have hgt_l : (p : ℝ) ^ ((l : ℤ) * (sStar : ℤ) - (l : ℤ)) <
                    ‖(P.hasseDeriv l).eval t‖ :=
                  not_le.mp fun hle ↦ hnot (Finset.mem_filter.mpr
                    ⟨Finset.mem_Icc.mpr ⟨hl3, by omega⟩, hle⟩)
                exact le_antisymm (hle_all l hl1 (by omega))
                  (padic_zpow_le_norm_of_pred_lt (by convert hgt_l using 2; omega))
          have hkm2_eq := heq_lt (k - 2) (by omega) (by omega)
          have hkm1_eq := heq_lt (k - 1) (by omega) (by omega)
          have hkm2_c : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
          have hkm1_c : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          have hk_le : ‖(P.hasseDeriv k).eval t‖ ≤ (p : ℝ) ^ ((k : ℤ) * (sStar : ℤ) - k) :=
            hk_mem.2
          have hdiv_prev :
              ‖(P.hasseDeriv (k - 2)).eval t‖ / ‖(P.hasseDeriv (k - 1)).eval t‖ =
                (p : ℝ) ^ (-(sStar : ℤ) + 1) := by
            rw [hkm2_eq, hkm1_eq, ← zpow_sub₀ (p_pos (p := p)).ne', hkm2_c, hkm1_c]
            congr 1; ring
          have hratio : ‖(P.hasseDeriv (k - 2)).eval t‖ / ‖(P.hasseDeriv (k - 1)).eval t‖ <
              (p : ℝ) ^ (-(sStar : ℤ) + 2) := by
            rw [hdiv_prev]; exact zpow_lt_zpow_right₀ (one_lt_p (p := p)) (by omega)
          have hδ1 : k ≤ n →
              (‖(P.hasseDeriv k).eval t‖ / ‖(P.hasseDeriv (k - 1)).eval t‖) *
                (‖(P.hasseDeriv (k - 2)).eval t‖ / ‖(P.hasseDeriv (k - 1)).eval t‖) < 1 := by
            intro _
            rw [hdiv_prev]
            have h1 : ‖(P.hasseDeriv k).eval t‖ / ‖(P.hasseDeriv (k - 1)).eval t‖ ≤
                (p : ℝ) ^ ((sStar : ℤ) - 2) := by
              rw [hkm1_eq]
              refine (div_le_div_of_nonneg_right hk_le
                (zpow_pos (p_pos (p := p)) _).le).trans_eq ?_
              rw [← zpow_sub₀ (p_pos (p := p)).ne', hkm1_c]
              congr 1; ring
            refine (mul_le_mul_of_nonneg_right h1 (zpow_pos (p_pos (p := p)) _).le).trans_lt ?_
            rw [← zpow_add₀ (p_pos (p := p)).ne']
            exact zpow_lt_one_of_neg₀ (one_lt_p (p := p)) (by omega)
          have hδk : ∀ l, 2 ≤ l → (k - 2) + l + 1 ≤ n →
              (‖(P.hasseDeriv ((k - 2) + l + 1)).eval t‖ /
                  ‖(P.hasseDeriv ((k - 2) + l)).eval t‖) *
                (‖(P.hasseDeriv (k - 2)).eval t‖ / ‖(P.hasseDeriv (k - 2 + 1)).eval t‖) ≤ 1 := by
            intro l hl2 hl_le
            have hadd1 : k - 2 + 1 = k - 1 := by omega
            rw [hadd1, hdiv_prev]
            have hr := (univarFStar_hasseDeriv_ratio_lt hzF (k := (k - 2) + l + 1)
              (by omega) (by omega)).2
            rw [Nat.add_sub_cancel] at hr
            have hdiv_l : ‖(P.hasseDeriv ((k - 2) + l + 1)).eval t‖ /
                ‖(P.hasseDeriv ((k - 2) + l)).eval t‖ ≤ (p : ℝ) ^ ((sStar : ℤ) - 1) :=
              (div_le_iff₀ (norm_pos_iff.mpr (hpos_all _ (by omega) (by omega)))).mpr hr
            refine (mul_le_mul_of_nonneg_right hdiv_l (zpow_pos (p_pos (p := p)) _).le).trans_eq ?_
            rw [← zpow_add₀ (p_pos (p := p)).ne',
              show ((sStar : ℤ) - 1) + (-(sStar : ℤ) + 1) = 0 by ring, zpow_zero]
          have hprod_lt : padicGaussNormPlus (derivative^[k - 2] P) *
              (‖(P.hasseDeriv (k - 2)).eval t‖ / ‖(P.hasseDeriv (k - 2 + 1)).eval t‖) *
                (padicGaussNorm P)⁻¹ < 1 := by
            have hadd1 : k - 2 + 1 = k - 1 := by omega
            have hgp : padicGaussNormPlus (derivative^[k - 2] P) ≤ padicGaussNorm P :=
              (padicGaussNormPlus_def (p := p) _).symm ▸
                max_le (padicGaussNorm_iterate_derivative_le P (k - 2)) hg1.le
            have hinv : padicGaussNormPlus (derivative^[k - 2] P) * (padicGaussNorm P)⁻¹ ≤ 1 := by
              rw [← div_eq_mul_inv, div_le_one (zero_lt_one.trans hg1)]; exact hgp
            rw [mul_right_comm, hadd1, hdiv_prev]
            exact (mul_le_of_le_one_left (zpow_pos (p_pos (p := p)) _).le hinv).trans_lt
              (zpow_lt_one_of_neg₀ (one_lt_p (p := p)) (by omega))
          have hadd1 : k - 2 + 1 = k - 1 := by omega
          have hadd2 : k - 2 + 2 = k := by omega
          obtain ⟨w_r, hw1, hw0, hdist⟩ :=
            hensel_deriv_ball_univ (m := k - 2) hdeg hdp ht_int (by omega) (by omega)
              (fun j hj1 hjn ↦ hpos_all j (by omega) hjn)
              (by rwa [hadd1])
              (fun _ ↦ by simpa only [hadd2, hadd1] using hδ1 hkn)
              hδk
              hprod_lt
          exact finish_ball (m := k - 2) (by omega) (by omega) hw1 hw0 hdist
        · push Not at hG
          have heq_n : ∀ k, 1 ≤ k → k ≤ n →
              ‖(P.hasseDeriv k).eval t‖ =
                (p : ℝ) ^ ((k : ℤ) * (sStar : ℤ) - ((k : ℤ) - 1)) := fun k hk1 hkn ↦ by
            rcases eq_or_lt_of_le hk1 with rfl | hk2
            · simpa [hasseDeriv_one] using hd1_t
            · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk2) with rfl | hk3
              · simpa using hd2_t
              · exact le_antisymm (hle_all k hk1 hkn) (padic_zpow_le_norm_of_pred_lt
                  (by convert hG k (Finset.mem_Icc.mpr ⟨hk3, hkn⟩) using 2; omega))
          have hnm1 := heq_n (n - 1) (by omega) (by omega)
          have hn_eq := heq_n n (by omega) le_rfl
          have hnm1_c : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
          have hdiv_n : ‖(P.hasseDeriv (n - 1)).eval t‖ / ‖(P.hasseDeriv n).eval t‖ =
              (p : ℝ) ^ (-(sStar : ℤ) + 1) := by
            rw [hnm1, hn_eq, ← zpow_sub₀ (p_pos (p := p)).ne', hnm1_c]
            congr 1; ring
          have hadd_n : n - 1 + 1 = n := by omega
          have hprod_lt : padicGaussNormPlus (derivative^[n - 1] P) *
              (‖(P.hasseDeriv (n - 1)).eval t‖ / ‖(P.hasseDeriv (n - 1 + 1)).eval t‖) *
                (padicGaussNorm P)⁻¹ < 1 := by
            have hgp : padicGaussNormPlus (derivative^[n - 1] P) ≤ padicGaussNorm P :=
              (padicGaussNormPlus_def (p := p) _).symm ▸
                max_le (padicGaussNorm_iterate_derivative_le P (n - 1)) hg1.le
            have hinv : padicGaussNormPlus (derivative^[n - 1] P) * (padicGaussNorm P)⁻¹ ≤ 1 := by
              rw [← div_eq_mul_inv, div_le_one (zero_lt_one.trans hg1)]; exact hgp
            rw [mul_right_comm, hadd_n, hdiv_n]
            exact (mul_le_of_le_one_left (zpow_pos (p_pos (p := p)) _).le hinv).trans_lt
              (zpow_lt_one_of_neg₀ (one_lt_p (p := p)) (by omega))
          have hratio_n : ‖(P.hasseDeriv (n - 1)).eval t‖ /
              ‖(P.hasseDeriv (n - 1 + 1)).eval t‖ < (p : ℝ) ^ (-(sStar : ℤ) + 2) := by
            rw [hadd_n, hdiv_n]
            exact zpow_lt_zpow_right₀ (one_lt_p (p := p)) (by omega)
          obtain ⟨w_r, hw1, hw0, hdist⟩ :=
            hensel_deriv_ball_univ (m := n - 1) hdeg hdp ht_int (by omega) (by omega)
              (fun j hj1 hjn ↦ hpos_all j (by omega) hjn)
              hratio_n
              (fun hle ↦ by omega)
              (fun _ _ hle ↦ by omega)
              hprod_lt
          exact finish_ball (m := n - 1) (by omega) le_rfl hw1 hw0 hdist
      have hcard_le_S : (univarClusters P H sStar).card ≤ S_roots.card := by
        let g : ℕ → ℚ_[p] := fun r₀ ↦
          if hr : r₀ ∈ univarClusters P H sStar then (hmap r₀ hr).choose else 0
        have hg_eq : ∀ {r₀} (hr : r₀ ∈ univarClusters P H sStar), g r₀ = (hmap r₀ hr).choose :=
          fun hr ↦ by dsimp [g]; split_ifs; rfl
        refine Finset.card_le_card_of_injOn g (fun r₀ hr ↦ ?_) ?_
        · have hr' : r₀ ∈ univarClusters P H sStar := Finset.mem_coe.mp hr
          rw [hg_eq hr']; exact (hmap r₀ hr').choose_spec.1
        · intro a ha b hb hab
          have hdisj := pairwiseDisjoint_padicBall_range (p := p) (sStar - 1)
          by_contra hne_ab
          have ha' : a ∈ univarClusters P H sStar := Finset.mem_coe.mp ha
          have hb' : b ∈ univarClusters P H sStar := Finset.mem_coe.mp hb
          have ha_r := Finset.mem_coe.mpr (Finset.mem_range.mpr (mem_univarClusters_iff.mp ha').1)
          have hb_r := Finset.mem_coe.mpr (Finset.mem_range.mpr (mem_univarClusters_iff.mp hb').1)
          have ha_ball := (hmap a ha').choose_spec.2
          have hb_ball := (hmap b hb').choose_spec.2
          have heq_f : (hmap a ha').choose = (hmap b hb').choose := by
            simpa [hg_eq ha', hg_eq hb'] using hab
          exact Set.disjoint_left.mp (hdisj ha_r hb_r hne_ab) ha_ball (heq_f ▸ hb_ball)
      have hS_card : S_roots.card ≤ d * (d - 1) / 2 := by
        refine Finset.card_biUnion_le.trans ?_
        have hdeg_le : ∀ j ∈ Finset.Icc 1 (n - 1),
            (derivative^[j] P).roots.toFinset.card ≤ d - j := fun j hj ↦ by
          have hj1 := (Finset.mem_Icc.mp hj).1; have hjn := (Finset.mem_Icc.mp hj).2
          have hne0 : derivative^[j] P ≠ 0 := by
            intro h0'
            have hm0 : (derivative^[n] P).eval 0 ≠ 0 := by
              rw [← norm_ne_zero_iff, norm_iterate_deriv_eq_hasse hn_lt_p,
                norm_hasseDeriv_maxGaussIndex_self P (by simp)]
              exact (zero_lt_one.trans hg1).ne'
            have hn_eq : derivative^[n] P = derivative^[n - j] (derivative^[j] P) := by
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
            rw [hn_eq, h0', Function.iterate_fixed (by simp), eval_zero] at hm0; exact hm0 rfl
          refine ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans ?_
          exact (natDegree_iterate_derivative P j).trans (Nat.sub_le_sub_right hdeg j)
        refine (Finset.sum_le_sum hdeg_le).trans ?_
        have hsum_id : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 (m - 1), (m - j) = m * (m - 1) / 2 := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            cases m with
            | zero => simp
            | succ k =>
              have hsplit : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 (k + 1) := by simp
              have hshift : ∑ j ∈ Finset.Icc 2 (k + 1), (k + 2 - j) =
                  ∑ j ∈ Finset.Icc 1 k, (k + 1 - j) :=
                Finset.sum_bij (fun j _ ↦ j - 1)
                  (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
                  (fun a ha b hb hab ↦ by
                    have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
                  (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr (by
                    have := Finset.mem_Icc.mp hj; omega), by omega⟩)
                  (fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega)
              have ih' : ∑ j ∈ Finset.Icc 1 k, (k + 1 - j) = (k + 1) * k / 2 := by
                simpa [Nat.add_sub_cancel] using ih
              rw [show k + 1 + 1 - 1 = k + 1 by omega, hsplit, Finset.sum_insert hnot1,
                show k + 1 + 1 = k + 2 by omega, hshift, ih',
                show k + 2 - 1 = k + 1 by omega]
              rw [show (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
                Nat.add_mul_div_left _ _ (by decide : 0 < 2), add_comm (k + 1)]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right
          (by have := maxGaussIndex_le_natDegree P; omega)) (fun _ _ _ ↦ Nat.zero_le _)).trans
          (hsum_id d).le
      exact hcard_le_S.trans hS_card
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

end ClusterCovering

end Papers.arxiv_2012_08211

end
