module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel L. Lapidus, Hùng Lũ', Machiel van
   Frankenhuijsen, "$p$-adic fractal strings of arbitrary rational dimensions and Cantor
   strings", arXiv:2012.11535 (v1), https://arxiv.org/abs/2012.11535v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2012_11535.ComplexDimensions
public import Papers.arxiv_2012_11535.ValuationsAndExpansions
public import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# $p$-Adic Euler Strings, Local Zeta Functions, and the Haar Volume Obstruction

Section 5 ("Adèlic Euler string $\mathcal{E}_{\mathbb{A}_0}$", lines 823--841) of Michel L.
Lapidus, Hùng Lũ', and Machiel van Frankenhuijsen (`arXiv:2012.11535v1`), constructing the
$p$-adic Euler string $\mathcal{E}_p \subseteq \mathbb{Q}_p$, computing its Haar volume
$p / (p - 1)$, Minkowski--Bouligand dimension $0$, non-self-similarity, meromorphic geometric
zeta function $\zeta_{\mathcal{E}_p}(s) = (1 - 1 / p^s)^{-1}$, oscillatory period
$2\pi / \log p$, and simple-pole residues $1 / \log p$, and proving the Haar-measure obstruction
showing that no $p$-adic fractal string with Euler volumes $p^{-n}$ ($n \ge 0$) fits inside
$\mathbb{Z}_p$ or has an unrestricted Cartesian product contained in $\mathbb{A}_0$.

## Main declarations

* `eulerString`, `isFractalString_eulerString`, `ballVolume_eulerString`,
  `toReal_localAddHaar_support_eulerString`, `support_eulerString_inter_closedBall_zero_one`,
  `minkowskiDim_eulerString`, `not_isSelfSimilar_eulerString`: explicit construction and metric,
  Haar-measure, and dimensional properties of the $p$-adic Euler string $\mathcal{E}_p$.
* `eulerZeta`, `meromorphicAt_eulerZeta`, `isGeometricZeta_eulerString`,
  `complexDimensions_eulerZeta`, `meromorphicOrderAt_eulerZeta_of_mem_complexDimensions`,
  `hasOscillatoryPeriod_eulerString`, `residue_eulerZeta_of_mem_complexDimensions`: meromorphic
  geometric zeta function $\zeta_{\mathcal{E}_p}(s) = (1 - 1 / p^s)^{-1}$, complex dimensions,
  oscillatory period $2\pi / \log p$, and simple-pole residue $1 / \log p$.
* `not_support_subset_closedBall_zero_one_of_euler_volumes`,
  `not_support_eulerString_subset_closedBall_zero_one`,
  `exists_pi_eulerString_not_cofinite_integral`: Haar-volume proof that $\mathcal{E}_p \not\subseteq
  \mathbb{Z}_p$ and that $\prod_{p \in \mathcal{P}} \mathcal{E}_p \not\subseteq \mathbb{A}_0$.

## Source correspondence

* `arXiv:2012.11535v1`, Section 5 (lines 823--841): `eulerString`, `ballVolume_eulerString`,
  `norm_eq_of_mem_eulerString_ball_succ`, `support_eulerString_subset_closedBall`,
  `isFractalString_eulerString`, `toReal_localAddHaar_support_eulerString`,
  `support_eulerString_inter_closedBall_zero_one`, `minkowskiDim_eulerString`,
  `not_isSelfSimilar_eulerString`, `eulerZeta`, `meromorphicAt_eulerZeta`,
  `isGeometricZeta_eulerString`, `complexDimensions_eulerZeta`,
  `meromorphicOrderAt_eulerZeta_of_mem_complexDimensions`, `hasOscillatoryPeriod_eulerString`,
  `residue_eulerZeta_of_mem_complexDimensions`,
  `not_support_subset_closedBall_zero_one_of_euler_volumes`,
  `not_support_eulerString_subset_closedBall_zero_one`,
  `exists_pi_eulerString_not_cofinite_integral`.

## Formalization Notes

* In `arXiv:2012.11535v1`, Section 5 (lines 826 and 834--839), any $p$-adic fractal string with the
  Euler ball volumes $p^{-n}$ ($n \ge 0$) has total normalized Haar measure
  $\sum_{n=0}^\infty p^{-n} = \frac{p}{p - 1} > 1 = \mu_p(\mathbb{Z}_p)$, so $\mathcal{E}_p$ cannot
  be contained in $\mathbb{Z}_p$ (`not_support_subset_closedBall_zero_one_of_euler_volumes`) and
  the unrestricted Cartesian product $\prod_{p \in \mathcal{P}} \mathcal{E}_p$ contains elements
  with $\|x_p\|_p > 1$ at every prime and thus is not a subset of the restricted product
  $\mathbb{A}_0$ (`exists_pi_eulerString_not_cofinite_integral`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_11535

/-! ### The $p$-Adic Euler String $\mathcal{E}_p$ and Its Geometric Zeta Function -/

section EulerString
variable (p : ℕ) [hp : Fact p.Prime]

private lemma prime_one_lt_real_euler : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
private lemma prime_pos_real_euler : (0 : ℝ) < (p : ℝ) :=
  zero_lt_one.trans (prime_one_lt_real_euler p)

/-- The $p$-adic Euler string $\mathcal{E}_p$ as a countable family of $p$-adic balls in
$\mathbb{Q}_p$, with zeroth ball $\mathbb{Z}_p = \overline{B}(0, 1)$ and $(n + 1)$-st ball
$p^{-1} + p^n + p^{n+1}\mathbb{Z}_p$ of normalized Haar volume $p^{-(n+1)}$. -/
noncomputable def eulerString : BallFamily p where
  center
    | 0 => 0
    | n + 1 => (p : ℚ_[p])⁻¹ + (p : ℚ_[p]) ^ n
  level n := (n : ℤ)

/-- Definitional unfolding of `eulerString`. -/
theorem eulerString_def :
    eulerString p =
      { center := fun | 0 => 0 | n + 1 => (p : ℚ_[p])⁻¹ + (p : ℚ_[p]) ^ n
        level := fun n ↦ (n : ℤ) } := rfl

/-- The zeroth ball of `eulerString p` is centered at $0$. -/
@[simp, grind =] theorem eulerString_center_zero : (eulerString p).center 0 = 0 := rfl

/-- The $(n + 1)$-st ball of `eulerString p` is centered at $p^{-1} + p^n$. -/
@[simp, grind =] theorem eulerString_center_succ (n : ℕ) :
    (eulerString p).center (n + 1) = (p : ℚ_[p])⁻¹ + (p : ℚ_[p]) ^ n := rfl

/-- The $n$-th valuation level of `eulerString p` is $n$. -/
@[simp, grind =] theorem eulerString_level (n : ℕ) : (eulerString p).level n = (n : ℤ) := rfl

/-- The $n$-th metric scale of `eulerString p` is $p^{-n}$. -/
@[simp, grind =] theorem scale_eulerString (n : ℕ) :
    (eulerString p).scale n = (p : ℝ) ^ (-(n : ℤ)) := rfl

/-- The $n$-th ball of the $p$-adic Euler string $\mathcal{E}_p$ has normalized Haar volume
$p^{-n}$. -/
@[grind =] theorem ballVolume_eulerString (n : ℕ) :
    (eulerString p).ballVolume n = (p : ℝ) ^ (-(n : ℤ)) := by simp

/-- The zeroth ball of `eulerString p` is the closed unit ball
$\overline{B}(0, 1) = \mathbb{Z}_p$. -/
@[simp, grind =] theorem eulerString_ball_zero :
    (eulerString p).ball 0 = Metric.closedBall 0 1 := by simp [BallFamily.ball_def]

private lemma norm_eulerString_center_succ (n : ℕ) :
    ‖(eulerString p).center (n + 1)‖ = (p : ℝ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := prime_one_lt_real_euler p
  have hp0 : (0 : ℝ) < (p : ℝ) := prime_pos_real_euler p
  have hinv : ‖((p : ℚ_[p])⁻¹)‖ = (p : ℝ) := by rw [norm_inv, Padic.norm_p, inv_inv]
  have hpow : ‖(p : ℚ_[p]) ^ n‖ ≤ 1 := by
    rw [norm_pow, Padic.norm_p]
    exact pow_le_one₀ (inv_nonneg.mpr hp0.le) (inv_le_one_of_one_le₀ hp1.le)
  have hlt : ‖(p : ℚ_[p]) ^ n‖ < ‖((p : ℚ_[p])⁻¹)‖ := hpow.trans_lt (hinv ▸ hp1)
  rw [eulerString_center_succ, add_comm, Padic.add_eq_max_of_ne hlt.ne, max_eq_right hlt.le, hinv]

end EulerString

/-- Every element in the $(n + 1)$-st ball of `eulerString p` has $p$-adic norm equal to $p$. -/
theorem norm_eq_of_mem_eulerString_ball_succ {p : ℕ} [Fact p.Prime] {n : ℕ} {x : ℚ_[p]}
    (hx : x ∈ (eulerString p).ball (n + 1)) : ‖x‖ = (p : ℝ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := prime_one_lt_real_euler p
  rw [BallFamily.mem_ball_iff, dist_eq_norm, scale_eulerString] at hx
  have hscale_le : (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hp1.le (by omega)
  have hc : ‖(eulerString p).center (n + 1)‖ = (p : ℝ) := norm_eulerString_center_succ p n
  have hlt : ‖x - (eulerString p).center (n + 1)‖ < ‖(eulerString p).center (n + 1)‖ :=
    (hx.trans hscale_le).trans_lt (hc ▸ hp1)
  have hdecomp : x = (x - (eulerString p).center (n + 1)) + (eulerString p).center (n + 1) :=
    (sub_add_cancel x _).symm
  rw [hdecomp, Padic.add_eq_max_of_ne hlt.ne, max_eq_right hlt.le, hc]

section EulerStringProps
variable (p : ℕ) [hp : Fact p.Prime]

/-- The support of `eulerString p` is contained in the closed ball
$\overline{B}(0, p) = p^{-1}\mathbb{Z}_p$. -/
theorem support_eulerString_subset_closedBall :
    (eulerString p).support ⊆ Metric.closedBall (0 : ℚ_[p]) (p : ℝ) := by
  refine iUnion_subset fun k x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  cases k with
  | zero =>
    rw [eulerString_ball_zero, Metric.mem_closedBall, dist_zero_right] at hx
    exact hx.trans (prime_one_lt_real_euler p).le
  | succ n => exact (norm_eq_of_mem_eulerString_ball_succ hx).le

private lemma disjoint_eulerString_ball_succ_of_lt {m n : ℕ} (hmn : m < n) :
    Disjoint ((eulerString p).ball (m + 1)) ((eulerString p).ball (n + 1)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := prime_one_lt_real_euler p
  rw [Set.disjoint_left]; intro x hxm hxn
  rw [BallFamily.mem_ball_iff, scale_eulerString] at hxm hxn
  have hdiff : (eulerString p).center (m + 1) - (eulerString p).center (n + 1) =
      (p : ℚ_[p]) ^ m + -((p : ℚ_[p]) ^ n) := by
    rw [eulerString_center_succ, eulerString_center_succ]; ring
  have hpm : ‖(p : ℚ_[p]) ^ m‖ = (p : ℝ) ^ (-(m : ℤ)) := by
    rw [norm_pow, Padic.norm_p, inv_pow, zpow_neg, zpow_natCast]
  have hpn : ‖-((p : ℚ_[p]) ^ n)‖ = (p : ℝ) ^ (-(n : ℤ)) := by
    rw [norm_neg, norm_pow, Padic.norm_p, inv_pow, zpow_neg, zpow_natCast]
  have hlt_pow : ‖-((p : ℚ_[p]) ^ n)‖ < ‖(p : ℚ_[p]) ^ m‖ := by
    rw [hpn, hpm]; exact zpow_lt_zpow_right₀ hp1 (by omega)
  have hdist_centers :
      dist ((eulerString p).center (m + 1)) ((eulerString p).center (n + 1)) =
        (p : ℝ) ^ (-(m : ℤ)) := by
    rw [dist_eq_norm, hdiff, add_comm, Padic.add_eq_max_of_ne hlt_pow.ne, max_eq_right hlt_pow.le,
      hpm]
  have hxm_lt : dist x ((eulerString p).center (m + 1)) < (p : ℝ) ^ (-(m : ℤ)) :=
    hxm.trans_lt (zpow_lt_zpow_right₀ hp1 (by omega))
  have hxn_lt : dist x ((eulerString p).center (n + 1)) < (p : ℝ) ^ (-(m : ℤ)) :=
    hxn.trans_lt (zpow_lt_zpow_right₀ hp1 (by omega))
  have htri := IsUltrametricDist.dist_triangle_max
    ((eulerString p).center (m + 1)) x ((eulerString p).center (n + 1))
  rw [hdist_centers, dist_comm ((eulerString p).center (m + 1)) x] at htri
  exact (htri.trans_lt (max_lt hxm_lt hxn_lt)).false

/-- The $p$-adic Euler string `eulerString p` is a $p$-adic fractal string. -/
theorem isFractalString_eulerString : (eulerString p).IsFractalString := by
  rw [BallFamily.isFractalString_iff]
  refine ⟨fun i j hij ↦ ?_,
    Metric.isBounded_closedBall.subset (support_eulerString_subset_closedBall p)⟩
  cases i with
  | zero =>
    cases j with
    | zero => exact absurd rfl hij
    | succ n =>
      rw [Set.disjoint_left]; intro x hx0 hxn
      rw [eulerString_ball_zero, Metric.mem_closedBall, dist_zero_right] at hx0
      linarith [norm_eq_of_mem_eulerString_ball_succ hxn, prime_one_lt_real_euler p]
  | succ m =>
    cases j with
    | zero =>
      rw [Set.disjoint_left]; intro x hxm hx0
      rw [eulerString_ball_zero, Metric.mem_closedBall, dist_zero_right] at hx0
      linarith [norm_eq_of_mem_eulerString_ball_succ hxm, prime_one_lt_real_euler p]
    | succ n =>
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exact disjoint_eulerString_ball_succ_of_lt p hlt
      · exact absurd rfl hij
      · exact (disjoint_eulerString_ball_succ_of_lt p hgt).symm

private lemma tsum_prime_zpow_neg :
    (∑' n : ℕ, (p : ℝ) ^ (-(n : ℤ))) = (p : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := prime_one_lt_real_euler p
  have hp0 : (0 : ℝ) < (p : ℝ) := prime_pos_real_euler p
  have hfun : (fun n : ℕ ↦ (p : ℝ) ^ (-(n : ℤ))) = fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ n := by
    ext n; rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hfun, tsum_geometric_of_lt_one (inv_nonneg.mpr hp0.le) (inv_lt_one_of_one_lt₀ hp1)]
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
  field_simp [hp0.ne', hp1_ne]

/-- The normalized additive Haar measure of the support of `eulerString p` equals
$\frac{p}{p - 1}$. -/
theorem toReal_localAddHaar_support_eulerString :
    (TauCeti.localAddHaar ℚ_[p] (eulerString p).support).toReal = (p : ℝ) / ((p : ℝ) - 1) := by
  rw [(isFractalString_eulerString p).toReal_localAddHaar_support]
  simp_rw [ballVolume_eulerString]; exact tsum_prime_zpow_neg p

/-- Intersecting the support of `eulerString p` with $\overline{B}(0, 1) = \mathbb{Z}_p$ recovers
precisely its zeroth ball `(eulerString p).ball 0`. -/
theorem support_eulerString_inter_closedBall_zero_one :
    (eulerString p).support ∩ Metric.closedBall 0 1 = (eulerString p).ball 0 := by
  refine Subset.antisymm ?_ (subset_inter (subset_iUnion _ 0) (by simp))
  rintro x ⟨hx_sup, hx_unit⟩
  obtain ⟨k, hxk⟩ := BallFamily.mem_support_iff.mp hx_sup
  cases k with
  | zero => exact hxk
  | succ n =>
    rw [Metric.mem_closedBall, dist_zero_right] at hx_unit
    linarith [norm_eq_of_mem_eulerString_ball_succ hxk, prime_one_lt_real_euler p]

/-- The $p$-adic Euler string `eulerString p` has Minkowski--Bouligand dimension $0$. -/
theorem minkowskiDim_eulerString : (eulerString p).minkowskiDim = 0 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := prime_one_lt_real_euler p
  have hp0 : (0 : ℝ) < (p : ℝ) := prime_pos_real_euler p
  refine BallFamily.minkowskiDim_eq_of_summable_iff le_rfl fun σ hσ ↦ ?_
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · simp only [Real.rpow_zero, lt_irrefl, iff_false]
    exact fun hsum ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)
  · simp only [hσ_pos, iff_true]
    have hfun : (fun n : ℕ ↦ (eulerString p).ballVolume n ^ σ) =
        fun n : ℕ ↦ (((p : ℝ)⁻¹) ^ σ) ^ n := by
      ext n
      rw [ballVolume_eulerString, zpow_neg, zpow_natCast, ← inv_pow,
        ← Real.rpow_natCast ((p : ℝ)⁻¹) n, ← Real.rpow_mul (inv_nonneg.mpr hp0.le),
        mul_comm (n : ℝ) σ, Real.rpow_mul (inv_nonneg.mpr hp0.le), Real.rpow_natCast]
    rw [hfun]
    exact summable_geometric_of_lt_one (Real.rpow_nonneg (inv_nonneg.mpr hp0.le) σ)
      (Real.rpow_lt_one (inv_nonneg.mpr hp0.le) (inv_lt_one_of_one_lt₀ hp1) hσ_pos)

/-- The $p$-adic Euler string `eulerString p` is not self-similar because its Minkowski--Bouligand
dimension is zero. -/
theorem not_isSelfSimilar_eulerString : ¬ (eulerString p).IsSelfSimilar := fun hss ↦ by
  have hpos := hss.minkowskiDim_pos_and_lt_one.1
  rw [minkowskiDim_eulerString] at hpos; exact lt_irrefl 0 hpos

end EulerStringProps

section EulerZetaDef
variable (p : ℕ)

/-- Closed-form meromorphic geometric zeta function
$\zeta_{\mathcal{E}_p}(s) = (1 - 1 / p^s)^{-1}$ of the $p$-adic Euler string. -/
noncomputable def eulerZeta (s : ℂ) : ℂ := (1 - 1 / (p : ℂ) ^ s)⁻¹
/-- Definitional unfolding of `eulerZeta`. -/
theorem eulerZeta_def (s : ℂ) : eulerZeta p s = (1 - 1 / (p : ℂ) ^ s)⁻¹ := rfl

end EulerZetaDef

section EulerZeta
variable (p : ℕ) [hp : Fact p.Prime]

private lemma one_div_prime_cpow_eq_exp (s : ℂ) :
    1 / (p : ℂ) ^ s = Complex.exp (-(Real.log (p : ℝ) : ℂ) * s) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [one_div, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hp_ne, ← Complex.ofReal_natCast p,
    ← Complex.ofReal_log (prime_pos_real_euler p).le]
  congr 1; ring

private lemma analyticAt_eulerZetaDen (z : ℂ) :
    AnalyticAt ℂ (fun s : ℂ ↦ 1 - 1 / (p : ℂ) ^ s) z := by
  rw [show (fun s : ℂ ↦ 1 - 1 / (p : ℂ) ^ s) =
      fun s : ℂ ↦ 1 - Complex.exp (-(Real.log (p : ℝ) : ℂ) * s) from
    funext fun s ↦ by rw [one_div_prime_cpow_eq_exp p s]]
  fun_prop

/-- `eulerZeta p` is meromorphic at every point $z \in \mathbb{C}$. -/
theorem meromorphicAt_eulerZeta (z : ℂ) : MeromorphicAt (eulerZeta p) z :=
  (analyticAt_eulerZetaDen p z).meromorphicAt.inv

/-- `eulerZeta p` is the geometric zeta function of `eulerString p`. -/
theorem isGeometricZeta_eulerString : (eulerString p).IsGeometricZeta (eulerZeta p) := by
  rw [BallFamily.isGeometricZeta_iff]
  refine ⟨meromorphicAt_eulerZeta p, fun s hs ↦ ?_⟩
  rw [minkowskiDim_eulerString] at hs
  have hp0 : (0 : ℝ) < (p : ℝ) := prime_pos_real_euler p
  have hp1 : (1 : ℝ) < (p : ℝ) := prime_one_lt_real_euler p
  have hterm : (fun n : ℕ ↦ ((eulerString p).ballVolume n : ℂ) ^ s) =
      fun n : ℕ ↦ (1 / (p : ℂ) ^ s) ^ n := by
    ext n
    have hv_pos : 0 < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos hp0 _
    rw [ballVolume_eulerString,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv_pos.ne'),
      ← Complex.ofReal_log hv_pos.le, Real.log_zpow, one_div_prime_cpow_eq_exp p s,
      ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hnorm : ‖1 / (p : ℂ) ^ s‖ < 1 := by
    rw [one_div, norm_inv, ← Complex.ofReal_natCast p, Complex.norm_cpow_eq_rpow_re_of_pos hp0 s]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 hs)
  rw [BallFamily.zetaSeries_def, hterm, tsum_geometric_of_norm_lt_one hnorm, eulerZeta_def]

private lemma eulerZetaDen_eq_zero_iff (ω : ℂ) :
    1 - 1 / (p : ℂ) ^ ω = 0 ↔
      ∃ n : ℤ, ω = Complex.I * (n : ℂ) * ((2 * Real.pi / Real.log (p : ℝ) : ℝ) : ℂ) := by
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (prime_one_lt_real_euler p)
  have hlog_ne : (Real.log (p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_pos.ne'
  rw [sub_eq_zero, eq_comm, one_div_prime_cpow_eq_exp p ω, Complex.exp_eq_one_iff]
  have hdiv : (Real.log (p : ℝ) : ℂ) * ((2 * Real.pi / Real.log (p : ℝ) : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, mul_div_cancel₀ _ hlog_ne]
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at hdiv
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, mul_left_cancel₀ hlog_ne ?_⟩
    have hk' : (Real.log (p : ℝ) : ℂ) * ω = -((k : ℂ) * (2 * ↑Real.pi * Complex.I)) := by
      linear_combination -hk
    rw [hk', Int.cast_neg]; linear_combination -(Complex.I * (k : ℂ)) * hdiv.symm
  · rintro ⟨n, rfl⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg]; linear_combination -(Complex.I * (n : ℂ)) * hdiv

private lemma tendsto_sub_mul_eulerZeta_of_den_eq_zero {ω : ℂ}
    (hden0 : 1 - 1 / (p : ℂ) ^ ω = 0) :
    Tendsto (fun z : ℂ ↦ (z - ω) * eulerZeta p z) (𝓝[≠] ω) (𝓝 (1 / (Real.log (p : ℝ) : ℂ))) := by
  let lam : ℂ := (Real.log (p : ℝ) : ℂ)
  have hlam_ne : lam ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (prime_one_lt_real_euler p)).ne'
  have hexp_ω : Complex.exp (-lam * ω) = 1 := by
    rw [← one_div_prime_cpow_eq_exp p ω]; exact (sub_eq_zero.mp hden0).symm
  let den : ℂ → ℂ := fun z ↦ 1 - Complex.exp (-lam * z)
  have hden_ω : den ω = 0 := by dsimp [den]; rw [hexp_ω, sub_self]
  have hderiv : HasDerivAt den lam ω := by
    have hd1 : HasDerivAt (fun z : ℂ ↦ -lam * z) (-lam) ω := by
      simpa using (hasDerivAt_id ω).const_mul (-lam)
    have h2 := hd1.cexp.const_sub 1; rwa [hexp_ω, one_mul, neg_neg] at h2
  have hslope : Tendsto (fun z : ℂ ↦ (z - ω)⁻¹ * den z) (𝓝[≠] ω) (𝓝 lam) :=
    hderiv.tendsto_slope.congr fun z ↦ by rw [slope_def_field, hden_ω, sub_zero, div_eq_inv_mul]
  have hinv := hslope.inv₀ hlam_ne; rw [← one_div] at hinv
  refine hinv.congr fun z ↦ ?_
  rw [eulerZeta_def, one_div_prime_cpow_eq_exp p z]; dsimp [den, lam]
  rw [mul_inv, inv_inv, mul_comm]

private lemma meromorphicOrderAt_eulerZeta_of_den_eq_zero {ω : ℂ}
    (hden0 : 1 - 1 / (p : ℂ) ^ ω = 0) :
    meromorphicOrderAt (eulerZeta p) ω = -1 := by
  have htend := tendsto_sub_mul_eulerZeta_of_den_eq_zero p hden0
  have hge := TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul htend
  have hres := TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_eulerZeta p ω) htend
  have hres_ne : TauCeti.Contour.residue (eulerZeta p) ω ≠ 0 := by
    rw [hres]
    exact one_div_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.log_pos (prime_one_lt_real_euler p)).ne')
  have hlt0 : meromorphicOrderAt (eulerZeta p) ω < 0 := by
    by_contra! hnn
    exact hres_ne (TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg hnn)
  rcases eq_or_ne (meromorphicOrderAt (eulerZeta p) ω) ⊤ with htop | hntop
  · rw [htop] at hlt0; exact absurd le_top hlt0.not_ge
  · lift meromorphicOrderAt (eulerZeta p) ω to ℤ using hntop with k
    have hk_ge : (-1 : ℤ) ≤ k := by exact_mod_cast hge
    have hk_lt : k < (0 : ℤ) := by exact_mod_cast hlt0
    rw [show k = -1 by omega]; rfl

/-- The complex dimensions of `eulerZeta p` form the imaginary lattice
$\{i n \frac{2\pi}{\log p} \mid n \in \mathbb{Z}\}$. -/
theorem complexDimensions_eulerZeta :
    complexDimensions (eulerZeta p) =
      {ω : ℂ | ∃ n : ℤ, ω = Complex.I * (n : ℂ) * ((2 * Real.pi / Real.log (p : ℝ) : ℝ) : ℂ)} := by
  ext ω
  rw [mem_complexDimensions_iff, Set.mem_ofPred_eq, ← eulerZetaDen_eq_zero_iff p]
  refine ⟨fun hlt ↦ ?_, fun h0 ↦ ?_⟩
  · by_contra hne0
    exact hlt.not_ge ((analyticAt_eulerZetaDen p ω).inv hne0).meromorphicOrderAt_nonneg
  · rw [meromorphicOrderAt_eulerZeta_of_den_eq_zero p h0]; decide

/-- Every pole in `complexDimensions (eulerZeta p)` is simple (`meromorphicOrderAt = -1`). -/
theorem meromorphicOrderAt_eulerZeta_of_mem_complexDimensions {ω : ℂ}
    (hω : ω ∈ complexDimensions (eulerZeta p)) :
    meromorphicOrderAt (eulerZeta p) ω = -1 := by
  rw [complexDimensions_eulerZeta, Set.mem_ofPred_eq, ← eulerZetaDen_eq_zero_iff p] at hω
  exact meromorphicOrderAt_eulerZeta_of_den_eq_zero p hω

/-- The $p$-adic Euler string `eulerString p` has oscillatory period $2\pi / \log p$. -/
theorem hasOscillatoryPeriod_eulerString :
    (eulerString p).HasOscillatoryPeriod (2 * Real.pi / Real.log (p : ℝ)) := by
  rw [BallFamily.hasOscillatoryPeriod_iff]
  refine ⟨div_pos (by positivity [Real.pi_pos]) (Real.log_pos (prime_one_lt_real_euler p)),
    eulerZeta p, isGeometricZeta_eulerString p, ?_,
    fun _ hω ↦ meromorphicOrderAt_eulerZeta_of_mem_complexDimensions p hω⟩
  rw [complexDimensions_eulerZeta, minkowskiDim_eulerString, Complex.ofReal_zero]
  simp only [zero_add]

/-- At every complex dimension $\omega$ of `eulerZeta p`, the residue equals $1 / \log p$. -/
theorem residue_eulerZeta_of_mem_complexDimensions {ω : ℂ}
    (hω : ω ∈ complexDimensions (eulerZeta p)) :
    TauCeti.Contour.residue (eulerZeta p) ω = 1 / (Real.log (p : ℝ) : ℂ) := by
  rw [complexDimensions_eulerZeta, Set.mem_ofPred_eq, ← eulerZetaDen_eq_zero_iff p] at hω
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_eulerZeta p ω)
    (tendsto_sub_mul_eulerZeta_of_den_eq_zero p hω)

end EulerZeta

/-! ### Haar-Measure Obstruction for Unrestricted $\prod_p \mathcal{E}_p \subseteq \mathbb{A}_0$ -/

/-- No $p$-adic fractal string $L$ whose ball volumes satisfy $\mu_p(B_n) = p^{-n}$ for all
$n \in \mathbb{N}$ can have its support contained in $\overline{B}(0, 1) = \mathbb{Z}_p$. -/
theorem not_support_subset_closedBall_zero_one_of_euler_volumes {p : ℕ} [Fact p.Prime]
    {L : BallFamily p} (hL : L.IsFractalString)
    (hvol : ∀ n : ℕ, L.ballVolume n = (p : ℝ) ^ (-(n : ℤ))) :
    ¬ (L.support ⊆ Metric.closedBall (0 : ℚ_[p]) 1) := by
  intro hsub
  have hp1 : (1 : ℝ) < (p : ℝ) := prime_one_lt_real_euler p
  have hsub' : L.support ⊆ Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(0 : ℤ))) := by
    simpa using hsub
  have hmeas := measure_mono (μ := TauCeti.localAddHaar ℚ_[p]) hsub'
  rw [localAddHaar_closedBall_padic, neg_zero, zpow_zero] at hmeas
  have hle1 : (TauCeti.localAddHaar ℚ_[p] L.support).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one hmeas
  rw [hL.toReal_localAddHaar_support] at hle1
  simp_rw [hvol] at hle1; rw [tsum_prime_zpow_neg p] at hle1
  have hgt1 : 1 < (p : ℝ) / ((p : ℝ) - 1) := (one_lt_div (sub_pos.mpr hp1)).mpr (by linarith)
  linarith

/-- The support of `eulerString p` is not contained in $\overline{B}(0, 1) = \mathbb{Z}_p$. -/
theorem not_support_eulerString_subset_closedBall_zero_one (p : ℕ) [Fact p.Prime] :
    ¬ ((eulerString p).support ⊆ Metric.closedBall (0 : ℚ_[p]) 1) :=
  not_support_subset_closedBall_zero_one_of_euler_volumes (isFractalString_eulerString p)
    (ballVolume_eulerString p)

/-- For any family of $p$-adic fractal strings $(L_p)_{p \in \mathcal{P}}$ with Euler ball volumes
$\mu_p(B_{p,n}) = p^{-n}$, the unrestricted Cartesian product $\prod_{p \in \mathcal{P}} L_p$
contains an element $x$ satisfying $\|x_p\|_p > 1$ at every prime $p$, which therefore violates
the cofinite integrality condition defining $\mathbb{A}_0$. -/
theorem exists_pi_eulerString_not_cofinite_integral
    {L : ∀ p : Nat.Primes, BallFamily p.1}
    (hL : ∀ p : Nat.Primes, (L p).IsFractalString)
    (hvol : ∀ (p : Nat.Primes) (n : ℕ), (L p).ballVolume n = (p.1 : ℝ) ^ (-(n : ℤ))) :
    ∃ x : ∀ p : Nat.Primes, ℚ_[p.1],
      (∀ p : Nat.Primes, x p ∈ (L p).support) ∧
      (∀ p : Nat.Primes, 1 < ‖x p‖) ∧
      ¬ (∀ᶠ p : Nat.Primes in Filter.cofinite, ‖x p‖ ≤ 1) := by
  have hex (p : Nat.Primes) : ∃ y : ℚ_[p.1], y ∈ (L p).support ∧ 1 < ‖y‖ := by
    have hnot := not_support_subset_closedBall_zero_one_of_euler_volumes (hL p) (hvol p)
    obtain ⟨y, hy_sup, hy_not_ball⟩ := Set.not_subset.mp hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy_not_ball
    exact ⟨y, hy_sup, hy_not_ball⟩
  choose x hx using hex
  have hinf : Infinite Nat.Primes := Nat.Primes.infinite
  refine ⟨x, fun p ↦ (hx p).1, fun p ↦ (hx p).2, fun hcof ↦ ?_⟩
  obtain ⟨p, hp_le, hp_gt⟩ := (hcof.and (Eventually.of_forall fun p ↦ (hx p).2)).exists
  linarith

end Papers.arxiv_2012_11535
