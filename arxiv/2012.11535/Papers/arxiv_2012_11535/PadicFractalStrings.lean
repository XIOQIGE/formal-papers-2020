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

public import PaperLib.NumberTheory.LocalField.TateIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# $p$-Adic Fractal Strings, Haar Tube Volumes, and Minkowski Dimension

This module develops the foundational metric and measure-theoretic framework of $p$-adic fractal
strings in $\mathbb{Q}_p$ with respect to the normalized additive Haar measure $\mu_p$
(`TauCeti.localAddHaar ℚ_[p]`, normalized by $\mu_p(\mathbb{Z}_p) = 1$). It establishes the exact
Haar measure of closed and open $p$-adic metric balls, defines countable families of $p$-adic
balls and $p$-adic fractal strings, proves the exact Haar inner-tube volume series formula, and
develops the Minkowski--Bouligand dimension bounds $0 \le D \le 1$, abscissa of convergence
characterization, Minkowski measurability, and logarithmic Cesàro average Minkowski content.

## Main declarations

* `Papers.arxiv_2012_11535.instMeasurableSpacePadic`,
  `Papers.arxiv_2012_11535.instBorelSpacePadic`,
  `Papers.arxiv_2012_11535.localAddHaar_closedBall_padic`,
  `Papers.arxiv_2012_11535.localAddHaar_ball_padic`: scoped Borel measurable structure on
  $\mathbb{Q}_p$ and normalized additive Haar volumes of closed and open $p$-adic balls.
* `Papers.arxiv_2012_11535.BallFamily`,
  `Papers.arxiv_2012_11535.BallFamily.IsFractalString`,
  `Papers.arxiv_2012_11535.BallFamily.innerTube`,
  `Papers.arxiv_2012_11535.BallFamily.tubeVolume`,
  `Papers.arxiv_2012_11535.BallFamily.IsFractalString.tubeVolume_eq_tsum`: countable families
  of $p$-adic balls, $p$-adic fractal strings, and exact Haar inner-tube volume series.
* `Papers.arxiv_2012_11535.BallFamily.minkowskiDim`,
  `Papers.arxiv_2012_11535.BallFamily.IsFractalString.minkowskiDim_nonneg`,
  `Papers.arxiv_2012_11535.BallFamily.IsFractalString.minkowskiDim_le_one`,
  `Papers.arxiv_2012_11535.BallFamily.IsMinkowskiMeasurable`,
  `Papers.arxiv_2012_11535.BallFamily.HasAvgMinkowskiContent`: Minkowski--Bouligand dimension,
  bounds $0 \le D \le 1$, Minkowski measurability, and average Minkowski content.

## Source correspondence

* `arXiv:2012.11535v1`, Section 2, pp. 4--5 (ultrametric balls and normalized additive Haar
  measure $\mu_p$ on $\mathbb{Q}_p$) and Section 3--Section 4.1, pp. 5--13 ($p$-adic fractal
  strings, inner $\varepsilon$-tubes, Minkowski--Bouligand dimension, Minkowski measurability,
  and average Minkowski content).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2012_11535

/-! ### Borel Measurable Structure and Haar Volumes of $p$-Adic Balls -/

/-- The canonical Borel measurable space on the field $\mathbb{Q}_p$ of $p$-adic numbers. -/
noncomputable scoped instance instMeasurableSpacePadic (p : ℕ) [Fact p.Prime] :
    MeasurableSpace ℚ_[p] :=
  borel ℚ_[p]

/-- Equipped with `instMeasurableSpacePadic`, $\mathbb{Q}_p$ is a Borel measurable space. -/
scoped instance instBorelSpacePadic (p : ℕ) [Fact p.Prime] : BorelSpace ℚ_[p] := ⟨rfl⟩

section PadicBalls

variable (p : ℕ) [hp : Fact p.Prime]

private lemma prime_one_lt_real : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
private lemma prime_pos_real : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans (prime_one_lt_real p)

/-- In $\mathbb{Q}_p$, the metric closed ball centered at $0$ of radius $p^{-r}$
($r \in \mathbb{Z}$) coincides with `TauCeti.valuationBall ℚ_[p] r`. -/
theorem closedBall_zero_padic_eq_valuationBall (r : ℤ) :
    Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-r)) = TauCeti.valuationBall ℚ_[p] r := by
  ext x
  rw [Metric.mem_closedBall, dist_zero_right,
    TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, Padic.natCard_residueField p]
  have hcast : ((TauCeti.normalizedAbsoluteValue ℚ_[p] x : ℚ≥0) : ℝ) = ‖x‖ := by
    change (((TauCeti.normalizedAbsoluteValue ℚ_[p] x : ℚ≥0) : ℝ≥0) : ℝ) = ‖x‖
    rw [Padic.normalizedAbsoluteValue_eq_nnnorm p x, coe_nnNorm]
  rw [← NNRat.cast_le (K := ℝ), hcast, show (((p : ℚ≥0) ^ (-r) : ℚ≥0) : ℝ) = (p : ℝ) ^ (-r) by
    push_cast; rfl]

/-- Every open metric ball of radius $p^{-r}$ in $\mathbb{Q}_p$ equals the closed metric ball of
radius $p^{-(r + 1)}$. -/
theorem ball_padic_eq_closedBall (a : ℚ_[p]) (r : ℤ) :
    Metric.ball a ((p : ℝ) ^ (-r)) = Metric.closedBall a ((p : ℝ) ^ (-(r + 1))) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := prime_one_lt_real p
  ext x; simp only [Metric.mem_ball, Metric.mem_closedBall, dist_eq_norm]
  rcases eq_or_ne (x - a) 0 with h0 | hne
  · simp [h0, zpow_pos (prime_pos_real p), (zpow_pos (prime_pos_real p) _).le]
  · rw [Padic.norm_eq_zpow_neg_valuation hne, zpow_lt_zpow_iff_right₀ hp1,
      zpow_le_zpow_iff_right₀ hp1]; omega

/-- Under the normalized additive Haar measure $\mu_p$ on $\mathbb{Q}_p$, every closed ball
$B(a, p^{-r}) = a + p^r \mathbb{Z}_p$ has measure $p^{-r}$. -/
theorem localAddHaar_closedBall_padic (a : ℚ_[p]) (r : ℤ) :
    TauCeti.localAddHaar ℚ_[p] (Metric.closedBall a ((p : ℝ) ^ (-r))) =
      ENNReal.ofReal ((p : ℝ) ^ (-r)) := by
  have htrans : Metric.closedBall a ((p : ℝ) ^ (-r)) =
      a +ᵥ Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-r)) := by
    ext x
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm (-a) x, ← sub_eq_add_neg,
      Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, dist_zero_right]
  have hnnr : ((p : ℝ) ^ (-r)) = (((p : ℝ≥0) ^ (-r) : ℝ≥0) : ℝ) := by push_cast; rfl
  rw [htrans, measure_vadd, closedBall_zero_padic_eq_valuationBall p r,
    TauCeti.localAddHaar_valuationBall, Padic.natCard_residueField p, hnnr,
    ENNReal.ofReal_coe_nnreal, ENNReal.coe_zpow (Nat.cast_ne_zero.mpr hp.out.ne_zero),
    ENNReal.coe_natCast]

/-- Under the normalized additive Haar measure $\mu_p$ on $\mathbb{Q}_p$, every open ball
$B^\circ(a, p^{-r}) = a + p^{r+1}\mathbb{Z}_p$ has measure $p^{-(r + 1)}$. -/
theorem localAddHaar_ball_padic (a : ℚ_[p]) (r : ℤ) :
    TauCeti.localAddHaar ℚ_[p] (Metric.ball a ((p : ℝ) ^ (-r))) =
      ENNReal.ofReal ((p : ℝ) ^ (-(r + 1))) := by
  rw [ball_padic_eq_closedBall p a r, localAddHaar_closedBall_padic p a (r + 1)]

end PadicBalls

/-! ### Countable Families of $p$-Adic Balls and Haar Tube Volumes -/

/-- A countable indexed family of $p$-adic balls $a_i + p^{r_i}\mathbb{Z}_p \subseteq \mathbb{Q}_p$,
specified by centers `center : ℕ → ℚ_[p]` and integral valuation levels `level : ℕ → ℤ`. -/
@[ext]
structure BallFamily (p : ℕ) [Fact p.Prime] where
  /-- The center $a_i \in \mathbb{Q}_p$ of the $i$-th ball. -/
  center : ℕ → ℚ_[p]
  /-- The valuation exponent $r_i \in \mathbb{Z}$ determining the radius $p^{-r_i}$. -/
  level : ℕ → ℤ

namespace BallFamily

section HaarAndDimension

variable {p : ℕ} [hp : Fact p.Prime]

/-- The metric radius $p^{-r_i} \in \mathbb{R}$ of the $i$-th ball in a `BallFamily`. -/
noncomputable def scale (L : BallFamily p) (i : ℕ) : ℝ := (p : ℝ) ^ (-L.level i)

theorem scale_def (L : BallFamily p) (i : ℕ) : L.scale i = (p : ℝ) ^ (-L.level i) := rfl

/-- Every ball scale $p^{-r_i}$ of $L$ is strictly positive. -/
theorem scale_pos (L : BallFamily p) (i : ℕ) : 0 < L.scale i := zpow_pos (prime_pos_real p) _

/-- The $i$-th $p$-adic ball $a_i + p^{r_i}\mathbb{Z}_p = \overline{B}(a_i, p^{-r_i})$ in
$\mathbb{Q}_p$. -/
noncomputable def ball (L : BallFamily p) (i : ℕ) : Set ℚ_[p] :=
  Metric.closedBall (L.center i) (L.scale i)

theorem ball_def (L : BallFamily p) (i : ℕ) :
    L.ball i = Metric.closedBall (L.center i) (L.scale i) := rfl

@[simp, grind =] theorem mem_ball_iff {L : BallFamily p} {i : ℕ} {x : ℚ_[p]} :
    x ∈ L.ball i ↔ dist x (L.center i) ≤ L.scale i := Metric.mem_closedBall

/-- The metric boundary (sphere) $\{x \in \mathbb{Q}_p \mid d(x, a_i) = p^{-r_i}\}$ of the $i$-th
ball in a `BallFamily`. -/
noncomputable def metricBoundary (L : BallFamily p) (i : ℕ) : Set ℚ_[p] :=
  Metric.sphere (L.center i) (L.scale i)

theorem metricBoundary_def (L : BallFamily p) (i : ℕ) :
    L.metricBoundary i = Metric.sphere (L.center i) (L.scale i) := rfl

@[simp, grind =] theorem mem_metricBoundary_iff {L : BallFamily p} {i : ℕ} {x : ℚ_[p]} :
    x ∈ L.metricBoundary i ↔ dist x (L.center i) = L.scale i := Metric.mem_sphere

/-- The metric interior (open ball) $\{x \in \mathbb{Q}_p \mid d(x, a_i) < p^{-r_i}\}$ of the $i$-th
ball in a `BallFamily`. -/
noncomputable def metricInterior (L : BallFamily p) (i : ℕ) : Set ℚ_[p] :=
  Metric.ball (L.center i) (L.scale i)

theorem metricInterior_def (L : BallFamily p) (i : ℕ) :
    L.metricInterior i = Metric.ball (L.center i) (L.scale i) := rfl

@[simp, grind =] theorem mem_metricInterior_iff {L : BallFamily p} {i : ℕ} {x : ℚ_[p]} :
    x ∈ L.metricInterior i ↔ dist x (L.center i) < L.scale i := Metric.mem_ball

/-- The metric interior of the $i$-th ball equals the closed ball of radius $p^{-(r_i + 1)}$. -/
theorem metricInterior_eq_closedBall (L : BallFamily p) (i : ℕ) :
    L.metricInterior i = Metric.closedBall (L.center i) ((p : ℝ) ^ (-(L.level i + 1))) :=
  ball_padic_eq_closedBall p (L.center i) (L.level i)

/-- The union $\bigcup_{i \in \mathbb{N}} B_i \subseteq \mathbb{Q}_p$ of all balls in $L$. -/
noncomputable def support (L : BallFamily p) : Set ℚ_[p] := ⋃ i : ℕ, L.ball i

theorem support_def (L : BallFamily p) : L.support = ⋃ i : ℕ, L.ball i := rfl

@[simp, grind =] theorem mem_support_iff {L : BallFamily p} {x : ℚ_[p]} :
    x ∈ L.support ↔ ∃ i : ℕ, x ∈ L.ball i := Set.mem_iUnion

/-- The union $\bigcup_{i \in \mathbb{N}} \partial_{\mathrm{m}} B_i \subseteq \mathbb{Q}_p$ of the
metric boundaries of all balls in $L$. -/
noncomputable def boundarySupport (L : BallFamily p) : Set ℚ_[p] := ⋃ i : ℕ, L.metricBoundary i

theorem boundarySupport_def (L : BallFamily p) :
    L.boundarySupport = ⋃ i : ℕ, L.metricBoundary i := rfl

@[simp, grind =] theorem mem_boundarySupport_iff {L : BallFamily p} {x : ℚ_[p]} :
    x ∈ L.boundarySupport ↔ ∃ i : ℕ, x ∈ L.metricBoundary i := Set.mem_iUnion

/-- The union $\bigcup_{i \in \mathbb{N}} B_i^\circ \subseteq \mathbb{Q}_p$ of the metric interiors
of all balls in $L$. -/
noncomputable def interiorSupport (L : BallFamily p) : Set ℚ_[p] := ⋃ i : ℕ, L.metricInterior i

theorem interiorSupport_def (L : BallFamily p) :
    L.interiorSupport = ⋃ i : ℕ, L.metricInterior i := rfl

@[simp, grind =] theorem mem_interiorSupport_iff {L : BallFamily p} {x : ℚ_[p]} :
    x ∈ L.interiorSupport ↔ ∃ i : ℕ, x ∈ L.metricInterior i := Set.mem_iUnion

/-- A countable family of $p$-adic balls is a $p$-adic fractal string if its balls are pairwise
disjoint and their union `L.support` is metrically bounded in $\mathbb{Q}_p$. -/
def IsFractalString (L : BallFamily p) : Prop :=
  Pairwise (fun i j ↦ Disjoint (L.ball i) (L.ball j)) ∧ Bornology.IsBounded L.support

theorem isFractalString_def (L : BallFamily p) :
    L.IsFractalString =
      (Pairwise (fun i j ↦ Disjoint (L.ball i) (L.ball j)) ∧ Bornology.IsBounded L.support) := rfl

@[simp, grind =] theorem isFractalString_iff {L : BallFamily p} :
    L.IsFractalString ↔
      Pairwise (fun i j ↦ Disjoint (L.ball i) (L.ball j)) ∧ Bornology.IsBounded L.support :=
  Iff.rfl

/-- The inner $\varepsilon$-neighborhood $\{x \in \mathrm{int}_{\mathrm{m}}(L) \mid
\mathrm{dist}(x, \partial_{\mathrm{m}} L) < \varepsilon\}$ of a ball family $L$. -/
noncomputable def innerTube (L : BallFamily p) (ε : ℝ) : Set ℚ_[p] :=
  {x ∈ L.interiorSupport | Metric.infDist x L.boundarySupport < ε}

theorem innerTube_def (L : BallFamily p) (ε : ℝ) :
    L.innerTube ε = {x ∈ L.interiorSupport | Metric.infDist x L.boundarySupport < ε} := rfl

@[simp, grind =] theorem mem_innerTube_iff {L : BallFamily p} {ε : ℝ} {x : ℚ_[p]} :
    x ∈ L.innerTube ε ↔ x ∈ L.interiorSupport ∧ Metric.infDist x L.boundarySupport < ε := Iff.rfl

/-- The real-valued normalized Haar volume $\mu_p(B_i) \in \mathbb{R}$ of the $i$-th ball of $L$. -/
noncomputable def ballVolume (L : BallFamily p) (i : ℕ) : ℝ :=
  (TauCeti.localAddHaar ℚ_[p] (L.ball i)).toReal

theorem ballVolume_def (L : BallFamily p) (i : ℕ) :
    L.ballVolume i = (TauCeti.localAddHaar ℚ_[p] (L.ball i)).toReal := rfl

/-- The normalized Haar volume of the $i$-th ball equals its metric scale $p^{-r_i}$. -/
@[simp, grind =]
theorem ballVolume_eq_scale (L : BallFamily p) (i : ℕ) : L.ballVolume i = L.scale i := by
  rw [ballVolume_def, ball_def, scale_def, localAddHaar_closedBall_padic,
    ENNReal.toReal_ofReal (zpow_pos (prime_pos_real p) _).le]

/-- Every ball volume $\mu_p(B_i)$ is strictly positive. -/
theorem ballVolume_pos (L : BallFamily p) (i : ℕ) : 0 < L.ballVolume i := by
  rw [ballVolume_eq_scale]; exact L.scale_pos i

/-- The normalized Haar volume of the metric interior $B_i^\circ$ is $\mu_p(B_i) / p$. -/
theorem toReal_localAddHaar_metricInterior (L : BallFamily p) (i : ℕ) :
    (TauCeti.localAddHaar ℚ_[p] (L.metricInterior i)).toReal = L.ballVolume i / (p : ℝ) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := prime_pos_real p
  rw [metricInterior_def, scale_def, localAddHaar_ball_padic,
    ENNReal.toReal_ofReal (zpow_pos hp0 _).le, ballVolume_eq_scale, scale_def,
    show -(L.level i + 1) = -L.level i - 1 by ring, zpow_sub₀ hp0.ne', zpow_one]

private lemma toReal_tsum_ofReal_eq {f : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hsum : Summable f) :
    (∑' i : ℕ, ENNReal.ofReal (f i)).toReal = ∑' i : ℕ, f i := by
  let g : ℕ → ℝ≥0 := fun i ↦ Real.toNNReal (f i)
  have hg_coe (i : ℕ) : (g i : ℝ) = f i := Real.coe_toNNReal (f i) (hf0 i)
  have hg_sum : Summable g := by rw [← NNReal.summable_coe]; simpa [hg_coe] using hsum
  simp_rw [show ∀ i : ℕ, ENNReal.ofReal (f i) = (g i : ℝ≥0∞) from fun _ ↦ rfl]
  rw [← ENNReal.coe_tsum hg_sum, ENNReal.coe_toReal]
  simpa [hg_coe] using (NNReal.coe_tsum (f := g))

private lemma localAddHaar_support_ne_top {L : BallFamily p} (hL : L.IsFractalString) :
    TauCeti.localAddHaar ℚ_[p] L.support ≠ ⊤ := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℚ_[p]) |>.mp hL.2
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt R (prime_one_lt_real p)
  have hsub : L.support ⊆ Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(-(k : ℤ)))) :=
    hR.trans (Metric.closedBall_subset_closedBall (by simpa using hk.le))
  refine ((measure_mono hsub).trans_lt ?_).ne
  rw [localAddHaar_closedBall_padic]; exact ENNReal.ofReal_lt_top

/-- The ball volumes of any $p$-adic fractal string form a summable series in $\mathbb{R}$. -/
theorem IsFractalString.summable_ballVolume {L : BallFamily p} (hL : L.IsFractalString) :
    Summable L.ballVolume := by
  have hfin := localAddHaar_support_ne_top hL
  rw [support_def, measure_iUnion hL.1 (fun _ ↦ Metric.isClosed_closedBall.measurableSet)] at hfin
  let g : ℕ → ℝ≥0 := fun i ↦ ⟨L.scale i, (L.scale_pos i).le⟩
  have hcoe : (fun i ↦ TauCeti.localAddHaar ℚ_[p] (L.ball i)) = fun i ↦ (g i : ℝ≥0∞) := by
    ext i
    rw [ball_def, scale_def, localAddHaar_closedBall_padic,
      ENNReal.ofReal_eq_coe_nnreal (zpow_pos (prime_pos_real p) _).le]; rfl
  rw [hcoe, ENNReal.tsum_coe_ne_top_iff_summable] at hfin
  rw [show L.ballVolume = fun i ↦ (g i : ℝ) from funext fun i ↦ L.ballVolume_eq_scale i]
  exact NNReal.summable_coe.mpr hfin

/-- For any $p$-adic fractal string $L$, the normalized Haar measure of `L.support` equals the sum
of its ball volumes. -/
theorem IsFractalString.toReal_localAddHaar_support {L : BallFamily p} (hL : L.IsFractalString) :
    (TauCeti.localAddHaar ℚ_[p] L.support).toReal = ∑' i : ℕ, L.ballVolume i := by
  rw [support_def, measure_iUnion hL.1 (fun _ ↦ Metric.isClosed_closedBall.measurableSet)]
  simp_rw [show ∀ i, TauCeti.localAddHaar ℚ_[p] (L.ball i) = ENNReal.ofReal (L.ballVolume i) from
    fun i ↦ by rw [ballVolume_eq_scale, ball_def, scale_def, localAddHaar_closedBall_padic]]
  exact toReal_tsum_ofReal_eq (fun i ↦ (L.ballVolume_pos i).le) hL.summable_ballVolume

/-- Every metric boundary sphere `L.metricBoundary i` contains $a_i + p^{r_i}$ and is nonempty. -/
theorem metricBoundary_nonempty (L : BallFamily p) (i : ℕ) : (L.metricBoundary i).Nonempty := by
  refine ⟨L.center i + (p : ℚ_[p]) ^ L.level i, ?_⟩
  rw [mem_metricBoundary_iff, scale_def, dist_eq_norm, add_sub_cancel_left, norm_zpow,
    Padic.norm_p, inv_zpow, ← zpow_neg]

/-- For any $p$-adic fractal string $L$ and any $x \in \mathrm{int}_{\mathrm{m}}(B_i)$, the infimum
distance from $x$ to `L.boundarySupport` is `L.scale i`. -/
theorem IsFractalString.infDist_boundarySupport_eq_scale {L : BallFamily p}
    (hL : L.IsFractalString) {i : ℕ} {x : ℚ_[p]} (hx : x ∈ L.metricInterior i) :
    Metric.infDist x L.boundarySupport = L.scale i := by
  rw [mem_metricInterior_iff] at hx
  obtain ⟨y₀, hy₀⟩ := L.metricBoundary_nonempty i
  have hy₀_mem : y₀ ∈ L.boundarySupport := mem_boundarySupport_iff.mpr ⟨i, hy₀⟩
  have hdist_y₀ : dist x y₀ = L.scale i := by
    have hcy₀ : dist (L.center i) y₀ = L.scale i := dist_comm y₀ _ ▸ mem_metricBoundary_iff.mp hy₀
    rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist x (L.center i) y₀ (by linarith), hcy₀,
      max_eq_right hx.le]
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hy₀_mem).trans_eq hdist_y₀) ?_
  rw [Metric.le_infDist ⟨y₀, hy₀_mem⟩]; intro y hy
  obtain ⟨j, hj⟩ := mem_boundarySupport_iff.mp hy
  rcases eq_or_ne j i with rfl | hji
  · have hcy : dist (L.center j) y = L.scale j := dist_comm y _ ▸ mem_metricBoundary_iff.mp hj
    rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist x (L.center j) y (by linarith), hcy,
      max_eq_right hx.le]
  · by_contra! hlt
    have hy_ball_i : y ∈ L.ball i := mem_ball_iff.mpr <|
      (IsUltrametricDist.dist_triangle_max y x (L.center i)).trans
        (max_le (dist_comm x y ▸ hlt.le) hx.le)
    exact Set.disjoint_left.mp (hL.1 hji.symm) hy_ball_i (Metric.sphere_subset_closedBall hj)

/-- The real-valued normalized Haar volume $V_L(\varepsilon) = \mu_p(\mathcal{N}_\varepsilon(L))$ of
the inner $\varepsilon$-neighborhood of $L$. -/
noncomputable def tubeVolume (L : BallFamily p) (ε : ℝ) : ℝ :=
  (TauCeti.localAddHaar ℚ_[p] (L.innerTube ε)).toReal

theorem tubeVolume_def (L : BallFamily p) (ε : ℝ) :
    L.tubeVolume ε = (TauCeti.localAddHaar ℚ_[p] (L.innerTube ε)).toReal := rfl

/-- Exact Haar inner-tube volume formula for a $p$-adic fractal string:
$V_L(\varepsilon) = \sum_{i : \mu_p(B_i) < \varepsilon} \mu_p(B_i) / p$. -/
theorem IsFractalString.tubeVolume_eq_tsum {L : BallFamily p} (hL : L.IsFractalString) (ε : ℝ) :
    L.tubeVolume ε = ∑' i : ℕ, if L.ballVolume i < ε then L.ballVolume i / (p : ℝ) else 0 := by
  let A : ℕ → Set ℚ_[p] := fun i ↦ if L.ballVolume i < ε then L.metricInterior i else ∅
  have hdecomp : L.innerTube ε = ⋃ i : ℕ, A i := by
    ext x; constructor
    · intro hx; obtain ⟨hx_int, hdist⟩ := mem_innerTube_iff.mp hx
      obtain ⟨i, hxi⟩ := mem_interiorSupport_iff.mp hx_int
      rw [hL.infDist_boundarySupport_eq_scale hxi, ← ballVolume_eq_scale] at hdist
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      change x ∈ if L.ballVolume i < ε then L.metricInterior i else ∅
      rw [show (if L.ballVolume i < ε then L.metricInterior i else ∅) = L.metricInterior i from
        by split_ifs; rfl]
      exact hxi
    · intro hx; obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx; dsimp [A] at hxi
      split_ifs at hxi with hlt
      · exact mem_innerTube_iff.mpr ⟨mem_interiorSupport_iff.mpr ⟨i, hxi⟩,
          by rwa [hL.infDist_boundarySupport_eq_scale hxi, ← ballVolume_eq_scale]⟩
      · exact False.elim hxi
  have hA_disj : Pairwise (fun i j ↦ Disjoint (A i) (A j)) := fun i j hij ↦
    (hL.1 hij).mono (by dsimp [A]; split_ifs <;> [exact Metric.ball_subset_closedBall; simp])
      (by dsimp [A]; split_ifs <;> [exact Metric.ball_subset_closedBall; simp])
  have hA_meas (i : ℕ) : MeasurableSet (A i) := by
    dsimp [A]; split_ifs <;> [exact Metric.isOpen_ball.measurableSet; exact MeasurableSet.empty]
  let f : ℕ → ℝ := fun i ↦ if L.ballVolume i < ε then L.ballVolume i / (p : ℝ) else 0
  have hf_nn (i : ℕ) : 0 ≤ f i := by
    dsimp [f]; split_ifs <;> positivity [L.ballVolume_pos i, prime_pos_real p]
  have hA_vol (i : ℕ) : TauCeti.localAddHaar ℚ_[p] (A i) = ENNReal.ofReal (f i) := by
    dsimp [A, f]; split_ifs
    · have hfin : TauCeti.localAddHaar ℚ_[p] (L.metricInterior i) ≠ ⊤ := by
        rw [metricInterior_def, scale_def, localAddHaar_ball_padic]; exact ENNReal.ofReal_ne_top
      rw [← ENNReal.ofReal_toReal hfin, L.toReal_localAddHaar_metricInterior i]
    · simp
  have hf_sum : Summable f := Summable.of_nonneg_of_le hf_nn (fun i ↦ by
    dsimp [f]; split_ifs
    · exact div_le_self (L.ballVolume_pos i).le (prime_one_lt_real p).le
    · exact (L.ballVolume_pos i).le) hL.summable_ballVolume
  rw [tubeVolume_def, hdecomp, measure_iUnion hA_disj hA_meas]; simp_rw [hA_vol]
  exact toReal_tsum_ofReal_eq hf_nn hf_sum

/-- The Minkowski--Bouligand dimension (abscissa of convergence)
$D_L = \inf\{\sigma \ge 0 \mid \sum_{i=0}^\infty \mu_p(B_i)^\sigma < \infty\}$ of $L$. -/
noncomputable def minkowskiDim (L : BallFamily p) : ℝ :=
  sInf {σ : ℝ | 0 ≤ σ ∧ Summable (fun i : ℕ ↦ L.ballVolume i ^ σ)}

theorem minkowskiDim_def (L : BallFamily p) :
    L.minkowskiDim = sInf {σ : ℝ | 0 ≤ σ ∧ Summable (fun i : ℕ ↦ L.ballVolume i ^ σ)} := rfl

private lemma bddBelow_summable_rpow_set (L : BallFamily p) :
    BddBelow {σ : ℝ | 0 ≤ σ ∧ Summable (fun i : ℕ ↦ L.ballVolume i ^ σ)} := ⟨0, fun _ h ↦ h.1⟩

private lemma one_mem_summable_rpow_set {L : BallFamily p} (hL : L.IsFractalString) :
    (1 : ℝ) ∈ {σ : ℝ | 0 ≤ σ ∧ Summable (fun i : ℕ ↦ L.ballVolume i ^ σ)} := by
  refine ⟨zero_le_one, ?_⟩; simp_rw [Real.rpow_one]; exact hL.summable_ballVolume

private lemma summable_rpow_mono {L : BallFamily p} {σ₁ σ₂ : ℝ} (h₀ : 0 ≤ σ₁) (h₁₂ : σ₁ ≤ σ₂)
    (hsum : Summable (fun i : ℕ ↦ L.ballVolume i ^ σ₁)) :
    Summable (fun i : ℕ ↦ L.ballVolume i ^ σ₂) := by
  rcases eq_or_lt_of_le h₀ with rfl | hpos
  · exfalso
    rw [show (fun i : ℕ ↦ L.ballVolume i ^ (0 : ℝ)) = fun _ ↦ (1 : ℝ) from
      funext fun _ ↦ by simp] at hsum
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)
  · have hev : ∀ᶠ i : ℕ in atTop, L.ballVolume i ^ σ₁ < 1 :=
      hsum.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)
    refine Summable.of_nonneg_of_le (fun i ↦ Real.rpow_nonneg (L.ballVolume_pos i).le _)
      (fun i ↦ le_max_right (L.ballVolume i ^ σ₁) (L.ballVolume i ^ σ₂)) (hsum.congr_atTop ?_)
    filter_upwards [hev] with i hi
    have hle1 : L.ballVolume i ≤ 1 := by by_contra! hgt; linarith [Real.one_lt_rpow hgt hpos]
    exact (max_eq_left (Real.rpow_le_rpow_of_exponent_ge (L.ballVolume_pos i) hle1 h₁₂)).symm

/-- Every $p$-adic fractal string has nonnegative Minkowski--Bouligand dimension. -/
theorem IsFractalString.minkowskiDim_nonneg {L : BallFamily p} (hL : L.IsFractalString) :
    0 ≤ L.minkowskiDim := le_csInf ⟨1, one_mem_summable_rpow_set hL⟩ fun _ h ↦ h.1

/-- Every $p$-adic fractal string has Minkowski--Bouligand dimension at most $1$. -/
theorem IsFractalString.minkowskiDim_le_one {L : BallFamily p} (hL : L.IsFractalString) :
    L.minkowskiDim ≤ 1 := csInf_le (bddBelow_summable_rpow_set L) (one_mem_summable_rpow_set hL)

/-- For any $p$-adic fractal string $L$ and exponent $\sigma > D_L$, the $p$-adic length series
$\sum_{i=0}^\infty \mu_p(B_i)^\sigma$ converges. -/
theorem summable_rpow_of_minkowskiDim_lt {L : BallFamily p} (hL : L.IsFractalString)
    {σ : ℝ} (hσ : L.minkowskiDim < σ) : Summable (fun i : ℕ ↦ L.ballVolume i ^ σ) := by
  obtain ⟨σ₀, hσ₀_mem, hσ₀_lt⟩ := exists_lt_of_csInf_lt ⟨1, one_mem_summable_rpow_set hL⟩ hσ
  exact summable_rpow_mono hσ₀_mem.1 hσ₀_lt.le hσ₀_mem.2

/-- For any exponent $0 \le \sigma < D_L$, $\sum_{i=0}^\infty \mu_p(B_i)^\sigma$ diverges. -/
theorem not_summable_rpow_of_lt_minkowskiDim {L : BallFamily p} {σ : ℝ}
    (hσ₀ : 0 ≤ σ) (hσ : σ < L.minkowskiDim) : ¬ Summable (fun i : ℕ ↦ L.ballVolume i ^ σ) :=
  fun hsum ↦ hσ.not_ge (csInf_le (bddBelow_summable_rpow_set L) ⟨hσ₀, hsum⟩)

/-- Characterization of `minkowskiDim` from its exact abscissa of convergence $D \ge 0$. -/
theorem minkowskiDim_eq_of_summable_iff {L : BallFamily p} {D : ℝ} (hD : 0 ≤ D)
    (hiff : ∀ σ : ℝ, 0 ≤ σ → (Summable (fun i : ℕ ↦ L.ballVolume i ^ σ) ↔ D < σ)) :
    L.minkowskiDim = D := by
  have hset : {σ : ℝ | 0 ≤ σ ∧ Summable (fun i : ℕ ↦ L.ballVolume i ^ σ)} = Set.Ioi D := by
    ext σ; simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    exact ⟨fun ⟨h0, hs⟩ ↦ (hiff σ h0).mp hs,
      fun hlt ↦ ⟨hD.trans hlt.le, (hiff σ (hD.trans hlt.le)).mpr hlt⟩⟩
  rw [minkowskiDim_def, hset, csInf_Ioi]

/-- Tube-volume scaling bridge: for any $p$-adic fractal string $L$ and exponent
$D_L < \sigma < 1$, $V_L(\varepsilon) / \varepsilon^{1 - \sigma} \to 0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_tubeVolume_div_rpow_zero_of_minkowskiDim_lt {L : BallFamily p}
    (hL : L.IsFractalString) {σ : ℝ} (hσ₁ : L.minkowskiDim < σ) (hσ₂ : σ < 1) :
    Tendsto (fun ε : ℝ ↦ L.tubeVolume ε / ε ^ (1 - σ)) (𝓝[>] 0) (𝓝 0) := by
  let τ : ℝ := (L.minkowskiDim + σ) / 2
  have hτ_gt : L.minkowskiDim < τ := by dsimp [τ]; linarith
  have hsum_τ := summable_rpow_of_minkowskiDim_lt hL hτ_gt
  let C : ℝ := ∑' i : ℕ, L.ballVolume i ^ τ
  have hστ : 0 < σ - τ := by dsimp [τ]; linarith
  have h1τ : 0 < 1 - τ := by dsimp [τ]; linarith
  have hupper : Tendsto (fun ε : ℝ ↦ C * ε ^ (σ - τ)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ C * ε ^ (σ - τ)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 (σ - τ) (Or.inr hστ.le))
    simpa [Real.zero_rpow hστ.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε0 : 0 < ε)
    rw [tubeVolume_def]; exact div_nonneg ENNReal.toReal_nonneg (Real.rpow_pos_of_pos hε0 _).le
  · filter_upwards [self_mem_nhdsWithin] with ε (hε0 : 0 < ε)
    have hterm_le (i : ℕ) : (if L.ballVolume i < ε then L.ballVolume i / (p : ℝ) else 0) ≤
        ε ^ (1 - τ) * L.ballVolume i ^ τ := by
      split_ifs with hlt
      · have hv0 : 0 < L.ballVolume i := L.ballVolume_pos i
        calc L.ballVolume i / (p : ℝ) ≤ L.ballVolume i :=
              div_le_self hv0.le (prime_one_lt_real p).le
          _ = L.ballVolume i ^ (1 - τ) * L.ballVolume i ^ τ := by
              rw [← Real.rpow_add hv0, sub_add_cancel, Real.rpow_one]
          _ ≤ ε ^ (1 - τ) * L.ballVolume i ^ τ := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hv0.le hlt.le h1τ.le) (Real.rpow_nonneg hv0.le _)
      · positivity [Real.rpow_pos_of_pos hε0 (1 - τ), Real.rpow_pos_of_pos (L.ballVolume_pos i) τ]
    have hf_sum :
        Summable (fun i : ℕ ↦ if L.ballVolume i < ε then L.ballVolume i / (p : ℝ) else 0) :=
      Summable.of_nonneg_of_le
        (fun i ↦ by split_ifs <;> positivity [L.ballVolume_pos i, prime_pos_real p])
        hterm_le (hsum_τ.mul_left _)
    have htube_le : L.tubeVolume ε ≤ C * ε ^ (1 - τ) := by
      rw [hL.tubeVolume_eq_tsum ε]
      exact (Summable.tsum_le_tsum hterm_le hf_sum (hsum_τ.mul_left _)).trans_eq
        (by rw [tsum_mul_left, mul_comm])
    calc L.tubeVolume ε / ε ^ (1 - σ)
        ≤ (C * ε ^ (1 - τ)) / ε ^ (1 - σ) :=
          div_le_div_of_nonneg_right htube_le (Real.rpow_pos_of_pos hε0 _).le
      _ = C * ε ^ (σ - τ) := by
          rw [mul_div_assoc, ← Real.rpow_sub hε0, show 1 - τ - (1 - σ) = σ - τ by ring]

/-- A $p$-adic ball family $L$ is Minkowski measurable if
$V_L(\varepsilon) / \varepsilon^{1 - D_L}$ converges to a finite positive limit as
$\varepsilon \to 0^+$. -/
def IsMinkowskiMeasurable (L : BallFamily p) : Prop :=
  ∃ M : ℝ, 0 < M ∧ Filter.Tendsto (fun ε : ℝ ↦ L.tubeVolume ε / ε ^ (1 - L.minkowskiDim))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds M)

theorem isMinkowskiMeasurable_def (L : BallFamily p) :
    L.IsMinkowskiMeasurable = ∃ M : ℝ, 0 < M ∧
      Filter.Tendsto (fun ε : ℝ ↦ L.tubeVolume ε / ε ^ (1 - L.minkowskiDim))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds M) := rfl

@[simp, grind =] theorem isMinkowskiMeasurable_iff {L : BallFamily p} :
    L.IsMinkowskiMeasurable ↔ ∃ M : ℝ, 0 < M ∧
      Filter.Tendsto (fun ε : ℝ ↦ L.tubeVolume ε / ε ^ (1 - L.minkowskiDim))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds M) := Iff.rfl

/-- A $p$-adic ball family $L$ has average Minkowski content $M \in \mathbb{R}$ if the logarithmic
Cesàro average $(\log T)^{-1} \int_{T^{-1}}^1 V_L(\varepsilon) \varepsilon^{D_L - 1}\,
d\varepsilon/\varepsilon$ converges to $M$ as $T \to \infty$. -/
def HasAvgMinkowskiContent (L : BallFamily p) (M : ℝ) : Prop :=
  Filter.Tendsto (fun T : ℝ ↦ (Real.log T)⁻¹ *
    ∫ ε in Set.Ioc T⁻¹ 1, L.tubeVolume ε / ε ^ (1 - L.minkowskiDim) / ε) Filter.atTop (nhds M)

theorem hasAvgMinkowskiContent_def (L : BallFamily p) (M : ℝ) :
    L.HasAvgMinkowskiContent M = Filter.Tendsto (fun T : ℝ ↦ (Real.log T)⁻¹ *
      ∫ ε in Set.Ioc T⁻¹ 1, L.tubeVolume ε / ε ^ (1 - L.minkowskiDim) / ε)
      Filter.atTop (nhds M) := rfl

@[simp, grind =] theorem hasAvgMinkowskiContent_iff {L : BallFamily p} {M : ℝ} :
    L.HasAvgMinkowskiContent M ↔ Filter.Tendsto (fun T : ℝ ↦ (Real.log T)⁻¹ *
      ∫ ε in Set.Ioc T⁻¹ 1, L.tubeVolume ε / ε ^ (1 - L.minkowskiDim) / ε)
      Filter.atTop (nhds M) := Iff.rfl

end HaarAndDimension

end BallFamily

end Papers.arxiv_2012_11535
