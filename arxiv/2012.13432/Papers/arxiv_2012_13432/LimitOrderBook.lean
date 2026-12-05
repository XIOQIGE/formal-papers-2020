module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitra C. Antonopoulou, Marina Bitsaki, and Georgia Karali, "The multi-dimensional Stochastic
Stefan Financial Model for a portfolio of assets", arXiv:2012.13432 (v1),
https://arxiv.org/abs/2012.13432v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Limit Order Book Spreads, Spherical Solid-Phase Estimators, and Liquidity Coefficients

Formalization of the limit order book (LOB) financial microstructure, instantaneous and historical
logarithmic solid-phase estimators, well-separated balls conditions, and single- and multi-market
liquidity coefficients from Sections 2.3, 3.1, 3.2, and 3.3 of Dimitra C. Antonopoulou, Marina
Bitsaki, and Georgia Karali, *The multi-dimensional Stochastic Stefan Financial Model for a
portfolio of assets* (`arXiv:2012.13432v1`), proved under standard Lean axioms.

## Main declarations

- **Limit order book spreads, mid-prices, and zero-trading box**:
  - `Papers.arxiv_2012_13432.midPrice`, `Papers.arxiv_2012_13432.spread`,
    `Papers.arxiv_2012_13432.midPriceVec`, `Papers.arxiv_2012_13432.spreadBox`,
    `Papers.arxiv_2012_13432.closedSpreadBox`.
  - `Papers.arxiv_2012_13432.bid_lt_midPrice`, `Papers.arxiv_2012_13432.midPrice_lt_ask`,
    `Papers.arxiv_2012_13432.spread_pos`,
    `Papers.arxiv_2012_13432.midPriceVec_mem_spreadBox`,
    `Papers.arxiv_2012_13432.closure_spreadBox_eq_closedSpreadBox`,
    `Papers.arxiv_2012_13432.volume_real_spreadBox_eq_prod_spread`.
- **Instantaneous and historical spherical solid-phase estimators in log-price coordinates**:
  - Instantaneous estimators: `Papers.arxiv_2012_13432.logMidCenter`,
    `Papers.arxiv_2012_13432.logSpread`, `Papers.arxiv_2012_13432.initialSphereRadius`,
    `Papers.arxiv_2012_13432.logSpread_pos`,
    `Papers.arxiv_2012_13432.initialSphereRadius_pos`,
    `Papers.arxiv_2012_13432.two_mul_initialSphereRadius_le_logSpread`,
    `Papers.arxiv_2012_13432.log_midPrice_sub_avg_log`,
    `Papers.arxiv_2012_13432.log_midPrice_sub_avg_log_pos`.
  - Well-separated balls condition:
    `Papers.arxiv_2012_13432.disjoint_closedBall_of_add_lt_dist`,
    `Papers.arxiv_2012_13432.disjoint_sphere_of_add_lt_dist`,
    `Papers.arxiv_2012_13432.disjoint_initialSphere_closedBall_of_add_lt_dist`.
  - Historical `m`-period estimators: `Papers.arxiv_2012_13432.avgMidPrice`,
    `Papers.arxiv_2012_13432.avgLogCenter`, `Papers.arxiv_2012_13432.avgLogSpread`,
    `Papers.arxiv_2012_13432.avgLogSpread_eq_log_sum_sub_log_sum`,
    `Papers.arxiv_2012_13432.avgInitialSphereRadius`,
    `Papers.arxiv_2012_13432.avgInitialSphereRadius_pos`.
- **Single-market and multi-market liquidity coefficients**:
  - `Papers.arxiv_2012_13432.totalOrderVolume`, `Papers.arxiv_2012_13432.avgSpread`,
    `Papers.arxiv_2012_13432.assetLiquidity`,
    `Papers.arxiv_2012_13432.linearLiquidityCoeff`,
    `Papers.arxiv_2012_13432.linearLiquidityCoeff_eq_sum_sq_div`,
    `Papers.arxiv_2012_13432.logLiquidityCoeff`,
    `Papers.arxiv_2012_13432.multiMarketLiquidity`.
  - Positivity and volume-scaling laws:
    `Papers.arxiv_2012_13432.linearLiquidityCoeff_pos`,
    `Papers.arxiv_2012_13432.logLiquidityCoeff_pos`,
    `Papers.arxiv_2012_13432.multiMarketLiquidity_pos`,
    `Papers.arxiv_2012_13432.linearLiquidityCoeff_smul`,
    `Papers.arxiv_2012_13432.logLiquidityCoeff_smul`.

## Source correspondence

- Section 2.3: `disjoint_closedBall_of_add_lt_dist`,
  `disjoint_sphere_of_add_lt_dist`, `disjoint_initialSphere_closedBall_of_add_lt_dist`.
- Section 3.1: `midPrice`, `spread`, `midPriceVec`,
  `spreadBox`, `closedSpreadBox`, `closure_spreadBox_eq_closedSpreadBox`,
  `volume_real_spreadBox_eq_prod_spread`, `volume_real_closedSpreadBox_eq_prod_spread`.
- Section 3.2: `logMidCenter`, `logSpread`,
  `initialSphereRadius`, `avgMidPrice`, `avgLogCenter`, `avgLogSpread`,
  `avgLogSpread_eq_log_sum_sub_log_sum`, `avgInitialSphereRadius`.
- Section 3.3 (, , , ,
  , multi-market average): `totalOrderVolume`, `avgSpread`, `assetLiquidity`,
  `linearLiquidityCoeff`, `linearLiquidityCoeff_eq_sum_sq_div`, `logLiquidityCoeff`,
  `multiMarketLiquidity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_13432

/-! ### Limit Order Book Spreads, Mid-Prices, and Rectangular Zero-Trading Box -/

section SpreadAndBox

/-- The mid-price `(ask + bid) / 2` of an asset with best ask price `ask` and best bid price
`bid`. -/
noncomputable def midPrice (ask bid : ℝ) : ℝ := (ask + bid) / 2

theorem midPrice_def (ask bid : ℝ) : midPrice ask bid = (ask + bid) / 2 := by rfl

@[simp, grind =]
theorem midPrice_self (p : ℝ) : midPrice p p = p := by
  rw [midPrice_def]; ring

/-- Symmetry of the arithmetic mid-price in its ask and bid arguments. -/
theorem midPrice_comm (ask bid : ℝ) : midPrice ask bid = midPrice bid ask := by
  rw [midPrice_def, midPrice_def]; ring

/-- The bid-ask spread `ask - bid` of an asset order book. -/
noncomputable def spread (ask bid : ℝ) : ℝ := ask - bid

theorem spread_def (ask bid : ℝ) : spread ask bid = ask - bid := by rfl

@[simp, grind =]
theorem spread_self (p : ℝ) : spread p p = 0 := sub_self p

@[simp, grind =]
theorem spread_pos_iff {ask bid : ℝ} : 0 < spread ask bid ↔ bid < ask := sub_pos

/-- Whenever the best bid is strictly below the best ask, the bid-ask spread is strictly
positive. -/
theorem spread_pos {ask bid : ℝ} (h : bid < ask) : 0 < spread ask bid := sub_pos.mpr h

/-- Whenever the best bid does not exceed the best ask, the bid-ask spread is nonnegative. -/
theorem spread_nonneg {ask bid : ℝ} (h : bid ≤ ask) : 0 ≤ spread ask bid := sub_nonneg.mpr h

@[simp, grind =]
theorem midPrice_sub_half_spread (ask bid : ℝ) : midPrice ask bid - spread ask bid / 2 = bid := by
  rw [midPrice_def, spread_def]; ring

@[simp, grind =]
theorem midPrice_add_half_spread (ask bid : ℝ) : midPrice ask bid + spread ask bid / 2 = ask := by
  rw [midPrice_def, spread_def]; ring

/-- The mid-price strictly exceeds the bid price whenever `bid < ask`. -/
theorem bid_lt_midPrice {ask bid : ℝ} (h : bid < ask) : bid < midPrice ask bid := by
  rw [midPrice_def]; linarith

/-- The mid-price is strictly below the ask price whenever `bid < ask`. -/
theorem midPrice_lt_ask {ask bid : ℝ} (h : bid < ask) : midPrice ask bid < ask := by
  rw [midPrice_def]; linarith

/-- The mid-price is at least the bid price whenever `bid ≤ ask`. -/
theorem bid_le_midPrice {ask bid : ℝ} (h : bid ≤ ask) : bid ≤ midPrice ask bid := by
  rw [midPrice_def]; linarith

/-- The mid-price is at most the ask price whenever `bid ≤ ask`. -/
theorem midPrice_le_ask {ask bid : ℝ} (h : bid ≤ ask) : midPrice ask bid ≤ ask := by
  rw [midPrice_def]; linarith

/-- The vector of coordinatewise mid-prices for an `n`-asset portfolio. -/
noncomputable def midPriceVec {n : ℕ} (ask bid : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ midPrice (ask i) (bid i)

theorem midPriceVec_def {n : ℕ} (ask bid : Fin n → ℝ) :
    midPriceVec ask bid = fun i ↦ midPrice (ask i) (bid i) := by rfl

@[simp, grind =]
theorem midPriceVec_apply {n : ℕ} (ask bid : Fin n → ℝ) (i : Fin n) :
    midPriceVec ask bid i = midPrice (ask i) (bid i) := by rfl

/-- The open rectangular zero-trading domain `∏ᵢ (Bᵢ, Aᵢ)` in price coordinates. -/
def spreadBox {n : ℕ} (ask bid : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i ↦ Set.Ioo (bid i) (ask i)

theorem spreadBox_def {n : ℕ} (ask bid : Fin n → ℝ) :
    spreadBox ask bid = Set.univ.pi fun i ↦ Set.Ioo (bid i) (ask i) := by rfl

@[simp, grind =]
theorem mem_spreadBox {n : ℕ} {ask bid p : Fin n → ℝ} :
    p ∈ spreadBox ask bid ↔ ∀ i, bid i < p i ∧ p i < ask i := by
  simp [spreadBox_def]

/-- The open zero-trading rectangular box is open in `Fin n → ℝ`. -/
theorem isOpen_spreadBox {n : ℕ} (ask bid : Fin n → ℝ) : IsOpen (spreadBox ask bid) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

/-- The closed rectangular zero-trading domain `∏ᵢ [Bᵢ, Aᵢ]` in price coordinates, including the
limit-price boundary where optimal limit orders reside. -/
def closedSpreadBox {n : ℕ} (ask bid : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i ↦ Set.Icc (bid i) (ask i)

theorem closedSpreadBox_def {n : ℕ} (ask bid : Fin n → ℝ) :
    closedSpreadBox ask bid = Set.univ.pi fun i ↦ Set.Icc (bid i) (ask i) := by rfl

@[simp, grind =]
theorem mem_closedSpreadBox {n : ℕ} {ask bid p : Fin n → ℝ} :
    p ∈ closedSpreadBox ask bid ↔ ∀ i, bid i ≤ p i ∧ p i ≤ ask i := by
  simp only [closedSpreadBox_def, Set.mem_univ_pi, Set.mem_Icc]

/-- The closed zero-trading rectangular box is closed in `Fin n → ℝ`. -/
theorem isClosed_closedSpreadBox {n : ℕ} (ask bid : Fin n → ℝ) :
    IsClosed (closedSpreadBox ask bid) :=
  isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- The closed zero-trading rectangular box is compact in `Fin n → ℝ`. -/
theorem isCompact_closedSpreadBox {n : ℕ} (ask bid : Fin n → ℝ) :
    IsCompact (closedSpreadBox ask bid) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every price vector in the open zero-trading box belongs to the closed zero-trading box. -/
theorem spreadBox_subset_closedSpreadBox {n : ℕ} (ask bid : Fin n → ℝ) :
    spreadBox ask bid ⊆ closedSpreadBox ask bid :=
  Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self

/-- When every asset has a strictly positive spread (`bid i < ask i`), the portfolio mid-price
vector lies strictly inside the open zero-trading box. -/
theorem midPriceVec_mem_spreadBox {n : ℕ} {ask bid : Fin n → ℝ} (h : ∀ i, bid i < ask i) :
    midPriceVec ask bid ∈ spreadBox ask bid :=
  mem_spreadBox.mpr fun i ↦ ⟨bid_lt_midPrice (h i), midPrice_lt_ask (h i)⟩

/-- When `bid i ≤ ask i` for all assets, the portfolio mid-price vector lies in the closed
zero-trading box. -/
theorem midPriceVec_mem_closedSpreadBox {n : ℕ} {ask bid : Fin n → ℝ} (h : ∀ i, bid i ≤ ask i) :
    midPriceVec ask bid ∈ closedSpreadBox ask bid :=
  mem_closedSpreadBox.mpr fun i ↦ ⟨bid_le_midPrice (h i), midPrice_le_ask (h i)⟩

/-- When every asset has a strictly positive spread (`bid i < ask i`), the topological closure of
the open zero-trading box `spreadBox ask bid` is `closedSpreadBox ask bid`. -/
theorem closure_spreadBox_eq_closedSpreadBox {n : ℕ} {ask bid : Fin n → ℝ}
    (h : ∀ i, bid i < ask i) : closure (spreadBox ask bid) = closedSpreadBox ask bid := by
  rw [spreadBox_def, closedSpreadBox_def, closure_pi_set]
  exact Set.pi_congr rfl fun i _ ↦ closure_Ioo (h i).ne

/-- When `bid i ≤ ask i` for every asset, the real Lebesgue volume of the open zero-trading box
equals the product of the individual asset spreads. -/
theorem volume_real_spreadBox_eq_prod_spread {n : ℕ} {ask bid : Fin n → ℝ}
    (h : ∀ i, bid i ≤ ask i) :
    MeasureTheory.volume.real (spreadBox ask bid) = ∏ i, spread (ask i) (bid i) := by
  rw [MeasureTheory.Measure.real_def, spreadBox_def, Real.volume_pi_Ioo_toReal h]
  simp only [spread_def]

/-- When `bid i ≤ ask i` for every asset, the real Lebesgue volume of the closed zero-trading box
equals the product of the individual asset spreads. -/
theorem volume_real_closedSpreadBox_eq_prod_spread {n : ℕ} {ask bid : Fin n → ℝ}
    (h : ∀ i, bid i ≤ ask i) :
    MeasureTheory.volume.real (closedSpreadBox ask bid) = ∏ i, spread (ask i) (bid i) := by
  rw [MeasureTheory.Measure.real_def, closedSpreadBox_def, Set.pi_univ_Icc,
    Real.volume_Icc_pi_toReal h]
  simp only [spread_def]

end SpreadAndBox

/-! ### Instantaneous and Historical Spherical Solid-Phase Estimators in Log-Price Coordinates -/

section LogSphericalEstimators

/-- The Euclidean center `x_c = (ln p̄₁, …, ln p̄ₙ)` of the instantaneous spherical solid phase in
logarithmic price coordinates. -/
noncomputable def logMidCenter {n : ℕ} (ask bid : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ Real.log (midPrice (ask i) (bid i)))

theorem logMidCenter_def {n : ℕ} (ask bid : Fin n → ℝ) :
    logMidCenter ask bid = WithLp.toLp 2 (fun i ↦ Real.log (midPrice (ask i) (bid i))) := by rfl

@[simp, grind =]
theorem logMidCenter_apply {n : ℕ} (ask bid : Fin n → ℝ) (i : Fin n) :
    logMidCenter ask bid i = Real.log (midPrice (ask i) (bid i)) := by rfl

/-- The logarithmic bid-ask spread `ln(ask) - ln(bid)` of an asset. -/
noncomputable def logSpread (ask bid : ℝ) : ℝ := Real.log ask - Real.log bid

theorem logSpread_def (ask bid : ℝ) : logSpread ask bid = Real.log ask - Real.log bid := by rfl

@[simp, grind =]
theorem logSpread_self (p : ℝ) : logSpread p p = 0 := sub_self _

/-- For positive prices, `logSpread ask bid` equals `ln(ask / bid)`. -/
theorem logSpread_eq_log_div {ask bid : ℝ} (hask : 0 < ask) (hbid : 0 < bid) :
    logSpread ask bid = Real.log (ask / bid) := by
  rw [logSpread_def, Real.log_div hask.ne' hbid.ne']

/-- For positive bid price strictly below the ask price, the logarithmic spread is strictly
positive. -/
theorem logSpread_pos {ask bid : ℝ} (hbid : 0 < bid) (hlt : bid < ask) :
    0 < logSpread ask bid :=
  sub_pos.mpr (Real.log_lt_log hbid hlt)

/-- For positive bid price at most the ask price, the logarithmic spread is nonnegative. -/
theorem logSpread_nonneg {ask bid : ℝ} (hbid : 0 < bid) (hle : bid ≤ ask) :
    0 ≤ logSpread ask bid :=
  sub_nonneg.mpr ((Real.log_le_log_iff hbid (hbid.trans_le hle)).mpr hle)

/-- The initial spherical solid-phase radius `R(0) = minᵢ (lsprᵢ / 2)` across `n` assets (`n ≠ 0`)
in logarithmic price coordinates. -/
noncomputable def initialSphereRadius {n : ℕ} [NeZero n] (ask bid : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ logSpread (ask i) (bid i) / 2

theorem initialSphereRadius_def {n : ℕ} [NeZero n] (ask bid : Fin n → ℝ) :
    initialSphereRadius ask bid =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ logSpread (ask i) (bid i) / 2 := by rfl

@[simp, grind =]
theorem initialSphereRadius_self {n : ℕ} [NeZero n] (p : Fin n → ℝ) :
    initialSphereRadius p p = 0 := by
  simp [initialSphereRadius_def]

/-- The initial spherical radius never exceeds half the logarithmic spread of any asset. -/
theorem initialSphereRadius_le_half_logSpread {n : ℕ} [NeZero n] (ask bid : Fin n → ℝ)
    (i : Fin n) : initialSphereRadius ask bid ≤ logSpread (ask i) (bid i) / 2 :=
  Finset.inf'_le (fun j ↦ logSpread (ask j) (bid j) / 2) (Finset.mem_univ i)

/-- The diameter `2 * initialSphereRadius ask bid` of the initial spherical solid phase is bounded
above by every asset's logarithmic spread. -/
theorem two_mul_initialSphereRadius_le_logSpread {n : ℕ} [NeZero n] (ask bid : Fin n → ℝ)
    (i : Fin n) : 2 * initialSphereRadius ask bid ≤ logSpread (ask i) (bid i) := by
  linarith [initialSphereRadius_le_half_logSpread ask bid i]

/-- At least one asset in a nonempty portfolio attains the minimum half-logarithmic spread defining
`initialSphereRadius`. -/
theorem exists_eq_initialSphereRadius {n : ℕ} [NeZero n] (ask bid : Fin n → ℝ) :
    ∃ i, logSpread (ask i) (bid i) / 2 = initialSphereRadius ask bid := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty fun j ↦ logSpread (ask j) (bid j) / 2
  exact ⟨i, hi.symm⟩

/-- When every asset has a positive bid price strictly below its ask price, the initial spherical
solid-phase radius is strictly positive. -/
theorem initialSphereRadius_pos {n : ℕ} [NeZero n] {ask bid : Fin n → ℝ}
    (h : ∀ i, 0 < bid i ∧ bid i < ask i) : 0 < initialSphereRadius ask bid := by
  rw [initialSphereRadius_def, Finset.lt_inf'_iff]
  exact fun i _ ↦ half_pos (logSpread_pos (h i).1 (h i).2)

/-- When every asset has a positive bid price not exceeding its ask price, the initial spherical
solid-phase radius is nonnegative. -/
theorem initialSphereRadius_nonneg {n : ℕ} [NeZero n] {ask bid : Fin n → ℝ}
    (h : ∀ i, 0 < bid i ∧ bid i ≤ ask i) : 0 ≤ initialSphereRadius ask bid := by
  rw [initialSphereRadius_def, Finset.le_inf'_iff]
  exact fun i _ ↦ div_nonneg (logSpread_nonneg (h i).1 (h i).2) zero_le_two

/-- Exact arithmetic-geometric mean shift between the logarithm of the arithmetic mid-price
`ln((ask + bid) / 2)` and the midpoint `(ln ask + ln bid) / 2` of the logarithmic interval
`[ln bid, ln ask]`. -/
theorem log_midPrice_sub_avg_log {ask bid : ℝ} (hbid : 0 < bid) (hask : 0 < ask) :
    Real.log (midPrice ask bid) - (Real.log ask + Real.log bid) / 2 =
      Real.log (midPrice ask bid / Real.sqrt (ask * bid)) := by
  have hmid : 0 < midPrice ask bid := by rw [midPrice_def]; linarith
  have hprod : 0 < ask * bid := mul_pos hask hbid
  have hsqrt : 0 < Real.sqrt (ask * bid) := Real.sqrt_pos_of_pos hprod
  rw [Real.log_div hmid.ne' hsqrt.ne', Real.log_sqrt hprod.le, Real.log_mul hask.ne' hbid.ne']

/-- When `0 < bid` and `bid < ask`, the logarithm of the arithmetic mid-price lies strictly above
the midpoint `(ln ask + ln bid) / 2` of `[ln bid, ln ask]`. -/
theorem log_midPrice_sub_avg_log_pos {ask bid : ℝ} (hbid : 0 < bid) (hlt : bid < ask) :
    0 < Real.log (midPrice ask bid) - (Real.log ask + Real.log bid) / 2 := by
  have hask : 0 < ask := hbid.trans hlt
  rw [log_midPrice_sub_avg_log hbid hask]
  have hsqrt_pos : 0 < Real.sqrt (ask * bid) := Real.sqrt_pos_of_pos (mul_pos hask hbid)
  have hmid_pos : 0 < midPrice ask bid := by rw [midPrice_def]; linarith
  have hsq : ask * bid < midPrice ask bid ^ 2 := by
    rw [midPrice_def]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hlt)]
  exact Real.log_pos ((one_lt_div hsqrt_pos).mpr ((Real.sqrt_lt' hmid_pos).mpr hsq))

/-- Strict inequality `(ln ask + ln bid) / 2 < ln(midPrice ask bid)` for `0 < bid < ask`. -/
theorem avg_log_lt_log_midPrice {ask bid : ℝ} (hbid : 0 < bid) (hlt : bid < ask) :
    (Real.log ask + Real.log bid) / 2 < Real.log (midPrice ask bid) :=
  sub_pos.mp (log_midPrice_sub_avg_log_pos hbid hlt)

/-- Because `ln(midPrice) > (ln ask + ln bid) / 2` and `R(0) ≤ (ln askᵢ - ln bidᵢ) / 2`, the lower
coordinate `x_{c,i} - R(0)` of the initial spherical ball lies strictly above `ln(bidᵢ)`. -/
theorem log_bid_lt_logMidCenter_sub_initialSphereRadius {n : ℕ} [NeZero n]
    {ask bid : Fin n → ℝ} (h : ∀ i, 0 < bid i ∧ bid i < ask i) (i : Fin n) :
    Real.log (bid i) < logMidCenter ask bid i - initialSphereRadius ask bid := by
  have hmid := avg_log_lt_log_midPrice (h i).1 (h i).2
  have hrad := initialSphereRadius_le_half_logSpread ask bid i
  rw [logMidCenter_apply]; rw [logSpread_def] at hrad; linarith

/-- Well-separated closed balls condition: in any pseudo-metric space, whenever the distance
between two centers strictly exceeds the sum of the radii, the corresponding closed balls are
disjoint. -/
theorem disjoint_closedBall_of_add_lt_dist {X : Type*} [PseudoMetricSpace X] {xc₁ xc₂ : X}
    {R₁ R₂ : ℝ} (h : R₁ + R₂ < dist xc₁ xc₂) :
    Disjoint (Metric.closedBall xc₁ R₁) (Metric.closedBall xc₂ R₂) :=
  Metric.closedBall_disjoint_closedBall h

/-- Well-separated spheres condition: in any pseudo-metric space, whenever the distance between two
centers strictly exceeds the sum of the radii, the corresponding spheres are disjoint. -/
theorem disjoint_sphere_of_add_lt_dist {X : Type*} [PseudoMetricSpace X] {xc₁ xc₂ : X}
    {R₁ R₂ : ℝ} (h : R₁ + R₂ < dist xc₁ xc₂) :
    Disjoint (Metric.sphere xc₁ R₁) (Metric.sphere xc₂ R₂) :=
  (disjoint_closedBall_of_add_lt_dist h).mono
    Metric.sphere_subset_closedBall Metric.sphere_subset_closedBall

/-- Specialization of the well-separated balls condition to two market limit order books: when the
Euclidean distance between their logarithmic mid-price centers strictly exceeds the sum of their
initial spherical radii, their initial solid-phase balls in `EuclideanSpace ℝ (Fin n)` are
disjoint. -/
theorem disjoint_initialSphere_closedBall_of_add_lt_dist {n : ℕ} [NeZero n]
    {ask₁ bid₁ ask₂ bid₂ : Fin n → ℝ}
    (h : initialSphereRadius ask₁ bid₁ + initialSphereRadius ask₂ bid₂ <
      dist (logMidCenter ask₁ bid₁) (logMidCenter ask₂ bid₂)) :
    Disjoint
      (Metric.closedBall (logMidCenter ask₁ bid₁) (initialSphereRadius ask₁ bid₁))
      (Metric.closedBall (logMidCenter ask₂ bid₂) (initialSphereRadius ask₂ bid₂)) :=
  disjoint_closedBall_of_add_lt_dist h

/-- Historical `m`-period average mid-price vector `p̄_a` with coordinates
`∑ⱼ (Aᵢ(tⱼ) + Bᵢ(tⱼ)) / (2m)`. -/
noncomputable def avgMidPrice {n m : ℕ} (ask bid : Fin n → Fin m → ℝ) : Fin n → ℝ :=
  fun i ↦ ∑ j, (ask i j + bid i j) / (2 * (m : ℝ))

theorem avgMidPrice_def {n m : ℕ} (ask bid : Fin n → Fin m → ℝ) :
    avgMidPrice ask bid = fun i ↦ ∑ j, (ask i j + bid i j) / (2 * (m : ℝ)) := by rfl

@[simp, grind =]
theorem avgMidPrice_apply {n m : ℕ} (ask bid : Fin n → Fin m → ℝ) (i : Fin n) :
    avgMidPrice ask bid i = ∑ j, (ask i j + bid i j) / (2 * (m : ℝ)) := by rfl

/-- The historical average mid-price equals the sample mean of the single-quote mid-prices across
the `m` observation times. -/
theorem avgMidPrice_eq_sum_midPrice_div {n m : ℕ} (ask bid : Fin n → Fin m → ℝ) (i : Fin n) :
    avgMidPrice ask bid i = (∑ j, midPrice (ask i j) (bid i j)) / (m : ℝ) := by
  rw [avgMidPrice_apply, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [midPrice_def, div_div]

/-- The historical average mid-price equals `((∑ⱼ Aᵢ(tⱼ)) + (∑ⱼ Bᵢ(tⱼ))) / (2m)`. -/
theorem avgMidPrice_eq_add_sum_div {n m : ℕ} (ask bid : Fin n → Fin m → ℝ) (i : Fin n) :
    avgMidPrice ask bid i = ((∑ j, ask i j) + (∑ j, bid i j)) / (2 * (m : ℝ)) := by
  rw [avgMidPrice_apply, ← Finset.sum_div, Finset.sum_add_distrib]

/-- When `[NeZero m]` and all historical bid and ask prices of asset `i` are positive, its
historical average mid-price is strictly positive. -/
theorem avgMidPrice_pos {n m : ℕ} [NeZero m] {ask bid : Fin n → Fin m → ℝ} {i : Fin n}
    (hbid : ∀ j, 0 < bid i j) (hask : ∀ j, 0 < ask i j) : 0 < avgMidPrice ask bid i := by
  rw [avgMidPrice_apply]
  refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  exact div_pos (add_pos (hask j) (hbid j)) (by positivity)

/-- The Euclidean center `x_c = (ln p̄_{a,1}, …, ln p̄_{a,n})` of the historical `m`-period
spherical solid phase in logarithmic price coordinates. -/
noncomputable def avgLogCenter {n m : ℕ} (ask bid : Fin n → Fin m → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ Real.log (avgMidPrice ask bid i))

theorem avgLogCenter_def {n m : ℕ} (ask bid : Fin n → Fin m → ℝ) :
    avgLogCenter ask bid = WithLp.toLp 2 (fun i ↦ Real.log (avgMidPrice ask bid i)) := by rfl

@[simp, grind =]
theorem avgLogCenter_apply {n m : ℕ} (ask bid : Fin n → Fin m → ℝ) (i : Fin n) :
    avgLogCenter ask bid i = Real.log (avgMidPrice ask bid i) := by rfl

/-- Historical `m`-period averaged logarithmic spread
`lspraᵢ = ln((∑ⱼ Aᵢ(tⱼ)) / m) - ln((∑ⱼ Bᵢ(tⱼ)) / m)` for asset `i`. -/
noncomputable def avgLogSpread {n m : ℕ} (ask bid : Fin n → Fin m → ℝ) (i : Fin n) : ℝ :=
  Real.log ((∑ j, ask i j) / (m : ℝ)) - Real.log ((∑ j, bid i j) / (m : ℝ))

theorem avgLogSpread_def {n m : ℕ} (ask bid : Fin n → Fin m → ℝ) (i : Fin n) :
    avgLogSpread ask bid i =
      Real.log ((∑ j, ask i j) / (m : ℝ)) - Real.log ((∑ j, bid i j) / (m : ℝ)) := by rfl

@[simp, grind =]
theorem avgLogSpread_self {n m : ℕ} (p : Fin n → Fin m → ℝ) (i : Fin n) :
    avgLogSpread p p i = 0 := sub_self _

/-- Cancellation of the sample-size factor `m` in the historical averaged logarithmic spread:
when `m ≠ 0` and both total ask and total bid sums are positive,
`avgLogSpread ask bid i = ln(∑ⱼ Aᵢ(tⱼ)) - ln(∑ⱼ Bᵢ(tⱼ))`. -/
theorem avgLogSpread_eq_log_sum_sub_log_sum {n m : ℕ} [NeZero m]
    {ask bid : Fin n → Fin m → ℝ} {i : Fin n}
    (hask : 0 < ∑ j, ask i j) (hbid : 0 < ∑ j, bid i j) :
    avgLogSpread ask bid i = Real.log (∑ j, ask i j) - Real.log (∑ j, bid i j) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [avgLogSpread_def, Real.log_div hask.ne' hm, Real.log_div hbid.ne' hm]; ring

/-- Ratio form `avgLogSpread ask bid i = ln((∑ⱼ Aᵢ(tⱼ)) / (∑ⱼ Bᵢ(tⱼ)))` for `m ≠ 0` and positive
quote sums. -/
theorem avgLogSpread_eq_log_div {n m : ℕ} [NeZero m]
    {ask bid : Fin n → Fin m → ℝ} {i : Fin n}
    (hask : 0 < ∑ j, ask i j) (hbid : 0 < ∑ j, bid i j) :
    avgLogSpread ask bid i = Real.log ((∑ j, ask i j) / (∑ j, bid i j)) := by
  rw [avgLogSpread_eq_log_sum_sub_log_sum hask hbid, Real.log_div hask.ne' hbid.ne']

/-- When `m ≠ 0` and every quote of asset `i` satisfies `0 < bid i j` and `bid i j < ask i j`, the
historical averaged logarithmic spread is strictly positive. -/
theorem avgLogSpread_pos {n m : ℕ} [NeZero m] {ask bid : Fin n → Fin m → ℝ} {i : Fin n}
    (hbid : ∀ j, 0 < bid i j) (hlt : ∀ j, bid i j < ask i j) : 0 < avgLogSpread ask bid i := by
  have hsum_bid : 0 < ∑ j, bid i j := Finset.sum_pos (fun j _ ↦ hbid j) Finset.univ_nonempty
  have hsum_lt : ∑ j, bid i j < ∑ j, ask i j :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hlt j
  rw [avgLogSpread_eq_log_sum_sub_log_sum (hsum_bid.trans hsum_lt) hsum_bid]
  exact sub_pos.mpr (Real.log_lt_log hsum_bid hsum_lt)

/-- Historical `m`-period initial spherical solid-phase radius `R(0) = minᵢ (lspraᵢ / 2)` across
`n` assets (`n ≠ 0`). -/
noncomputable def avgInitialSphereRadius {n m : ℕ} [NeZero n] (ask bid : Fin n → Fin m → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ avgLogSpread ask bid i / 2

theorem avgInitialSphereRadius_def {n m : ℕ} [NeZero n] (ask bid : Fin n → Fin m → ℝ) :
    avgInitialSphereRadius ask bid =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ avgLogSpread ask bid i / 2 := by rfl

@[simp, grind =]
theorem avgInitialSphereRadius_self {n m : ℕ} [NeZero n] (p : Fin n → Fin m → ℝ) :
    avgInitialSphereRadius p p = 0 := by
  simp [avgInitialSphereRadius_def]

/-- The historical initial spherical radius is bounded above by half the averaged logarithmic
spread of each asset. -/
theorem avgInitialSphereRadius_le_half_avgLogSpread {n m : ℕ} [NeZero n]
    (ask bid : Fin n → Fin m → ℝ) (i : Fin n) :
    avgInitialSphereRadius ask bid ≤ avgLogSpread ask bid i / 2 :=
  Finset.inf'_le (fun k ↦ avgLogSpread ask bid k / 2) (Finset.mem_univ i)

/-- Twice the historical initial spherical radius never exceeds the averaged logarithmic spread of
any asset. -/
theorem two_mul_avgInitialSphereRadius_le_avgLogSpread {n m : ℕ} [NeZero n]
    (ask bid : Fin n → Fin m → ℝ) (i : Fin n) :
    2 * avgInitialSphereRadius ask bid ≤ avgLogSpread ask bid i := by
  linarith [avgInitialSphereRadius_le_half_avgLogSpread ask bid i]

/-- At least one asset attains the minimum half averaged logarithmic spread defining
`avgInitialSphereRadius`. -/
theorem exists_eq_avgInitialSphereRadius {n m : ℕ} [NeZero n] (ask bid : Fin n → Fin m → ℝ) :
    ∃ i, avgLogSpread ask bid i / 2 = avgInitialSphereRadius ask bid := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty fun k ↦ avgLogSpread ask bid k / 2
  exact ⟨i, hi.symm⟩

/-- When `n ≠ 0`, `m ≠ 0`, and every historical quote satisfies `0 < bid i j < ask i j`, the
historical initial spherical solid-phase radius is strictly positive. -/
theorem avgInitialSphereRadius_pos {n m : ℕ} [NeZero n] [NeZero m]
    {ask bid : Fin n → Fin m → ℝ} (h : ∀ i j, 0 < bid i j ∧ bid i j < ask i j) :
    0 < avgInitialSphereRadius ask bid := by
  rw [avgInitialSphereRadius_def, Finset.lt_inf'_iff]
  exact fun i _ ↦ half_pos (avgLogSpread_pos (fun j ↦ (h i j).1) (fun j ↦ (h i j).2))

end LogSphericalEstimators

/-! ### Single-Market and Multi-Market Liquidity Coefficients -/

section LiquidityCoefficients

/-- Total executed order volume `w_tot = ∑ᵢ wᵢ` across all `n` assets in the portfolio. -/
noncomputable def totalOrderVolume {n : ℕ} (w : Fin n → ℝ) : ℝ := ∑ i, w i

theorem totalOrderVolume_def {n : ℕ} (w : Fin n → ℝ) : totalOrderVolume w = ∑ i, w i := by rfl

@[simp, grind =]
theorem totalOrderVolume_zero {n : ℕ} : totalOrderVolume (0 : Fin n → ℝ) = 0 := by
  simp [totalOrderVolume_def]

@[simp, grind =]
theorem totalOrderVolume_smul {n : ℕ} (c : ℝ) (w : Fin n → ℝ) :
    totalOrderVolume (c • w) = c * totalOrderVolume w := by
  simp [totalOrderVolume_def, Finset.mul_sum]

/-- If all asset order volumes are nonnegative and at least one is strictly positive, the total
executed order volume is strictly positive. -/
theorem totalOrderVolume_pos {n : ℕ} {w : Fin n → ℝ} (hnonneg : ∀ i, 0 ≤ w i)
    (hexists : ∃ i, 0 < w i) : 0 < totalOrderVolume w := by
  obtain ⟨i₀, hi₀⟩ := hexists
  rw [totalOrderVolume_def]
  exact Finset.sum_pos' (fun i _ ↦ hnonneg i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

/-- In a nonempty portfolio where every asset has positive executed order volume, the total order
volume is strictly positive. -/
theorem totalOrderVolume_pos_of_forall_pos {n : ℕ} [NeZero n] {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) : 0 < totalOrderVolume w := by
  rw [totalOrderVolume_def]
  exact Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty

/-- Historical `m`-period arithmetic average spread `s̄prᵢ = ∑ⱼ (Aᵢ(tⱼ) - Bᵢ(tⱼ)) / m` for asset
`i`. -/
noncomputable def avgSpread {n m : ℕ} (ask bid : Fin n → Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ j, (ask i j - bid i j) / (m : ℝ)

theorem avgSpread_def {n m : ℕ} (ask bid : Fin n → Fin m → ℝ) (i : Fin n) :
    avgSpread ask bid i = ∑ j, (ask i j - bid i j) / (m : ℝ) := by rfl

@[simp, grind =]
theorem avgSpread_self {n m : ℕ} (p : Fin n → Fin m → ℝ) (i : Fin n) :
    avgSpread p p i = 0 := by
  simp [avgSpread_def]

/-- The historical average spread equals `(∑ⱼ spread (ask i j) (bid i j)) / m`. -/
theorem avgSpread_eq_sum_spread_div {n m : ℕ} (ask bid : Fin n → Fin m → ℝ) (i : Fin n) :
    avgSpread ask bid i = (∑ j, spread (ask i j) (bid i j)) / (m : ℝ) := by
  rw [avgSpread_def, Finset.sum_div]
  simp only [spread_def]

/-- The historical average spread equals `((∑ⱼ Aᵢ(tⱼ)) - (∑ⱼ Bᵢ(tⱼ))) / m`. -/
theorem avgSpread_eq_sub_sum_div {n m : ℕ} (ask bid : Fin n → Fin m → ℝ) (i : Fin n) :
    avgSpread ask bid i = ((∑ j, ask i j) - (∑ j, bid i j)) / (m : ℝ) := by
  rw [avgSpread_def, ← Finset.sum_div, Finset.sum_sub_distrib]

/-- When `m ≠ 0` and every quote of asset `i` satisfies `bid i j < ask i j`, its historical
average spread is strictly positive. -/
theorem avgSpread_pos {n m : ℕ} [NeZero m] {ask bid : Fin n → Fin m → ℝ} {i : Fin n}
    (hlt : ∀ j, bid i j < ask i j) : 0 < avgSpread ask bid i := by
  rw [avgSpread_def]
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  exact Finset.sum_pos (fun j _ ↦ div_pos (sub_pos.mpr (hlt j)) hm) Finset.univ_nonempty

/-- Single-asset liquidation measure `αᵢ = wᵢ / s̄prᵢ` in linear price coordinates. -/
noncomputable def assetLiquidity {n m : ℕ} (w : Fin n → ℝ) (ask bid : Fin n → Fin m → ℝ)
    (i : Fin n) : ℝ := w i / avgSpread ask bid i

theorem assetLiquidity_def {n m : ℕ} (w : Fin n → ℝ) (ask bid : Fin n → Fin m → ℝ) (i : Fin n) :
    assetLiquidity w ask bid i = w i / avgSpread ask bid i := by rfl

@[simp, grind =]
theorem assetLiquidity_smul {n m : ℕ} (c : ℝ) (w : Fin n → ℝ) (ask bid : Fin n → Fin m → ℝ)
    (i : Fin n) : assetLiquidity (c • w) ask bid i = c * assetLiquidity w ask bid i := by
  simp [assetLiquidity_def, mul_div_assoc]

/-- When `m ≠ 0`, `0 < w i`, and all historical spreads of asset `i` are positive, its single-asset
liquidation measure is strictly positive. -/
theorem assetLiquidity_pos {n m : ℕ} [NeZero m] {w : Fin n → ℝ} {ask bid : Fin n → Fin m → ℝ}
    {i : Fin n} (hw : 0 < w i) (hlt : ∀ j, bid i j < ask i j) :
    0 < assetLiquidity w ask bid i :=
  div_pos hw (avgSpread_pos hlt)

/-- Portfolio liquidity coefficient `α_in = ∑ᵢ αᵢ (wᵢ / w_tot)` in linear price coordinates. -/
noncomputable def linearLiquidityCoeff {n m : ℕ} (w : Fin n → ℝ)
    (ask bid : Fin n → Fin m → ℝ) : ℝ :=
  ∑ i, assetLiquidity w ask bid i * (w i / totalOrderVolume w)

theorem linearLiquidityCoeff_def {n m : ℕ} (w : Fin n → ℝ) (ask bid : Fin n → Fin m → ℝ) :
    linearLiquidityCoeff w ask bid =
      ∑ i, assetLiquidity w ask bid i * (w i / totalOrderVolume w) := by rfl

/-- Equivalent sum-of-squares representation
`α_in = ∑ᵢ wᵢ² / (avgSpread ask bid i * totalOrderVolume w)` of the linear-scale liquidity
coefficient. -/
theorem linearLiquidityCoeff_eq_sum_sq_div {n m : ℕ} (w : Fin n → ℝ)
    (ask bid : Fin n → Fin m → ℝ) :
    linearLiquidityCoeff w ask bid =
      ∑ i, w i ^ 2 / (avgSpread ask bid i * totalOrderVolume w) := by
  rw [linearLiquidityCoeff_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [assetLiquidity_def, div_mul_div_comm, sq]

/-- Homogeneity of degree `1` of the linear-scale liquidity coefficient under positive uniform
rescaling of order volumes. -/
theorem linearLiquidityCoeff_smul {n m : ℕ} {c : ℝ} (hc : 0 < c) (w : Fin n → ℝ)
    (ask bid : Fin n → Fin m → ℝ) :
    linearLiquidityCoeff (c • w) ask bid = c * linearLiquidityCoeff w ask bid := by
  have hc0 : c ≠ 0 := hc.ne'
  rw [linearLiquidityCoeff_eq_sum_sq_div, linearLiquidityCoeff_eq_sum_sq_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, totalOrderVolume_smul]
  have hrew : (c * w i) ^ 2 / (avgSpread ask bid i * (c * totalOrderVolume w)) =
      (c * (c * w i ^ 2)) / (c * (avgSpread ask bid i * totalOrderVolume w)) := by ring_nf
  rw [hrew, mul_div_mul_left _ _ hc0, mul_div_assoc]

/-- Positivity of the linear-scale portfolio liquidity coefficient when `n ≠ 0`, `m ≠ 0`, every
asset has positive executed volume, and every historical quote has `bid i j < ask i j`. -/
theorem linearLiquidityCoeff_pos {n m : ℕ} [NeZero n] [NeZero m] {w : Fin n → ℝ}
    {ask bid : Fin n → Fin m → ℝ} (hw : ∀ i, 0 < w i) (hlt : ∀ i j, bid i j < ask i j) :
    0 < linearLiquidityCoeff w ask bid := by
  have htot : 0 < totalOrderVolume w := totalOrderVolume_pos_of_forall_pos hw
  rw [linearLiquidityCoeff_eq_sum_sq_div]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  exact div_pos (sq_pos_of_pos (hw i)) (mul_pos (avgSpread_pos (hlt i)) htot)

/-- Portfolio liquidity (diffusion) coefficient
`α = ∑ᵢ wᵢ² / (avgLogSpread ask bid i * totalOrderVolume w)` in logarithmic price coordinates. -/
noncomputable def logLiquidityCoeff {n m : ℕ} (w : Fin n → ℝ)
    (ask bid : Fin n → Fin m → ℝ) : ℝ :=
  ∑ i, w i ^ 2 / (avgLogSpread ask bid i * totalOrderVolume w)

theorem logLiquidityCoeff_def {n m : ℕ} (w : Fin n → ℝ) (ask bid : Fin n → Fin m → ℝ) :
    logLiquidityCoeff w ask bid =
      ∑ i, w i ^ 2 / (avgLogSpread ask bid i * totalOrderVolume w) := by rfl

/-- Homogeneity of degree `1` of the logarithmic-scale liquidity coefficient under positive uniform
rescaling of executed order volumes:
`logLiquidityCoeff (c • w) ask bid = c * logLiquidityCoeff w ask bid`. -/
theorem logLiquidityCoeff_smul {n m : ℕ} {c : ℝ} (hc : 0 < c) (w : Fin n → ℝ)
    (ask bid : Fin n → Fin m → ℝ) :
    logLiquidityCoeff (c • w) ask bid = c * logLiquidityCoeff w ask bid := by
  have hc0 : c ≠ 0 := hc.ne'
  rw [logLiquidityCoeff_def, logLiquidityCoeff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, totalOrderVolume_smul]
  have hrew : (c * w i) ^ 2 / (avgLogSpread ask bid i * (c * totalOrderVolume w)) =
      (c * (c * w i ^ 2)) / (c * (avgLogSpread ask bid i * totalOrderVolume w)) := by ring_nf
  rw [hrew, mul_div_mul_left _ _ hc0, mul_div_assoc]

/-- Positivity of the logarithmic-scale portfolio liquidity coefficient when `n ≠ 0`, `m ≠ 0`,
every asset has positive executed volume, and every historical quote satisfies
`0 < bid i j < ask i j`. -/
theorem logLiquidityCoeff_pos {n m : ℕ} [NeZero n] [NeZero m] {w : Fin n → ℝ}
    {ask bid : Fin n → Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hquotes : ∀ i j, 0 < bid i j ∧ bid i j < ask i j) :
    0 < logLiquidityCoeff w ask bid := by
  have htot : 0 < totalOrderVolume w := totalOrderVolume_pos_of_forall_pos hw
  rw [logLiquidityCoeff_def]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have hlsp : 0 < avgLogSpread ask bid i :=
    avgLogSpread_pos (fun j ↦ (hquotes i j).1) (fun j ↦ (hquotes i j).2)
  exact div_pos (sq_pos_of_pos (hw i)) (mul_pos hlsp htot)

/-- Multi-market aggregated liquidity coefficient `(∑ₖ αₖ) / I` across `I` participating markets
trading the same `n`-asset portfolio. -/
noncomputable def multiMarketLiquidity {I : ℕ} (α : Fin I → ℝ) : ℝ := (∑ k, α k) / (I : ℝ)

theorem multiMarketLiquidity_def {I : ℕ} (α : Fin I → ℝ) :
    multiMarketLiquidity α = (∑ k, α k) / (I : ℝ) := by rfl

@[simp]
theorem multiMarketLiquidity_const {I : ℕ} [NeZero I] (c : ℝ) :
    multiMarketLiquidity (fun _ : Fin I ↦ c) = c := by
  have hI : (I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne I)
  simp [multiMarketLiquidity_def, mul_div_cancel_left₀ c hI]

@[simp, grind =]
theorem multiMarketLiquidity_smul {I : ℕ} (c : ℝ) (α : Fin I → ℝ) :
    multiMarketLiquidity (c • α) = c * multiMarketLiquidity α := by
  rw [multiMarketLiquidity_def, multiMarketLiquidity_def]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

/-- When `I ≠ 0` and every participating market has a strictly positive liquidity coefficient, the
multi-market average liquidity coefficient is strictly positive. -/
theorem multiMarketLiquidity_pos {I : ℕ} [NeZero I] {α : Fin I → ℝ} (hα : ∀ k, 0 < α k) :
    0 < multiMarketLiquidity α := by
  rw [multiMarketLiquidity_def]
  exact div_pos (Finset.sum_pos (fun k _ ↦ hα k) Finset.univ_nonempty)
    (Nat.cast_pos.mpr (NeZero.pos I))

end LiquidityCoefficients

end Papers.arxiv_2012_13432

end
