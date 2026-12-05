module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Xiang, Lei Lei, Symeon Chatzinotas,
   Björn Ottersten, Robert Schober, "Towards Power-Efficient Aerial Communications via Dynamic
   Multi-UAV Cooperation", arXiv:2001.11255 (v1), https://arxiv.org/abs/2001.11255. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Quasiconvex
public import TauCeti.Analysis.Convex.StrictConvexSpace
public import «Papers».arxiv_2001_11255.ProblemFormulation
public import «Papers».arxiv_2001_11255.QuadraticOverLinear

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Binary Approximation and Difference-of-Convex (DC) Reformulation (Section IV-A)

This module formalizes Section IV-A (`Problem Transformation`, subsections IV-A1 and IV-A2,
lines 463–541) of arXiv:2001.11255v1:

1. **Continuous binary approximation** (`binaryApprox`, eq. `(7)`):
   `Q(β, w) = 1 - exp(-β ‖w‖²)` for `β ≥ 0`, together with all three properties stated in
   Section IV-A1:
   - `Q(β, 0) = 0`, `0 ≤ Q(β, w) < 1`, and `Q(β, w) → 1` as `‖w‖ → ∞` for `β > 0`;
   - Monotonicity in `β` and pointwise convergence `Q(β, w) → 1` for `w ≠ 0` (and `0` at `w = 0`)
     as `β → ∞`;
   - Differentiability (`differentiable_binaryApprox`, `hasFDerivAt_binaryApprox`) and
     quasiconvexity (`quasiconvexOn_binaryApprox`, convexity of all sublevel sets
     `{w | Q(β, w) ≤ θ}`, and explicit closed-ball characterization for `0 ≤ θ < 1`).
2. **Algebraic and slack-variable DC reformulation** (Section IV-A2):
   - Exact algebraic reformulations `c5_iff_algebraic` and `c6_iff_algebraic` of `C5` and `C6`.
   - Slack constraints `SatisfiesC5aBar`, `SatisfiesC5bBar`, `SatisfiesC6aBar`, `SatisfiesC6bBar`,
     `SatisfiesC6cBar`, logarithmic equivalence `c6cBar_iff_neg_log`, and soundness/equivalence
     for binary-approximated `C6` (`c6Bar_implies_binaryApprox_c6`,
     `exists_c6Bar_iff_binaryApprox_sup`).
   - Convexity proofs for the convex constraints (`convexOn_pathLossRpow`,
     `convexOn_neg_logb_two_one_add`) and DC (difference-of-convex) decompositions for
     `C5aBar`, `C6aBar`, `C6cBar`, and `C8`.
3. **Discrepancy analysis and exact two-sided slack repair** (`counterexample_c5Bar_not_implies_c5`,
   `c5_iff_twoSidedSlackBar`):
   - Explicit counterexample showing that the one-sided slack relaxation `C5aBar ∧ C5bBar`
     (`τ_{l,k,t} ≥ A_{l,k}^{-1} d_{l,k,t}^{α_{l,k}}`) does not imply `C5` when `L ≥ 2, K ≥ 2`
     because negative interference numerators are attenuated by larger `τ_{l,k,t}`.
   - Exact equivalence of `C5` with the two-sided slack representation
     `τ̃_{l,k,t} ≤ A_{l,k}^{-1} d_{l,k,t}^{α_{l,k}} ≤ τ_{l,k,t}`.

## Main declarations

- `Papers.arxiv_2001_11255.binaryApprox`
- `Papers.arxiv_2001_11255.quasiconvexOn_binaryApprox`
- `Papers.arxiv_2001_11255.hasFDerivAt_binaryApprox`
- `Papers.arxiv_2001_11255.c5_iff_algebraic`
- `Papers.arxiv_2001_11255.c6_iff_algebraic`
- `Papers.arxiv_2001_11255.c6cBar_iff_neg_log`
- `Papers.arxiv_2001_11255.c6Bar_implies_binaryApprox_c6`
- `Papers.arxiv_2001_11255.exists_c6Bar_iff_binaryApprox_sup`
- `Papers.arxiv_2001_11255.convexOn_pathLossRpow`
- `Papers.arxiv_2001_11255.convexOn_neg_logb_two_one_add`
- `Papers.arxiv_2001_11255.counterexample_c5Bar_not_implies_c5`
- `Papers.arxiv_2001_11255.c5_iff_twoSidedSlackBar`

## Source correspondence

- `UAV20200130.tex`: Section IV-A (`Problem Transformation`,
  lines 463–541) and eq. `(7)`.
-/

public section

namespace Papers.arxiv_2001_11255

open scoped InnerProductSpace Matrix

/-! ### Section IV-A1: Binary Approximation `Q(β, w) = 1 - exp(-β ‖w‖²)` -/

/-- Continuous exponential approximation `Q(β, w) = 1 - exp(-β ‖w‖²)` of the binary cooperation
indicator `q_{l,k}` (eq. `(7)`). -/
noncomputable def binaryApprox {E : Type*} [SeminormedAddCommGroup E] (β : ℝ) (w : E) : ℝ :=
  1 - Real.exp (-β * ‖w‖ ^ 2)

lemma binaryApprox_def {E : Type*} [SeminormedAddCommGroup E] (β : ℝ) (w : E) :
    binaryApprox β w = 1 - Real.exp (-β * ‖w‖ ^ 2) := by
  unfold binaryApprox; rfl

/-- Property 1(a): `Q(β, 0) = 0`. -/
@[simp]
lemma binaryApprox_zero {E : Type*} [SeminormedAddCommGroup E] (β : ℝ) :
    binaryApprox β (0 : E) = 0 := by
  rw [binaryApprox_def]
  simp

/-- Property 1(b): `0 ≤ Q(β, w)` for `β ≥ 0`. -/
lemma binaryApprox_nonneg {E : Type*} [SeminormedAddCommGroup E] {β : ℝ} (hβ : 0 ≤ β) (w : E) :
    0 ≤ binaryApprox β w := by
  rw [binaryApprox_def, sub_nonneg, Real.exp_le_one_iff]
  nlinarith [sq_nonneg ‖w‖]

/-- Property 1(c): `Q(β, w) < 1` for all `β, w`. -/
lemma binaryApprox_lt_one {E : Type*} [SeminormedAddCommGroup E] (β : ℝ) (w : E) :
    binaryApprox β w < 1 := by
  rw [binaryApprox_def]
  linarith [Real.exp_pos (-β * ‖w‖ ^ 2)]

/-- Property 1(d): For fixed `β > 0`, `1 - exp(-β r²) → 1` as the norm `r = ‖w‖ → ∞`. -/
theorem tendsto_binaryApprox_norm_atTop {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (fun r : ℝ ↦ 1 - Real.exp (-β * r ^ 2)) Filter.atTop (nhds 1) := by
  have hsq : Filter.Tendsto (fun r : ℝ ↦ r ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop (by norm_num)
  have hmul : Filter.Tendsto (fun r : ℝ ↦ -β * r ^ 2) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hβ) hsq
  have hexp : Filter.Tendsto (fun r : ℝ ↦ Real.exp (-β * r ^ 2)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hmul
  simpa using tendsto_const_nhds.sub hexp

/-- Property 2(a): `β ↦ Q(β, w)` is monotone increasing. -/
lemma monotone_binaryApprox_beta {E : Type*} [SeminormedAddCommGroup E] (w : E) :
    Monotone (fun β : ℝ ↦ binaryApprox β w) := by
  intro β₁ β₂ hβ
  dsimp only
  rw [binaryApprox_def, binaryApprox_def]
  gcongr

/-- Property 2(b): For any nonzero vector `w ≠ 0`, `Q(β, w) → 1` as `β → ∞`. -/
theorem tendsto_binaryApprox_beta_atTop_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    {w : E} (hw : w ≠ 0) :
    Filter.Tendsto (fun β : ℝ ↦ binaryApprox β w) Filter.atTop (nhds 1) := by
  have hnorm_sq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hw)
  have hneg : Filter.Tendsto (fun β : ℝ ↦ -β * ‖w‖ ^ 2) Filter.atTop Filter.atBot := by
    have h1 : Filter.Tendsto (fun β : ℝ ↦ β * (-‖w‖ ^ 2)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.atTop_mul_const_of_neg (neg_lt_zero.2 hnorm_sq) Filter.tendsto_id
    convert h1 using 1
    ext β; ring
  have hexp : Filter.Tendsto (fun β : ℝ ↦ Real.exp (-β * ‖w‖ ^ 2)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hneg
  simpa [binaryApprox_def] using tendsto_const_nhds.sub hexp

/-- Property 2(c): At `w = 0`, `Q(β, 0) → 0` as `β → ∞`. -/
theorem tendsto_binaryApprox_beta_atTop_zero {E : Type*} [SeminormedAddCommGroup E] :
    Filter.Tendsto (fun β : ℝ ↦ binaryApprox β (0 : E)) Filter.atTop (nhds 0) := by
  simp

/-- Property 3(a): Fréchet derivative of `w ↦ Q(β, w)` on any real inner-product space `E`
(in particular `ℂ^M` over `ℝ`). -/
theorem hasFDerivAt_binaryApprox {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (w : E) :
    HasFDerivAt (binaryApprox β)
      ((2 * β * Real.exp (-β * ‖w‖ ^ 2)) • innerSL ℝ w) w := by
  have hsq : HasFDerivAt (fun x : E ↦ ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ w) w := by
    convert (hasFDerivAt_id (𝕜 := ℝ) w).inner (𝕜 := ℝ) (hasFDerivAt_id (𝕜 := ℝ) w) using 1
    · ext x; exact (real_inner_self_eq_norm_sq x).symm
    · ext v; simp [two_smul, real_inner_comm]
  have hmul : HasFDerivAt (fun x : E ↦ -β * ‖x‖ ^ 2) (-β • ((2 : ℝ) • innerSL ℝ w)) w :=
    hsq.const_mul (-β)
  have hexp : HasFDerivAt (fun x : E ↦ Real.exp (-β * ‖x‖ ^ 2))
      (Real.exp (-β * ‖w‖ ^ 2) • (-β • ((2 : ℝ) • innerSL ℝ w))) w :=
    hmul.exp
  have hsub : HasFDerivAt (fun x : E ↦ 1 - Real.exp (-β * ‖x‖ ^ 2))
      (-(Real.exp (-β * ‖w‖ ^ 2) • (-β • ((2 : ℝ) • innerSL ℝ w)))) w :=
    hexp.const_sub 1
  convert hsub using 1
  · ext x; exact (binaryApprox_def β x).symm
  · ext v
    simp only [smul_apply, neg_apply, smul_eq_mul]
    ring

/-- Property 3(b): `w ↦ Q(β, w)` is everywhere ℝ-differentiable. -/
theorem differentiable_binaryApprox {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) : Differentiable ℝ (binaryApprox (E := E) β) :=
  fun w ↦ (hasFDerivAt_binaryApprox β w).differentiableAt

/-- Property 3(c): `w ↦ Q(β, w)` is quasiconvex on `E` for every `β ≥ 0`. -/
theorem quasiconvexOn_binaryApprox {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} (hβ : 0 ≤ β) : QuasiconvexOn ℝ Set.univ (binaryApprox (E := E) β) := by
  have hnorm_sq : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) :=
    ((convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2 :
      ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2))
  have hquasi_sq : QuasiconvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := hnorm_sq.quasiconvexOn
  have hmono : Monotone (fun t : ℝ ↦ 1 - Real.exp (-β * t)) := by
    intro t₁ t₂ ht
    simp only [sub_le_sub_iff_left, Real.exp_le_exp]
    nlinarith
  have hcomp : QuasiconvexOn ℝ Set.univ ((fun t : ℝ ↦ 1 - Real.exp (-β * t)) ∘
      (fun x : E ↦ ‖x‖ ^ 2)) := hquasi_sq.monotone_comp hmono
  convert hcomp using 1
  ext x; exact binaryApprox_def β x

/-- Property 3(d): Every sublevel set `{w | Q(β, w) ≤ θ}` is convex for `β ≥ 0`. -/
theorem convex_sublevel_binaryApprox {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} (hβ : 0 ≤ β) (θ : ℝ) :
    Convex ℝ {w : E | binaryApprox β w ≤ θ} := by
  simpa using quasiconvexOn_binaryApprox (E := E) hβ θ

/-- Explicit closed-ball representation of sublevel sets of `Q(β, ·)` for `β > 0` and
`0 ≤ θ < 1`: `{w | Q(β, w) ≤ θ} = closedBall 0 √(-log(1 - θ) / β)`. -/
theorem sublevel_binaryApprox_eq_closedBall {E : Type*} [SeminormedAddCommGroup E]
    {β θ : ℝ} (hβ : 0 < β) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    {w : E | binaryApprox β w ≤ θ} =
      Metric.closedBall (0 : E) (Real.sqrt (-Real.log (1 - θ) / β)) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  have hlog_nonpos : Real.log (1 - θ) ≤ 0 := Real.log_nonpos h1θ.le (by linarith)
  have hrad_nonneg : 0 ≤ -Real.log (1 - θ) / β := div_nonneg (neg_nonneg.2 hlog_nonpos) hβ.le
  ext w
  simp only [Set.mem_ofPred_eq, binaryApprox_def, Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hle
    have hexp : 1 - θ ≤ Real.exp (-β * ‖w‖ ^ 2) := by linarith
    have hlog : Real.log (1 - θ) ≤ -β * ‖w‖ ^ 2 := by
      simpa using Real.log_le_log h1θ hexp
    have hsq : ‖w‖ ^ 2 ≤ -Real.log (1 - θ) / β := by
      rw [le_div_iff₀ hβ]
      nlinarith
    exact Real.le_sqrt_of_sq_le hsq
  · intro hnorm
    have hsq : ‖w‖ ^ 2 ≤ -Real.log (1 - θ) / β := by
      have := pow_le_pow_left₀ (norm_nonneg w) hnorm 2
      rwa [Real.sq_sqrt hrad_nonneg] at this
    have hmul : Real.log (1 - θ) ≤ -β * ‖w‖ ^ 2 := by
      rw [le_div_iff₀ hβ] at hsq
      nlinarith
    have hexp : 1 - θ ≤ Real.exp (-β * ‖w‖ ^ 2) := by
      calc
        1 - θ = Real.exp (Real.log (1 - θ)) := (Real.exp_log h1θ).symm
        _ ≤ Real.exp (-β * ‖w‖ ^ 2) := Real.exp_le_exp.2 hmul
    linarith

/-! ### Section IV-A2: Algebraic and Slack-Variable DC Reformulation -/

/-- Auxiliary SINR factor `γ_k = 1 + 1 / Γ_k^{min}` introduced in Section IV-A2. -/
noncomputable def sinrMarginFactor {dim : NetworkDimensions} (qos : QoSParams dim)
    (k : Fin dim.numUsers) : ℝ :=
  1 + (qos.minSinr k)⁻¹

lemma sinrMarginFactor_def {dim : NetworkDimensions} (qos : QoSParams dim)
    (k : Fin dim.numUsers) :
    sinrMarginFactor qos k = 1 + (qos.minSinr k)⁻¹ := by
  unfold sinrMarginFactor; rfl

/-- **Algebraic reformulation of `C5`** (Section IV-A2, unnumbered display at line 500):
for positive UAV-to-user distances `d_{l,k,t} > 0`, `Γ_{D,k,t} ≥ Γ_k^{min}` is equivalent to
`∑_l (γ_k |g_{l,k}^H w_{l,k,t}|² - ∑_j |g_{l,k}^H w_{l,j,t}|²) / (A_{l,k}^{-1} d_{l,k,t}^{α_{l,k}})
≥ σ_k²`. -/
theorem c5_iff_algebraic {dim : NetworkDimensions} (ch : ChannelParams dim)
    (qos : QoSParams dim) (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (k : Fin dim.numUsers) (t : Fin dim.numSlots)
    (hdist : ∀ l : Fin dim.numUavs, 0 < ueDistance ch traj l k t) :
    qos.minSinr k ≤ dataSinr ch traj pol k t ↔
      ch.userNoiseVar k ≤
        ∑ l : Fin dim.numUavs,
          (sinrMarginFactor qos k * ‖⟪ch.dataFading l k, pol.dataBeam l k t⟫_ℂ‖ ^ 2 -
              ∑ j : Fin dim.numUsers, ‖⟪ch.dataFading l k, pol.dataBeam l j t⟫_ℂ‖ ^ 2) /
            ((ch.dataGain l k)⁻¹ * ueDistance ch traj l k t ^ ch.dataExponent l k) := by
  rw [dataSinr_def]
  set sig : ℝ := ∑ l : Fin dim.numUavs, dataLinkPower ch traj pol l k k t
  set interf : ℝ :=
    ∑ l : Fin dim.numUavs, ∑ j ∈ Finset.univ.erase k, dataLinkPower ch traj pol l k j t
  have hden_pos : 0 < ch.userNoiseVar k + interf :=
    add_pos_of_pos_of_nonneg (ch.userNoiseVar_pos k)
      (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦
        dataLinkPower_nonneg ch traj pol l k j t)
  have hγ_pos : 0 < qos.minSinr k := qos.minSinr_pos k
  have hsum_eq :
      (∑ l : Fin dim.numUavs,
        (sinrMarginFactor qos k * ‖⟪ch.dataFading l k, pol.dataBeam l k t⟫_ℂ‖ ^ 2 -
            ∑ j : Fin dim.numUsers, ‖⟪ch.dataFading l k, pol.dataBeam l j t⟫_ℂ‖ ^ 2) /
          ((ch.dataGain l k)⁻¹ * ueDistance ch traj l k t ^ ch.dataExponent l k)) =
      (qos.minSinr k)⁻¹ * sig - interf := by
    simp only [sig, interf, sinrMarginFactor_def, dataLinkPower_def]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsplit : ∑ j : Fin dim.numUsers, ‖⟪ch.dataFading l k, pol.dataBeam l j t⟫_ℂ‖ ^ 2 =
        (∑ j ∈ Finset.univ.erase k, ‖⟪ch.dataFading l k, pol.dataBeam l j t⟫_ℂ‖ ^ 2) +
          ‖⟪ch.dataFading l k, pol.dataBeam l k t⟫_ℂ‖ ^ 2 :=
      (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k)).symm
    have hA : (ch.dataGain l k) ≠ 0 := (ch.dataGain_pos l k).ne'
    have hd : ueDistance ch traj l k t ^ ch.dataExponent l k ≠ 0 :=
      (Real.rpow_pos_of_pos (hdist l) _).ne'
    rw [hsplit, sub_div, add_div, Finset.sum_div]
    field_simp [hA, hd]
    ring
  rw [hsum_eq, le_div_iff₀ hden_pos]
  constructor
  · intro hle
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hγ_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hγ_pos.ne', one_mul] at hmul
    linarith
  · intro hle
    have hmul := mul_le_mul_of_nonneg_left hle hγ_pos.le
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hγ_pos.ne', one_mul] at hmul
    linarith

/-- **Algebraic reformulation of `C6`** (Section IV-A2, unnumbered display at line 501):
for positive BS-to-UAV distance `d_{F,l,t} > 0`, `Γ_{F,l,t} ≥ 2^{∑_k q_{l,k} R_k^{min}} - 1` is
equivalent to the unscaled gain ratio inequality. -/
theorem c6_iff_algebraic {dim : NetworkDimensions} (ch : ChannelParams dim)
    (qos : QoSParams dim) (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (l : Fin dim.numUavs) (t : Fin dim.numSlots)
    (hdist : 0 < bsDistance ch traj l t) :
    (2 : ℝ) ^ (∑ k : Fin dim.numUsers, pol.coop l k * qos.minRate k) - 1 ≤
      fronthaulSinr ch traj pol l t ↔
    (2 : ℝ) ^ (∑ k : Fin dim.numUsers, pol.coop l k * qos.minRate k) - 1 ≤
      ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam l t).ofLp)‖ ^ 2 /
        (ch.fronthaulNoiseVar l * (ch.fronthaulGain l)⁻¹ *
            bsDistance ch traj l t ^ ch.fronthaulExponent l +
          ∑ j ∈ Finset.univ.erase l,
            ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam j t).ofLp)‖ ^ 2) := by
  rw [fronthaulSinr_def]
  simp only [fronthaulLinkPower_def]
  have hA : ch.fronthaulGain l ≠ 0 := (ch.fronthaulGain_pos l).ne'
  have hd : bsDistance ch traj l t ^ ch.fronthaulExponent l ≠ 0 :=
    (Real.rpow_pos_of_pos hdist _).ne'
  have heq :
      (ch.fronthaulGain l *
          ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam l t).ofLp)‖ ^ 2 /
        bsDistance ch traj l t ^ ch.fronthaulExponent l) /
        (ch.fronthaulNoiseVar l +
          ∑ j ∈ Finset.univ.erase l,
            ch.fronthaulGain l *
              ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam j t).ofLp)‖ ^ 2 /
            bsDistance ch traj l t ^ ch.fronthaulExponent l) =
      ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam l t).ofLp)‖ ^ 2 /
        (ch.fronthaulNoiseVar l * (ch.fronthaulGain l)⁻¹ *
            bsDistance ch traj l t ^ ch.fronthaulExponent l +
          ∑ j ∈ Finset.univ.erase l,
            ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam j t).ofLp)‖ ^ 2) := by
    simp_rw [mul_div_assoc]
    rw [← Finset.mul_sum, ← Finset.sum_div]
    field_simp [hA, hd]
  rw [heq]

/-- Slack variables `τ = (τ_{l,k,t}, τ_{F,l,t}, τ_{q,l,k})` introduced in Section IV-A2
(lines 510–517). -/
@[ext]
structure SlackVars (dim : NetworkDimensions) where
  /-- Positive slack variables `τ_{l,k,t} > 0` upper-bounding `A_{l,k}^{-1} d_{l,k,t}^{α_{l,k}}`.
  -/
  dataSlack : Fin dim.numUavs → Fin dim.numUsers → Fin dim.numSlots → ℝ
  /-- Positive fronthaul SINR slack variables `τ_{F,l,t} > 0`. -/
  fronthaulSlack : Fin dim.numUavs → Fin dim.numSlots → ℝ
  /-- Continuous cooperation slack variables `τ_{q,l,k} ∈ [0, 1)`. -/
  coopSlack : Fin dim.numUavs → Fin dim.numUsers → ℝ
  /-- Strict positivity `τ_{l,k,t} > 0`. -/
  dataSlack_pos : ∀ l k t, 0 < dataSlack l k t
  /-- Strict positivity `τ_{F,l,t} > 0`. -/
  fronthaulSlack_pos : ∀ l t, 0 < fronthaulSlack l t
  /-- Upper bound `τ_{q,l,k} < 1` so `-ln(1 - τ_{q,l,k})` is well-defined. -/
  coopSlack_lt_one : ∀ l k, coopSlack l k < 1

/-- Slack-variable constraint `C5aBar` (line 513). -/
def SatisfiesC5aBar {dim : NetworkDimensions} (ch : ChannelParams dim) (qos : QoSParams dim)
    (pol : BeamformingPolicy dim) (sl : SlackVars dim) : Prop :=
  ∀ k t,
    1 + ∑ l : Fin dim.numUavs,
          (∑ j : Fin dim.numUsers, ‖⟪ch.dataFading l k, pol.dataBeam l j t⟫_ℂ‖ ^ 2) /
            (ch.userNoiseVar k * sl.dataSlack l k t) ≤
      ∑ l : Fin dim.numUavs,
        (sinrMarginFactor qos k * ‖⟪ch.dataFading l k, pol.dataBeam l k t⟫_ℂ‖ ^ 2) /
          (ch.userNoiseVar k * sl.dataSlack l k t)

/-- Convex slack-variable constraint `C5bBar`: `τ_{l,k,t} ≥ A_{l,k}^{-1} d_{l,k,t}^{α_{l,k}}`
(line 514). -/
noncomputable def SatisfiesC5bBar {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (sl : SlackVars dim) : Prop :=
  ∀ l k t,
    (ch.dataGain l k)⁻¹ * ueDistance ch traj l k t ^ ch.dataExponent l k ≤ sl.dataSlack l k t

/-- Slack-variable constraint `C6aBar` (line 515). -/
noncomputable def SatisfiesC6aBar {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim) (sl : SlackVars dim) : Prop :=
  ∀ l t,
    (ch.fronthaulGain l)⁻¹ * bsDistance ch traj l t ^ ch.fronthaulExponent l +
        (∑ j ∈ Finset.univ.erase l,
          ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam j t).ofLp)‖ ^ 2) /
          ch.fronthaulNoiseVar l ≤
      ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam l t).ofLp)‖ ^ 2 /
        (ch.fronthaulNoiseVar l * sl.fronthaulSlack l t)

/-- Convex slack-variable constraint `C6bBar`:
`log₂(1 + τ_{F,l,t}) ≥ ∑_{k ∈ 𝒦} R_k^{min} τ_{q,l,k}` (line 516). -/
noncomputable def SatisfiesC6bBar {dim : NetworkDimensions} (qos : QoSParams dim)
    (sl : SlackVars dim) : Prop :=
  ∀ l t,
    ∑ k : Fin dim.numUsers, qos.minRate k * sl.coopSlack l k ≤
      Real.logb 2 (1 + sl.fronthaulSlack l t)

/-- DC slack-variable constraint `C6cBar`: `τ_{q,l,k} ≥ 1 - exp(-β ‖w_{l,k,t}‖²)` for all `t`
(line 517). -/
noncomputable def SatisfiesC6cBar {dim : NetworkDimensions} (β : ℝ)
    (pol : BeamformingPolicy dim) (sl : SlackVars dim) : Prop :=
  ∀ l k t, binaryApprox β (pol.dataBeam l k t) ≤ sl.coopSlack l k

/-- Logarithmic reformulation of `C6cBar` (line 517): for `τ_q < 1`,
`τ_q ≥ 1 - exp(-β ‖w‖²) ↔ β ‖w‖² ≤ -ln(1 - τ_q)`. -/
theorem c6cBar_iff_neg_log {E : Type*} [SeminormedAddCommGroup E] (β : ℝ) (w : E)
    {τq : ℝ} (hτq : τq < 1) :
    binaryApprox β w ≤ τq ↔ β * ‖w‖ ^ 2 ≤ -Real.log (1 - τq) := by
  have h1τ : 0 < 1 - τq := sub_pos.2 hτq
  rw [binaryApprox_def]
  constructor
  · intro hle
    have hexp : 1 - τq ≤ Real.exp (-β * ‖w‖ ^ 2) := by linarith
    have hlog : Real.log (1 - τq) ≤ -β * ‖w‖ ^ 2 := by
      simpa using Real.log_le_log h1τ hexp
    linarith
  · intro hle
    have hlog : Real.log (1 - τq) ≤ -β * ‖w‖ ^ 2 := by linarith
    have hexp : 1 - τq ≤ Real.exp (-β * ‖w‖ ^ 2) := by
      calc
        1 - τq = Real.exp (Real.log (1 - τq)) := (Real.exp_log h1τ).symm
        _ ≤ Real.exp (-β * ‖w‖ ^ 2) := Real.exp_le_exp.2 hlog
    linarith

private lemma fronthaulSinr_eq_unscaled {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (l : Fin dim.numUavs) (t : Fin dim.numSlots) (hdist : 0 < bsDistance ch traj l t) :
    fronthaulSinr ch traj pol l t =
      ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam l t).ofLp)‖ ^ 2 /
        (ch.fronthaulNoiseVar l * (ch.fronthaulGain l)⁻¹ *
            bsDistance ch traj l t ^ ch.fronthaulExponent l +
          ∑ j ∈ Finset.univ.erase l,
            ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam j t).ofLp)‖ ^ 2) := by
  have hA : ch.fronthaulGain l ≠ 0 := (ch.fronthaulGain_pos l).ne'
  have hd : bsDistance ch traj l t ^ ch.fronthaulExponent l ≠ 0 :=
    (Real.rpow_pos_of_pos hdist _).ne'
  have hd_pos : 0 < bsDistance ch traj l t ^ ch.fronthaulExponent l :=
    Real.rpow_pos_of_pos hdist _
  set S : ℝ := ∑ j ∈ Finset.univ.erase l,
    ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam j t).ofLp)‖ ^ 2
  have hden_pos : 0 < ch.fronthaulNoiseVar l * (ch.fronthaulGain l)⁻¹ *
      bsDistance ch traj l t ^ ch.fronthaulExponent l + S := by
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have := mul_pos
      (mul_pos (ch.fronthaulNoiseVar_pos l) (inv_pos.2 (ch.fronthaulGain_pos l))) hd_pos
    linarith
  rw [fronthaulSinr_def]
  simp only [fronthaulLinkPower_def]
  have hsum_eq :
      ∑ j ∈ Finset.univ.erase l, ch.fronthaulGain l *
          ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam j t).ofLp)‖ ^ 2 /
          bsDistance ch traj l t ^ ch.fronthaulExponent l =
        (ch.fronthaulGain l / bsDistance ch traj l t ^ ch.fronthaulExponent l) * S := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq]
  field_simp [hA, hd, hden_pos.ne']

/-- **Soundness of the `C6` slack system (`C6aBar`, `C6bBar`, `C6cBar`)**: under positive
BS-to-UAV distances `d_{F,l,t} > 0`, any beamforming policy `pol` and slack tuple `sl` satisfying
`C6aBar`, `C6bBar`, and `C6cBar` satisfies the binary-approximated fronthaul SINR inequality
`2^{∑_k Q(β, w_{l,k,t}) R_k^{min}} - 1 ≤ Γ_{F,l,t}`. -/
theorem c6Bar_implies_binaryApprox_c6 {dim : NetworkDimensions} (ch : ChannelParams dim)
    (qos : QoSParams dim) (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (sl : SlackVars dim) (β : ℝ) (hdist : ∀ l t, 0 < bsDistance ch traj l t)
    (h6a : SatisfiesC6aBar ch traj pol sl) (h6b : SatisfiesC6bBar qos sl)
    (h6c : SatisfiesC6cBar β pol sl) :
    ∀ l t,
      (2 : ℝ) ^ (∑ k : Fin dim.numUsers, binaryApprox β (pol.dataBeam l k t) * qos.minRate k) - 1 ≤
        fronthaulSinr ch traj pol l t := by
  intro l t
  have hτ := sl.fronthaulSlack_pos l t
  have hσ := ch.fronthaulNoiseVar_pos l
  have hA := ch.fronthaulGain_pos l
  have hd_pos : 0 < bsDistance ch traj l t ^ ch.fronthaulExponent l :=
    Real.rpow_pos_of_pos (hdist l t) (ch.fronthaulExponent l)
  have hsum_le :
      ∑ k : Fin dim.numUsers, binaryApprox β (pol.dataBeam l k t) * qos.minRate k ≤
        ∑ k : Fin dim.numUsers, qos.minRate k * sl.coopSlack l k :=
    Finset.sum_le_sum fun k _ ↦ by
      rw [mul_comm (qos.minRate k)]
      exact mul_le_mul_of_nonneg_right (h6c l k t) (qos.minRate_pos k).le
  have hexp :
      (2 : ℝ) ^ (∑ k : Fin dim.numUsers, binaryApprox β (pol.dataBeam l k t) * qos.minRate k) ≤
        1 + sl.fronthaulSlack l t :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hsum_le.trans (h6b l t))).trans_eq
      (Real.rpow_logb (by norm_num) (by norm_num) (by linarith))
  set S : ℝ := ∑ j ∈ Finset.univ.erase l,
    ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam j t).ofLp)‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden_pos : 0 < ch.fronthaulNoiseVar l * (ch.fronthaulGain l)⁻¹ *
      bsDistance ch traj l t ^ ch.fronthaulExponent l + S := by
    have := mul_pos (mul_pos hσ (inv_pos.2 hA)) hd_pos
    linarith
  have hsinr_ge :
      sl.fronthaulSlack l t ≤
        ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam l t).ofLp)‖ ^ 2 /
          (ch.fronthaulNoiseVar l * (ch.fronthaulGain l)⁻¹ *
            bsDistance ch traj l t ^ ch.fronthaulExponent l + S) := by
    rw [le_div_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_right (h6a l t) (mul_pos hσ hτ).le
    rw [div_mul_cancel₀ _ (mul_pos hσ hτ).ne'] at hmul
    have heq :
        ((ch.fronthaulGain l)⁻¹ * bsDistance ch traj l t ^ ch.fronthaulExponent l +
            S / ch.fronthaulNoiseVar l) * (ch.fronthaulNoiseVar l * sl.fronthaulSlack l t) =
          sl.fronthaulSlack l t * (ch.fronthaulNoiseVar l * (ch.fronthaulGain l)⁻¹ *
            bsDistance ch traj l t ^ ch.fronthaulExponent l + S) := by
      field_simp [hσ.ne']
    linarith
  rw [← fronthaulSinr_eq_unscaled ch traj pol l t (hdist l t)] at hsinr_ge
  linarith

/-- **Exact equivalence of the `C6` slack system (`C6aBar`, `C6bBar`, `C6cBar`)**: because the
cooperation slack `τ_{q,l,k}` is slot-independent while `C6cBar` enforces `Q(β, w_{l,k,t}) ≤
τ_{q,l,k}` across all slots `t` and `C6aBar` requires positive received fronthaul signal power
(`0 < Γ_{F,l,t}`), there exists a slack tuple `sl` satisfying `C6aBar`, `C6bBar`, and `C6cBar` if
and only if `0 < Γ_{F,l,t}` and `2^{∑_k (sup_t Q(β, w_{l,k,t})) R_k^{min}} - 1 ≤ Γ_{F,l,t}`
for all `l, t`. -/
theorem exists_c6Bar_iff_binaryApprox_sup {dim : NetworkDimensions} (ch : ChannelParams dim)
    (qos : QoSParams dim) (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (β : ℝ) (hdist : ∀ l t, 0 < bsDistance ch traj l t) :
    (∃ sl : SlackVars dim,
        SatisfiesC6aBar ch traj pol sl ∧
        SatisfiesC6bBar qos sl ∧
        SatisfiesC6cBar β pol sl) ↔
      ∀ l t,
        0 < fronthaulSinr ch traj pol l t ∧
        (2 : ℝ) ^ (∑ k : Fin dim.numUsers,
          Finset.univ.sup' ⟨⟨0, dim.numSlots_pos⟩, Finset.mem_univ _⟩
            (fun s : Fin dim.numSlots ↦ binaryApprox β (pol.dataBeam l k s)) *
              qos.minRate k) - 1 ≤ fronthaulSinr ch traj pol l t := by
  have ht0 : (⟨0, dim.numSlots_pos⟩ : Fin dim.numSlots) ∈ Finset.univ := Finset.mem_univ _
  constructor
  · rintro ⟨sl, h6a, h6b, h6c⟩ l t
    have hτ := sl.fronthaulSlack_pos l t
    have hσ := ch.fronthaulNoiseVar_pos l
    have hA := ch.fronthaulGain_pos l
    have hd_pos : 0 < bsDistance ch traj l t ^ ch.fronthaulExponent l :=
      Real.rpow_pos_of_pos (hdist l t) (ch.fronthaulExponent l)
    set S : ℝ := ∑ j ∈ Finset.univ.erase l,
      ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam j t).ofLp)‖ ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hden_pos : 0 < ch.fronthaulNoiseVar l * (ch.fronthaulGain l)⁻¹ *
        bsDistance ch traj l t ^ ch.fronthaulExponent l + S := by
      have := mul_pos (mul_pos hσ (inv_pos.2 hA)) hd_pos
      linarith
    have hsinr_ge : sl.fronthaulSlack l t ≤ fronthaulSinr ch traj pol l t := by
      rw [fronthaulSinr_eq_unscaled ch traj pol l t (hdist l t), le_div_iff₀ hden_pos]
      have hmul := mul_le_mul_of_nonneg_right (h6a l t) (mul_pos hσ hτ).le
      rw [div_mul_cancel₀ _ (mul_pos hσ hτ).ne'] at hmul
      have heq :
          ((ch.fronthaulGain l)⁻¹ * bsDistance ch traj l t ^ ch.fronthaulExponent l +
              S / ch.fronthaulNoiseVar l) * (ch.fronthaulNoiseVar l * sl.fronthaulSlack l t) =
            sl.fronthaulSlack l t * (ch.fronthaulNoiseVar l * (ch.fronthaulGain l)⁻¹ *
              bsDistance ch traj l t ^ ch.fronthaulExponent l + S) := by
        field_simp [hσ.ne']
      linarith
    have hsum_le :
        ∑ k : Fin dim.numUsers,
            Finset.univ.sup' ⟨⟨0, dim.numSlots_pos⟩, ht0⟩
              (fun s : Fin dim.numSlots ↦ binaryApprox β (pol.dataBeam l k s)) *
              qos.minRate k ≤
          ∑ k : Fin dim.numUsers, qos.minRate k * sl.coopSlack l k := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_comm (qos.minRate k)]
      refine mul_le_mul_of_nonneg_right ?_ (qos.minRate_pos k).le
      exact Finset.sup'_le _ _ fun s _ ↦ h6c l k s
    have hexp :
        (2 : ℝ) ^ (∑ k : Fin dim.numUsers,
          Finset.univ.sup' ⟨⟨0, dim.numSlots_pos⟩, ht0⟩
            (fun s : Fin dim.numSlots ↦ binaryApprox β (pol.dataBeam l k s)) *
              qos.minRate k) ≤
          1 + sl.fronthaulSlack l t :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hsum_le.trans (h6b l t))).trans_eq
        (Real.rpow_logb (by norm_num) (by norm_num) (by linarith))
    exact ⟨lt_of_lt_of_le hτ hsinr_ge, by linarith⟩
  · intro hall
    let sl : SlackVars dim :=
      { dataSlack := fun _ _ _ ↦ 1
        fronthaulSlack := fun l t ↦ fronthaulSinr ch traj pol l t
        coopSlack := fun l k ↦
          Finset.univ.sup' ⟨⟨0, dim.numSlots_pos⟩, ht0⟩
            (fun s : Fin dim.numSlots ↦ binaryApprox β (pol.dataBeam l k s))
        dataSlack_pos := fun _ _ _ ↦ zero_lt_one
        fronthaulSlack_pos := fun l t ↦ (hall l t).1
        coopSlack_lt_one := fun l k ↦
          (Finset.sup'_lt_iff _).2 fun s _ ↦ binaryApprox_lt_one β _ }
    refine ⟨sl, ?_, ?_, ?_⟩
    · intro l t
      have hτ : 0 < fronthaulSinr ch traj pol l t := (hall l t).1
      have hσ := ch.fronthaulNoiseVar_pos l
      have hA := ch.fronthaulGain_pos l
      have hd_pos : 0 < bsDistance ch traj l t ^ ch.fronthaulExponent l :=
        Real.rpow_pos_of_pos (hdist l t) (ch.fronthaulExponent l)
      set S : ℝ := ∑ j ∈ Finset.univ.erase l,
        ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam j t).ofLp)‖ ^ 2
      have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hden_pos : 0 < ch.fronthaulNoiseVar l * (ch.fronthaulGain l)⁻¹ *
          bsDistance ch traj l t ^ ch.fronthaulExponent l + S := by
        have := mul_pos (mul_pos hσ (inv_pos.2 hA)) hd_pos
        linarith
      have hfs := fronthaulSinr_eq_unscaled ch traj pol l t (hdist l t)
      have hmul :
          fronthaulSinr ch traj pol l t * (ch.fronthaulNoiseVar l * (ch.fronthaulGain l)⁻¹ *
              bsDistance ch traj l t ^ ch.fronthaulExponent l + S) =
            ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam l t).ofLp)‖ ^ 2 := by
        rw [hfs, div_mul_cancel₀ _ hden_pos.ne']
      rw [le_div_iff₀ (mul_pos hσ hτ)]
      have heq :
          ((ch.fronthaulGain l)⁻¹ * bsDistance ch traj l t ^ ch.fronthaulExponent l +
              S / ch.fronthaulNoiseVar l) *
            (ch.fronthaulNoiseVar l * fronthaulSinr ch traj pol l t) =
          fronthaulSinr ch traj pol l t * (ch.fronthaulNoiseVar l * (ch.fronthaulGain l)⁻¹ *
            bsDistance ch traj l t ^ ch.fronthaulExponent l + S) := by
        field_simp [hσ.ne']
      linarith
    · intro l t
      obtain ⟨hτ, hle⟩ := hall l t
      set Sexp : ℝ := ∑ k : Fin dim.numUsers,
        qos.minRate k * Finset.univ.sup' ⟨⟨0, dim.numSlots_pos⟩, ht0⟩
          (fun s : Fin dim.numSlots ↦ binaryApprox β (pol.dataBeam l k s))
      have hSexp_eq :
          Sexp = ∑ k : Fin dim.numUsers,
            Finset.univ.sup' ⟨⟨0, dim.numSlots_pos⟩, ht0⟩
              (fun s : Fin dim.numSlots ↦ binaryApprox β (pol.dataBeam l k s)) *
              qos.minRate k :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      have hpow : (2 : ℝ) ^ Sexp ≤ 1 + fronthaulSinr ch traj pol l t := by
        rw [hSexp_eq]
        linarith
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (Real.rpow_pos_of_pos (by norm_num) Sexp) hpow
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    · intro l k t
      exact Finset.le_sup' (fun s : Fin dim.numSlots ↦ binaryApprox β (pol.dataBeam l k s))
        (Finset.mem_univ t)

/-! ### Convexity and DC Decompositions of Constraints (Section IV-A2, lines 519–524) -/

/-- **Convexity of path-loss power `A⁻¹ ‖d - d₀‖^α` for `α ≥ 1` and `A > 0`**: establishes
convexity of `C5bBar` and the first term on the RHS of `C6aBar`. -/
theorem convexOn_pathLossRpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d₀ : E) {A α : ℝ} (hA : 0 < A) (hα : 1 ≤ α) :
    ConvexOn ℝ Set.univ (fun d : E ↦ A⁻¹ * ‖d - d₀‖ ^ α) := by
  have hbase : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ α) := TauCeti.convexOn_norm_rpow hα
  refine ⟨convex_univ, fun d₁ _ d₂ _ a b ha hb hab ↦ ?_⟩
  have hshift : a • d₁ + b • d₂ - d₀ = a • (d₁ - d₀) + b • (d₂ - d₀) := by
    calc
      a • d₁ + b • d₂ - d₀ = a • d₁ + b • d₂ - (a + b) • d₀ := by rw [hab, one_smul]
      _ = a • (d₁ - d₀) + b • (d₂ - d₀) := by
        rw [add_smul, smul_sub, smul_sub]; abel
  dsimp only
  rw [hshift]
  have hconv := hbase.2 (Set.mem_univ (d₁ - d₀)) (Set.mem_univ (d₂ - d₀)) ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  calc
    A⁻¹ * ‖a • (d₁ - d₀) + b • (d₂ - d₀)‖ ^ α
      ≤ A⁻¹ * (a * ‖d₁ - d₀‖ ^ α + b * ‖d₂ - d₀‖ ^ α) :=
        mul_le_mul_of_nonneg_left hconv (inv_nonneg.2 hA.le)
    _ = a * (A⁻¹ * ‖d₁ - d₀‖ ^ α) + b * (A⁻¹ * ‖d₂ - d₀‖ ^ α) := by ring

private lemma log_two_point_concave {x₁ x₂ a b : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.log x₁ + b * Real.log x₂ ≤ Real.log (a * x₁ + b * x₂) := by
  have hm : 0 < a * x₁ + b * x₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab
      rw [hab, zero_mul, zero_add, one_mul]
      exact hx₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx₁) (mul_nonneg hb hx₂.le)
  have h1 : Real.log (x₁ / (a * x₁ + b * x₂)) ≤ x₁ / (a * x₁ + b * x₂) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx₁ hm)
  have h2 : Real.log (x₂ / (a * x₁ + b * x₂)) ≤ x₂ / (a * x₁ + b * x₂) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx₂ hm)
  rw [Real.log_div hx₁.ne' hm.ne'] at h1
  rw [Real.log_div hx₂.ne' hm.ne'] at h2
  have hcomb : a * (x₁ / (a * x₁ + b * x₂) - 1) + b * (x₂ / (a * x₁ + b * x₂) - 1) = 0 := by
    have hm' : a * x₁ + b * x₂ ≠ 0 := hm.ne'
    calc
      a * (x₁ / (a * x₁ + b * x₂) - 1) + b * (x₂ / (a * x₁ + b * x₂) - 1)
        = (a * x₁ + b * x₂) / (a * x₁ + b * x₂) - (a + b) := by ring
      _ = 1 - 1 := by rw [div_self hm', hab]
      _ = 0 := sub_self 1
  have ha1 := mul_le_mul_of_nonneg_left h1 ha
  have hb1 := mul_le_mul_of_nonneg_left h2 hb
  have hsum := add_le_add ha1 hb1
  have hrew : a * (Real.log x₁ - Real.log (a * x₁ + b * x₂)) +
      b * (Real.log x₂ - Real.log (a * x₁ + b * x₂)) =
      a * Real.log x₁ + b * Real.log x₂ - (a + b) * Real.log (a * x₁ + b * x₂) := by ring
  rw [hrew, hab, one_mul, hcomb] at hsum
  linarith

/-- **Convexity of `-log₂(1 + τ)` on `(-1, ∞)`**: establishes convexity of `C6bBar`. -/
theorem convexOn_neg_logb_two_one_add :
    ConvexOn ℝ (Set.Ioi (-1 : ℝ)) (fun τ : ℝ ↦ -Real.logb 2 (1 + τ)) := by
  have hset : Convex ℝ (Set.Ioi (-1 : ℝ)) := convex_Ioi (-1)
  refine ⟨hset, fun τ₁ hτ₁ τ₂ hτ₂ a b ha hb hab ↦ ?_⟩
  have hp₁ : 0 < 1 + τ₁ := by simp only [Set.mem_Ioi] at hτ₁; linarith
  have hp₂ : 0 < 1 + τ₂ := by simp only [Set.mem_Ioi] at hτ₂; linarith
  have hcomb : 1 + (a * τ₁ + b * τ₂) = a * (1 + τ₁) + b * (1 + τ₂) := by
    calc
      1 + (a * τ₁ + b * τ₂) = (a + b) * 1 + (a * τ₁ + b * τ₂) := by rw [hab, one_mul]
      _ = a * (1 + τ₁) + b * (1 + τ₂) := by ring
  dsimp only [Real.logb]
  simp only [smul_eq_mul]
  rw [hcomb]
  have hc := log_two_point_concave hp₁ hp₂ ha hb hab
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : (a * Real.log (1 + τ₁) + b * Real.log (1 + τ₂)) / Real.log 2 ≤
      Real.log (a * (1 + τ₁) + b * (1 + τ₂)) / Real.log 2 :=
    div_le_div_of_nonneg_right hc hlog2.le
  linarith [show a * (-(Real.log (1 + τ₁) / Real.log 2)) +
      b * (-(Real.log (1 + τ₂) / Real.log 2)) =
    -((a * Real.log (1 + τ₁) + b * Real.log (1 + τ₂)) / Real.log 2) by ring]

/-- **DC structure of `C6cBar`**: `β ‖w‖²` is convex on `E` (for `β ≥ 0`) and `-ln(1 - τ_q)` is
convex on `(-∞, 1)`, so `β ‖w‖² - (-ln(1 - τ_q)) ≤ 0` is a difference of convex functions. -/
theorem dc_components_c6cBar {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} (hβ : 0 ≤ β) :
    ConvexOn ℝ Set.univ (fun w : E ↦ β * ‖w‖ ^ 2) ∧
      ConvexOn ℝ (Set.Iio (1 : ℝ)) (fun τq : ℝ ↦ -Real.log (1 - τq)) := by
  refine ⟨?_, ?_⟩
  · have hsq : ConvexOn ℝ Set.univ (fun w : E ↦ ‖w‖ ^ 2) :=
      ((convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2 :
        ConvexOn ℝ Set.univ (fun w : E ↦ ‖w‖ ^ 2))
    simpa [Pi.smul_apply, smul_eq_mul] using hsq.smul hβ
  · refine ⟨convex_Iio 1, fun τ₁ hτ₁ τ₂ hτ₂ a b ha hb hab ↦ ?_⟩
    have hp₁ : 0 < 1 - τ₁ := sub_pos.2 hτ₁
    have hp₂ : 0 < 1 - τ₂ := sub_pos.2 hτ₂
    have hcomb : 1 - (a * τ₁ + b * τ₂) = a * (1 - τ₁) + b * (1 - τ₂) := by
      calc
        1 - (a * τ₁ + b * τ₂) = (a + b) * 1 - (a * τ₁ + b * τ₂) := by rw [hab, one_mul]
        _ = a * (1 - τ₁) + b * (1 - τ₂) := by ring
    dsimp only
    simp only [smul_eq_mul]
    rw [hcomb]
    have hc := log_two_point_concave hp₁ hp₂ ha hb hab
    linarith

/-- **DC structure of `C8`**: `d^{min} - ‖d_1 - d_2‖ ≤ 0` is the difference of the constant convex
function `d^{min}` and the convex Euclidean norm `(d_1, d_2) ↦ ‖d_1 - d_2‖`. -/
theorem dc_components_c8 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (dMin : ℝ) :
    ConvexOn ℝ Set.univ (fun _ : E × E ↦ dMin) ∧
      ConvexOn ℝ Set.univ (fun p : E × E ↦ ‖p.1 - p.2‖) := by
  refine ⟨convexOn_const dMin convex_univ, ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩⟩
  dsimp only
  simp only [smul_eq_mul]
  have hdiff : (a • p₁ + b • p₂).1 - (a • p₁ + b • p₂).2 =
      a • (p₁.1 - p₁.2) + b • (p₂.1 - p₂.2) := by
    change a • p₁.1 + b • p₂.1 - (a • p₁.2 + b • p₂.2) = a • (p₁.1 - p₁.2) + b • (p₂.1 - p₂.2)
    rw [smul_sub, smul_sub, add_sub_add_comm]
  rw [hdiff]
  calc
    ‖a • (p₁.1 - p₁.2) + b • (p₂.1 - p₂.2)‖
      ≤ ‖a • (p₁.1 - p₁.2)‖ + ‖b • (p₂.1 - p₂.2)‖ := norm_add_le _ _
    _ = a * ‖p₁.1 - p₁.2‖ + b * ‖p₂.1 - p₂.2‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-! ### One-Sided Slack Relaxation Discrepancy: Counterexample & Two-Sided Repair -/

/-- Lower slack bound `C5bLowerBar`: `τ̃_{l,k,t} ≤ A_{l,k}^{-1} d_{l,k,t}^{α_{l,k}}` (a DC
constraint `A_{l,k}^{-1} d_{l,k,t}^{α_{l,k}} - τ̃_{l,k,t} ≥ 0`), paired with `C5bBar` to obtain
an exact equivalent slack representation of `C5`. -/
noncomputable def SatisfiesC5bLowerBar {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (slLower : SlackVars dim) : Prop :=
  ∀ l k t,
    slLower.dataSlack l k t ≤ (ch.dataGain l k)⁻¹ * ueDistance ch traj l k t ^ ch.dataExponent l k

/-- **Exact two-sided slack reformulation of `C5`**: Using upper slacks `τ_{l,k,t}` for the
desired-signal terms and lower slacks `τ̃_{l,k,t}` for the interference terms (`C5bLowerBar` and
`C5bBar`), feasibility is strictly equivalent to `C5` whenever `d_{l,k,t} > 0`. -/
theorem c5_iff_twoSidedSlackBar {dim : NetworkDimensions} (ch : ChannelParams dim)
    (qos : QoSParams dim) (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (hdist : ∀ l k t, 0 < ueDistance ch traj l k t) :
    SatisfiesC5 ch qos traj pol ↔
      ∃ (slUpper slLower : SlackVars dim),
        SatisfiesC5bBar ch traj slUpper ∧
        SatisfiesC5bLowerBar ch traj slLower ∧
        ∀ k t,
          1 + ∑ l : Fin dim.numUavs,
                (∑ j : Fin dim.numUsers, ‖⟪ch.dataFading l k, pol.dataBeam l j t⟫_ℂ‖ ^ 2) /
                  (ch.userNoiseVar k * slLower.dataSlack l k t) ≤
            ∑ l : Fin dim.numUavs,
              (sinrMarginFactor qos k * ‖⟪ch.dataFading l k, pol.dataBeam l k t⟫_ℂ‖ ^ 2) /
                (ch.userNoiseVar k * slUpper.dataSlack l k t) := by
  rw [satisfiesC5_iff]
  constructor
  · intro hc5
    let exactSlack : SlackVars dim :=
      { dataSlack := fun l k t ↦
          (ch.dataGain l k)⁻¹ * ueDistance ch traj l k t ^ ch.dataExponent l k
        fronthaulSlack := fun _ _ ↦ 1
        coopSlack := fun _ _ ↦ 0
        dataSlack_pos := fun l k t ↦
          mul_pos (inv_pos.2 (ch.dataGain_pos l k))
            (Real.rpow_pos_of_pos (hdist l k t) _)
        fronthaulSlack_pos := fun _ _ ↦ zero_lt_one
        coopSlack_lt_one := fun _ _ ↦ zero_lt_one }
    refine ⟨exactSlack, exactSlack, fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun k t ↦ ?_⟩
    have halg := (c5_iff_algebraic ch qos traj pol k t (fun l ↦ hdist l k t)).1 (hc5 k t)
    have hσ : 0 < ch.userNoiseVar k := ch.userNoiseVar_pos k
    have hdiv : 1 ≤
        (∑ l : Fin dim.numUavs,
          (sinrMarginFactor qos k * ‖⟪ch.dataFading l k, pol.dataBeam l k t⟫_ℂ‖ ^ 2 -
              ∑ j : Fin dim.numUsers, ‖⟪ch.dataFading l k, pol.dataBeam l j t⟫_ℂ‖ ^ 2) /
            ((ch.dataGain l k)⁻¹ * ueDistance ch traj l k t ^ ch.dataExponent l k)) /
          ch.userNoiseVar k :=
      (one_le_div hσ).2 halg
    rw [Finset.sum_div] at hdiv
    have hrewrite :
        (∑ l : Fin dim.numUavs,
          ((sinrMarginFactor qos k * ‖⟪ch.dataFading l k, pol.dataBeam l k t⟫_ℂ‖ ^ 2 -
              ∑ j : Fin dim.numUsers, ‖⟪ch.dataFading l k, pol.dataBeam l j t⟫_ℂ‖ ^ 2) /
            ((ch.dataGain l k)⁻¹ * ueDistance ch traj l k t ^ ch.dataExponent l k)) /
            ch.userNoiseVar k) =
        (∑ l : Fin dim.numUavs,
          (sinrMarginFactor qos k * ‖⟪ch.dataFading l k, pol.dataBeam l k t⟫_ℂ‖ ^ 2) /
            (ch.userNoiseVar k * exactSlack.dataSlack l k t)) -
        (∑ l : Fin dim.numUavs,
          (∑ j : Fin dim.numUsers, ‖⟪ch.dataFading l k, pol.dataBeam l j t⟫_ℂ‖ ^ 2) /
            (ch.userNoiseVar k * exactSlack.dataSlack l k t)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [exactSlack]
      ring
    linarith
  · rintro ⟨slUpper, slLower, hup, hlow, hbar⟩ k t
    rw [c5_iff_algebraic ch qos traj pol k t (fun l ↦ hdist l k t)]
    have hσ : 0 < ch.userNoiseVar k := ch.userNoiseVar_pos k
    have h1 :
        ∑ l : Fin dim.numUavs,
          (sinrMarginFactor qos k * ‖⟪ch.dataFading l k, pol.dataBeam l k t⟫_ℂ‖ ^ 2) /
            (ch.userNoiseVar k * slUpper.dataSlack l k t) ≤
        ∑ l : Fin dim.numUavs,
          (sinrMarginFactor qos k * ‖⟪ch.dataFading l k, pol.dataBeam l k t⟫_ℂ‖ ^ 2) /
            (ch.userNoiseVar k *
              ((ch.dataGain l k)⁻¹ * ueDistance ch traj l k t ^ ch.dataExponent l k)) := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hpos_d : 0 < ch.userNoiseVar k *
          ((ch.dataGain l k)⁻¹ * ueDistance ch traj l k t ^ ch.dataExponent l k) :=
        mul_pos hσ (mul_pos (inv_pos.2 (ch.dataGain_pos l k))
          (Real.rpow_pos_of_pos (hdist l k t) _))
      have hγ_nonneg : 0 ≤ sinrMarginFactor qos k := by
        rw [sinrMarginFactor_def]
        exact add_nonneg zero_le_one (inv_nonneg.2 (qos.minSinr_pos k).le)
      exact div_le_div_of_nonneg_left (mul_nonneg hγ_nonneg (sq_nonneg _)) hpos_d
        (mul_le_mul_of_nonneg_left (hup l k t) hσ.le)
    have h2 :
        ∑ l : Fin dim.numUavs,
          (∑ j : Fin dim.numUsers, ‖⟪ch.dataFading l k, pol.dataBeam l j t⟫_ℂ‖ ^ 2) /
            (ch.userNoiseVar k *
              ((ch.dataGain l k)⁻¹ * ueDistance ch traj l k t ^ ch.dataExponent l k)) ≤
        ∑ l : Fin dim.numUavs,
          (∑ j : Fin dim.numUsers, ‖⟪ch.dataFading l k, pol.dataBeam l j t⟫_ℂ‖ ^ 2) /
            (ch.userNoiseVar k * slLower.dataSlack l k t) := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hpos_l : 0 < ch.userNoiseVar k * slLower.dataSlack l k t :=
        mul_pos hσ (slLower.dataSlack_pos l k t)
      exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) hpos_l
        (mul_le_mul_of_nonneg_left (hlow l k t) hσ.le)
    have hcombined :
        1 ≤
        (∑ l : Fin dim.numUavs,
          (sinrMarginFactor qos k * ‖⟪ch.dataFading l k, pol.dataBeam l k t⟫_ℂ‖ ^ 2 -
              ∑ j : Fin dim.numUsers, ‖⟪ch.dataFading l k, pol.dataBeam l j t⟫_ℂ‖ ^ 2) /
            ((ch.dataGain l k)⁻¹ * ueDistance ch traj l k t ^ ch.dataExponent l k)) /
          ch.userNoiseVar k := by
      rw [Finset.sum_div]
      have hsplit :
          (∑ l : Fin dim.numUavs,
            ((sinrMarginFactor qos k * ‖⟪ch.dataFading l k, pol.dataBeam l k t⟫_ℂ‖ ^ 2 -
                ∑ j : Fin dim.numUsers, ‖⟪ch.dataFading l k, pol.dataBeam l j t⟫_ℂ‖ ^ 2) /
              ((ch.dataGain l k)⁻¹ * ueDistance ch traj l k t ^ ch.dataExponent l k)) /
              ch.userNoiseVar k) =
          (∑ l : Fin dim.numUavs,
            (sinrMarginFactor qos k * ‖⟪ch.dataFading l k, pol.dataBeam l k t⟫_ℂ‖ ^ 2) /
              (ch.userNoiseVar k *
                ((ch.dataGain l k)⁻¹ * ueDistance ch traj l k t ^ ch.dataExponent l k))) -
          (∑ l : Fin dim.numUavs,
            (∑ j : Fin dim.numUsers, ‖⟪ch.dataFading l k, pol.dataBeam l j t⟫_ℂ‖ ^ 2) /
              (ch.userNoiseVar k *
                ((ch.dataGain l k)⁻¹ * ueDistance ch traj l k t ^ ch.dataExponent l k))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      linarith [hbar k t]
    exact (one_le_div hσ).1 hcombined

/-- **Counterexample to one-sided slack equivalence (Section IV-A2)**: There exists a valid
`L = 2, K = 2, N = 2, M = 1, T = 1` aerial network with positive channel gains, path-loss
exponents, noise variances, QoS thresholds, and UAV-user distances, together with a beamforming
policy and positive slacks satisfying both `SatisfiesC5aBar` and `SatisfiesC5bBar`, for which the
original SINR constraint `SatisfiesC5` fails. -/
theorem counterexample_c5Bar_not_implies_c5 :
    ∃ (dim : NetworkDimensions) (ch : ChannelParams dim) (qos : QoSParams dim)
      (traj : Trajectory dim) (pol : BeamformingPolicy dim) (sl : SlackVars dim),
      (∀ l k t, 0 < ueDistance ch traj l k t) ∧
      SatisfiesC5aBar ch qos pol sl ∧
      SatisfiesC5bBar ch traj sl ∧
      ¬ SatisfiesC5 ch qos traj pol := by
  let dim : NetworkDimensions :=
    { numUavs := 2, numUsers := 2, bsAntennas := 2, uavAntennas := 1, numSlots := 1
      numUavs_pos := by norm_num, numUsers_pos := by norm_num
      uavAntennas_pos := by norm_num, numSlots_pos := by norm_num
      bsAntennas_ge_numUavs := le_rfl, totalUavAntennas_ge_numUsers := by norm_num }
  let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
  let e1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let c1 : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
  let c2 : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![2]
  let ch : ChannelParams dim :=
    { uePos := fun _ ↦ e0
      bsPos := e0
      dataGain := fun _ _ ↦ 1
      dataExponent := fun _ _ ↦ 1
      dataFading := fun _ _ ↦ c1
      fronthaulGain := fun _ ↦ 1
      fronthaulExponent := fun _ ↦ 1
      fronthaulFading := fun _ ↦ 0
      userNoiseVar := fun _ ↦ 1
      fronthaulNoiseVar := fun _ ↦ 1
      dataGain_pos := fun _ _ ↦ zero_lt_one
      dataExponent_pos := fun _ _ ↦ zero_lt_one
      fronthaulGain_pos := fun _ ↦ zero_lt_one
      fronthaulExponent_pos := fun _ ↦ zero_lt_one
      userNoiseVar_pos := fun _ ↦ zero_lt_one
      fronthaulNoiseVar_pos := fun _ ↦ zero_lt_one }
  let qos : QoSParams dim := { minSinr := fun _ ↦ 1, minSinr_pos := fun _ ↦ zero_lt_one }
  let traj : Trajectory dim := { initPos := fun _ ↦ e1, pos := fun _ _ ↦ e1 }
  let pol : BeamformingPolicy dim :=
    { dataBeam := fun l j _ ↦ if l = 0 ∧ j = 0 then c2 else if l = 1 ∧ j = 1 then c2 else 0
      fronthaulBeam := fun _ _ ↦ 0
      coop := fun l k ↦ if l = k then 1 else 0 }
  let sl : SlackVars dim :=
    { dataSlack := fun l k _ ↦ if l = k then 1 else 10
      fronthaulSlack := fun _ _ ↦ 1
      coopSlack := fun _ _ ↦ 0
      dataSlack_pos := fun l k _ ↦ by split_ifs <;> norm_num
      fronthaulSlack_pos := fun _ _ ↦ zero_lt_one
      coopSlack_lt_one := fun _ _ ↦ zero_lt_one }
  have hdist : ∀ l k t, ueDistance ch traj l k t = 1 := by
    intro l k t
    rw [ueDistance_def]
    have hsq : ‖e1 - e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e1, e0, Fin.sum_univ_three]
    have hnonneg : 0 ≤ ‖e1 - e0‖ := norm_nonneg _
    nlinarith
  have hinner_c1 : ‖⟪c1, c1⟫_ℂ‖ ^ 2 = 1 := by
    have h : ⟪c1, c1⟫_ℂ = 1 := by
      rw [PiLp.inner_apply]
      simp [c1]
    rw [h]
    norm_num
  have hinner_c2 : ‖⟪c1, c2⟫_ℂ‖ ^ 2 = 4 := by
    have h : ⟪c1, c2⟫_ℂ = 2 := by
      rw [PiLp.inner_apply]
      simp [c1, c2]
    rw [h]
    norm_num
  have hinner_0 : ‖⟪c1, (0 : EuclideanSpace ℂ (Fin 1))⟫_ℂ‖ ^ 2 = 0 := by simp
  refine ⟨dim, ch, qos, traj, pol, sl,
    fun l k t ↦ by rw [hdist l k t]; exact zero_lt_one, ?_, ?_, ?_⟩
  · intro k t
    fin_cases k <;> fin_cases t
    · change 1 + ∑ l : Fin 2,
          (∑ j : Fin 2,
            ‖⟪c1, if l = 0 ∧ j = 0 then c2 else if l = 1 ∧ j = 1 then c2 else 0⟫_ℂ‖ ^ 2) /
            (1 * (if l = (0 : Fin 2) then (1 : ℝ) else 10)) ≤
        ∑ l : Fin 2,
          (sinrMarginFactor qos 0 *
            ‖⟪c1, if l = 0 ∧ (0 : Fin 2) = 0 then c2
              else if l = 1 ∧ (0 : Fin 2) = 1 then c2 else 0⟫_ℂ‖ ^ 2) /
            (1 * (if l = (0 : Fin 2) then (1 : ℝ) else 10))
      rw [sinrMarginFactor_def]
      simp only [Fin.sum_univ_two, Fin.isValue, and_true, ↓reduceIte, zero_ne_one,
        one_ne_zero, and_false, hinner_c2, hinner_0, qos]
      norm_num
    · change 1 + ∑ l : Fin 2,
          (∑ j : Fin 2,
            ‖⟪c1, if l = 0 ∧ j = 0 then c2 else if l = 1 ∧ j = 1 then c2 else 0⟫_ℂ‖ ^ 2) /
            (1 * (if l = (1 : Fin 2) then (1 : ℝ) else 10)) ≤
        ∑ l : Fin 2,
          (sinrMarginFactor qos 1 *
            ‖⟪c1, if l = 0 ∧ (1 : Fin 2) = 0 then c2
              else if l = 1 ∧ (1 : Fin 2) = 1 then c2 else 0⟫_ℂ‖ ^ 2) /
            (1 * (if l = (1 : Fin 2) then (1 : ℝ) else 10))
      rw [sinrMarginFactor_def]
      simp only [Fin.sum_univ_two, Fin.isValue, and_true, ↓reduceIte, zero_ne_one,
        one_ne_zero, and_false, hinner_c2, hinner_0, qos]
      norm_num
  · intro l k t
    rw [hdist l k t]
    change (1 : ℝ)⁻¹ * (1 : ℝ) ^ (1 : ℝ) ≤ if l = k then 1 else 10
    split_ifs <;> norm_num
  · rw [satisfiesC5_iff]
    intro hc5
    have h0 := hc5 0 0
    rw [dataSinr_def] at h0
    simp only [dataLinkPower_def, hdist] at h0
    have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    change (1 : ℝ) ≤
        (∑ l : Fin 2, 1 * ‖⟪c1, if l = 0 ∧ (0 : Fin 2) = 0 then c2
          else if l = 1 ∧ (0 : Fin 2) = 1 then c2 else 0⟫_ℂ‖ ^ 2 / (1 : ℝ) ^ (1 : ℝ)) /
        (1 + ∑ l : Fin 2, ∑ j ∈ Finset.univ.erase (0 : Fin 2),
          1 * ‖⟪c1, if l = 0 ∧ j = 0 then c2
            else if l = 1 ∧ j = 1 then c2 else 0⟫_ℂ‖ ^ 2 / (1 : ℝ) ^ (1 : ℝ)) at h0
    rw [her0] at h0
    simp only [Fin.sum_univ_two, Finset.sum_singleton, Fin.isValue, and_true,
      ↓reduceIte, zero_ne_one, one_ne_zero, and_false, hinner_c2, hinner_0] at h0
    norm_num at h0

end Papers.arxiv_2001_11255
