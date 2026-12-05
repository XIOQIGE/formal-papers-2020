module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hieu Tran-Dinh, Sumit Gautam, Symeon
   Chatzinotas, Bjorn Ottersten, "Throughput Maximization for Wireless Communication systems
   with Backscatter- and Cache-assisted UAV Technology", arXiv:2011.07955 (v1),
   https://arxiv.org/abs/2011.07955. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07955.Formulation

/-!
# Dynamic Time-Splitting Subproblem for Linear Energy Harvesting

Formalization of Section III-A (`\mathcal{P}_1^{\boldsymbol{\tau}}`), Theorem 1
(Eq. (34)), and Appendix B (Eqs. (23)–(33), (B.1)–(B.3)) of `arXiv:2011.07955v1`
(`Main_Arxiv.tex`, lines 345–412 and 947–1002), proved under
standard Lean axioms.

## Main declarations

- **Harvested-energy coefficient & subproblem feasibility**: `chi1`, `chi1_def`, `chi1_nonneg`,
  `chi1_pos`, `lehHarvestedEnergy_eq_chi1_mul`, `IsP1TauFeasible`, `isP1TauFeasible_iff`,
  `isP1Feasible_iff_isP1TauFeasible`.
- **General-`N` KKT sufficiency**: `p1Tau_kkt_sufficient`.
- **Appendix B Lagrangian & case analysis**: `lagrangianF`, `lagrangianG`, `lagrangianH`,
  `lagrangianI`, `lagrangianJ`, `lagrangianP1Tau`, `stationarityP1Tau`,
  `IsP1TauComplementarySlackness`, `appendixB_lambda4_eq_zero`,
  `appendixB_case1_contradiction`, `appendixB_case2_lambda2_eq_neg_one`,
  `appendixB_case3_lambda1_formula`, `appendixB_case4_6_contradiction`,
  `appendixB_case8_lambda3_formula`.
- **Closed-form candidates & Theorem 1**: `dtsCacheRaw`, `dtsCacheCandidate`, `dtsLEHRaw`,
  `dtsLEHCandidate`, `dtsLEHRaw_nonneg`, `dtsLEHRaw_le_one`, `dtsLEHCandidate_eq_raw`,
  `dtsLEHRaw_slot_energy_eq`, `le_dtsLEHRaw_iff_slot_energy`, `dtsCacheRaw_cache_eq`,
  `optimalDTSLEHSlot`, `optimalDTSLEHSlot_def`, `theorem1_optimalDTSLEHSlot_isOptimal`,
  `theorem1_p1Tau_singleSlot_optimal`, `theorem1_constantChannel_multiSlot_optimal`.

## Source correspondence

Anchored to `Main_Arxiv.tex` (`arXiv:2011.07955v1`):
- Section III-A (Eq. (22), Eqs. (23)–(33)): `chi1` through
  `IsP1TauComplementarySlackness`, together with `p1Tau_kkt_sufficient`.
- Appendix B (Eqs. (B.1)–(B.3)):
  `appendixB_lambda4_eq_zero` through `appendixB_case8_lambda3_formula`.
- Theorem 1 (Eq. (34)): `dtsCacheRaw` through
  `theorem1_constantChannel_multiSlot_optimal`.

## Implementation notes

- Equations (22d) and (27) write `\tau_n` inside `\sum_{i=1}^n` and omit
  the slot index on `\chi_1`; `IsP1TauFeasible` uses `IsCumulativeLEHEnergyFeasible` over
  `i ∈ Finset.Iic n`, and `lagrangianI` uses slot-indexed `χ1 n`.
- Equations (23)–(29) aggregate scalar multipliers across slots;
  `p1Tau_kkt_sufficient` states the exact coordinate-wise KKT stationarity with suffix multiplier
  sum `∑ k ∈ Finset.Ici n, lam3 k`, while `lagrangianP1Tau` and `stationarityP1Tau` formalize
  the aggregated expressions Eqs. (23)–(29).

## Formalization notes

- Theorem 1 (Eq. (34), lines 402–409) presents Eqs. (34a) and
  (34b) as two candidate solutions and instructs selecting the one maximizing the
  objective of `\mathcal{P}_1^{\boldsymbol{\tau}}`; when `\bar{R}_u^n < \bar{R}_d^n`, both cache
  and energy constraints upper-bound `\tau_n`, so feasibility requires taking their minimum
  (`optimalDTSLEHSlot`).
- Appendix B (Eq. (B.1), line 968) divides `\sigma S` equally by `N` across slots and
  imposes slot-wise energy saturation, which is optimal for `N = 1` and slot-invariant channels
  (`theorem1_constantChannel_multiSlot_optimal`) whereas heterogeneous multi-slot horizons are
  governed by `p1Tau_kkt_sufficient`. See `README.md` (`## Formalization Notes`, Items 1–2).
-/

public section

namespace Papers.arxiv_2011_07955

section DTSSubproblem

/-- Available per-slot linear harvested energy coefficient at zero backscatter splitting. -/
noncomputable def chi1 (μ δt ω0 Ps α H : ℝ) (q ws : HorizPos) : ℝ :=
  μ * δt * ω0 * Ps / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2)

/-- Unfolding lemma for `chi1`. -/
theorem chi1_def (μ δt ω0 Ps α H : ℝ) (q ws : HorizPos) :
    chi1 μ δt ω0 Ps α H q ws = μ * δt * ω0 * Ps / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) := by rfl

/-- The harvested energy coefficient `chi1` is non-negative under non-negative physical
parameters. -/
theorem chi1_nonneg {μ δt ω0 Ps α H : ℝ} (hμ : 0 ≤ μ) (hδt : 0 ≤ δt) (hω0 : 0 ≤ ω0)
    (hPs : 0 ≤ Ps) (q ws : HorizPos) : 0 ≤ chi1 μ δt ω0 Ps α H q ws := by
  rw [chi1_def]
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hμ hδt) hω0) hPs)
    (Real.rpow_nonneg (by positivity) _)

/-- The harvested energy coefficient `chi1` is strictly positive when `μ, δt, ω0, Ps, H > 0`. -/
theorem chi1_pos {μ δt ω0 Ps α H : ℝ} (hμ : 0 < μ) (hδt : 0 < δt) (hω0 : 0 < ω0)
    (hPs : 0 < Ps) (hH : 0 < H) (q ws : HorizPos) : 0 < chi1 μ δt ω0 Ps α H q ws := by
  rw [chi1_def]
  have hsq : 0 < H ^ 2 + ‖q - ws‖ ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hH) (sq_nonneg _)
  exact div_pos (mul_pos (mul_pos (mul_pos hμ hδt) hω0) hPs) (Real.rpow_pos_of_pos hsq _)

/-- Expresses linear harvested energy `lehHarvestedEnergy` as `chi1 * (1 - τ)`. -/
theorem lehHarvestedEnergy_eq_chi1_mul (μ τ δt Ps ω0 α H : ℝ) (q ws : HorizPos) :
    lehHarvestedEnergy μ τ δt Ps ω0 α H q ws = chi1 μ δt ω0 Ps α H q ws * (1 - τ) := by
  rw [lehHarvestedEnergy_def, chi1_def]
  ring

/-- Feasibility predicate for the dynamic time-splitting subproblem given fixed active-slot
trajectory `q` and backscatter ratios `η`. -/
def IsP1TauFeasible {N : ℕ} (B δt ω0 Θ Ps Pc μ α H σ S : ℝ) (ws wd : HorizPos)
    (q : Fin N → HorizPos) (η τ : Fin N → ℝ) : Prop :=
  IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ η q ∧
    IsDemandFeasible B δt Θ Ps α H S ws wd τ η q ∧
    IsCumulativeLEHEnergyFeasible τ q δt Pc μ Ps ω0 α H ws ∧
    IsDTSBoxFeasible τ

/-- Characterization of `IsP1TauFeasible`. -/
@[simp, grind =]
theorem isP1TauFeasible_iff {N : ℕ} (B δt ω0 Θ Ps Pc μ α H σ S : ℝ) (ws wd : HorizPos)
    (q : Fin N → HorizPos) (η τ : Fin N → ℝ) :
    IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd q η τ ↔
      IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ η q ∧
        IsDemandFeasible B δt Θ Ps α H S ws wd τ η q ∧
        IsCumulativeLEHEnergyFeasible τ q δt Pc μ Ps ω0 α H ws ∧
        IsDTSBoxFeasible τ := Iff.rfl

/-- Bridge relating full `IsP1Feasible` to the DTS subproblem predicate `IsP1TauFeasible`. -/
theorem isP1Feasible_iff_isP1TauFeasible {N : ℕ} (B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (q : Fin (N + 1) → HorizPos) (η τ : Fin N → ℝ) :
    IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF q η τ ↔
      IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd (activeSlotPos q) η τ ∧
        IsTrajectoryFeasible q qI qF Vmax δt ∧ IsBackscatterBoxFeasible ηmax η := by
  rw [isP1Feasible_iff, isP1TauFeasible_iff]
  tauto

private lemma sum_mul_Iic_eq_sum_Ici_mul {N : ℕ} (a f : Fin N → ℝ) :
    ∑ k : Fin N, a k * ∑ i ∈ Finset.Iic k, f i =
      ∑ i : Fin N, (∑ k ∈ Finset.Ici i, a k) * f i := by
  calc
    ∑ k : Fin N, a k * ∑ i ∈ Finset.Iic k, f i
        = ∑ k : Fin N, ∑ i ∈ Finset.Iic k, a k * f i :=
      Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum ..
    _ = ∑ k : Fin N, ∑ i : Fin N, (if i ≤ k then a k * f i else 0) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp [Finset.mem_Iic]
    _ = ∑ i : Fin N, ∑ k : Fin N, (if i ≤ k then a k * f i else 0) := Finset.sum_comm
    _ = ∑ i : Fin N, ∑ k ∈ Finset.Ici i, a k * f i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp [Finset.mem_Ici]
    _ = ∑ i : Fin N, (∑ k ∈ Finset.Ici i, a k) * f i :=
      Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul ..).symm

/-- General-`N` KKT sufficiency for the linear DTS subproblem: any feasible schedule `τStar`
admitting non-negative dual multipliers satisfying complementary slackness and per-slot
stationarity is feasible and maximizes `totalThroughput` over all `IsP1TauFeasible` schedules. -/
theorem p1Tau_kkt_sufficient {N : ℕ} {B δt ω0 Θ Ps Pc μ α H σ S : ℝ}
    {ws wd : HorizPos} {q : Fin N → HorizPos} {η τStar : Fin N → ℝ}
    (hStar : IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd q η τStar)
    {lam1 lam2 : ℝ} {lam3 lam0 lam4 : Fin N → ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hlam3 : ∀ n, 0 ≤ lam3 n) (hlam0 : ∀ n, 0 ≤ lam0 n) (hlam4 : ∀ n, 0 ≤ lam4 n)
    (hcs1 : lam1 * (totalUplinkData B δt ω0 Ps α H ws τStar q + σ * S -
      totalThroughput B δt Θ Ps α H ws wd τStar η q) = 0)
    (hcs2 : lam2 * (totalThroughput B δt Θ Ps α H ws wd τStar η q - S) = 0)
    (hcs3 : ∀ n : Fin N,
      lam3 n * ∑ i ∈ Finset.Iic n,
        (chi1 μ δt ω0 Ps α H (q i) ws * (1 - τStar i) - τStar i * δt * Pc) = 0)
    (hcs0 : ∀ n : Fin N, lam0 n * τStar n = 0)
    (hcs4 : ∀ n : Fin N, lam4 n * (1 - τStar n) = 0)
    (hstat : ∀ n : Fin N,
      let Rd := approxRateDest B Θ (η n) Ps α H (q n) ws wd
      let Ru := approxRateUB B ω0 Ps α H (q n) ws
      let χ1 := chi1 μ δt ω0 Ps α H (q n) ws
      δt * Rd + lam1 * (δt * Ru - δt * Rd) + lam2 * δt * Rd -
        (∑ k ∈ Finset.Ici n, lam3 k) * (χ1 + δt * Pc) + lam0 n - lam4 n = 0) :
    IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd q η τStar ∧
      ∀ τ : Fin N → ℝ, IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd q η τ →
        totalThroughput B δt Θ Ps α H ws wd τ η q ≤
          totalThroughput B δt Θ Ps α H ws wd τStar η q := by
  refine ⟨hStar, fun τ hτ ↦ ?_⟩
  let Rd : Fin N → ℝ := fun n ↦ approxRateDest B Θ (η n) Ps α H (q n) ws wd
  let Ru : Fin N → ℝ := fun n ↦ approxRateUB B ω0 Ps α H (q n) ws
  let χ1 : Fin N → ℝ := fun n ↦ chi1 μ δt ω0 Ps α H (q n) ws
  let G : (Fin N → ℝ) → ℝ := fun t ↦
    totalUplinkData B δt ω0 Ps α H ws t q + σ * S - totalThroughput B δt Θ Ps α H ws wd t η q
  let Hfun : (Fin N → ℝ) → ℝ := fun t ↦ totalThroughput B δt Θ Ps α H ws wd t η q - S
  let Ifun : (Fin N → ℝ) → Fin N → ℝ := fun t n ↦
    ∑ i ∈ Finset.Iic n, (χ1 i * (1 - t i) - t i * δt * Pc)
  let L : (Fin N → ℝ) → ℝ := fun t ↦
    totalThroughput B δt Θ Ps α H ws wd t η q + lam1 * G t + lam2 * Hfun t +
      ∑ n : Fin N, lam3 n * Ifun t n + ∑ n : Fin N, lam0 n * t n +
      ∑ n : Fin N, lam4 n * (1 - t n)
  rw [isP1TauFeasible_iff] at hτ
  rcases hτ with ⟨hτ_cache, hτ_dem, hτ_eng, hτ_box⟩
  rw [isCacheFeasible_iff] at hτ_cache
  rw [isDemandFeasible_iff] at hτ_dem
  rw [isCumulativeLEHEnergyFeasible_iff] at hτ_eng
  rw [isDTSBoxFeasible_iff] at hτ_box
  have hG_nn : 0 ≤ G τ := sub_nonneg.mpr hτ_cache
  have hH_nn : 0 ≤ Hfun τ := sub_nonneg.mpr hτ_dem
  have hI_nn : ∀ n : Fin N, 0 ≤ Ifun τ n := by
    intro n
    have hn := hτ_eng n
    simp_rw [backcomEnergyConsumption_def, lehHarvestedEnergy_eq_chi1_mul] at hn
    dsimp [Ifun, χ1]
    rw [Finset.sum_sub_distrib]
    exact sub_nonneg.mpr hn
  have hL_ge : totalThroughput B δt Θ Ps α H ws wd τ η q ≤ L τ := by
    have h1 : 0 ≤ lam1 * G τ := mul_nonneg hlam1 hG_nn
    have h2 : 0 ≤ lam2 * Hfun τ := mul_nonneg hlam2 hH_nn
    have h3 : 0 ≤ ∑ n : Fin N, lam3 n * Ifun τ n :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg (hlam3 n) (hI_nn n)
    have h0 : 0 ≤ ∑ n : Fin N, lam0 n * τ n :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg (hlam0 n) (hτ_box n).1
    have h4 : 0 ≤ ∑ n : Fin N, lam4 n * (1 - τ n) :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg (hlam4 n) (sub_nonneg.mpr (hτ_box n).2)
    dsimp [L]
    linarith
  have hL_star : L τStar = totalThroughput B δt Θ Ps α H ws wd τStar η q := by
    have h3 : ∑ n : Fin N, lam3 n * Ifun τStar n = 0 :=
      Finset.sum_eq_zero fun n _ ↦ hcs3 n
    have h0 : ∑ n : Fin N, lam0 n * τStar n = 0 := Finset.sum_eq_zero fun n _ ↦ hcs0 n
    have h4 : ∑ n : Fin N, lam4 n * (1 - τStar n) = 0 := Finset.sum_eq_zero fun n _ ↦ hcs4 n
    dsimp [L, G, Hfun, Ifun] at *
    linarith [hcs1, hcs2, h3, h0, h4]
  have hL_diff : L τ - L τStar = 0 := by
    have hF_diff :
        totalThroughput B δt Θ Ps α H ws wd τ η q -
            totalThroughput B δt Θ Ps α H ws wd τStar η q =
          ∑ n : Fin N, (τ n - τStar n) * (δt * Rd n) := by
      rw [totalThroughput_eq_sum_approxRateDest, totalThroughput_eq_sum_approxRateDest,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [Rd]
      ring
    have hG_diff :
        lam1 * G τ - lam1 * G τStar =
          ∑ n : Fin N, (τ n - τStar n) * (lam1 * (δt * Ru n - δt * Rd n)) := by
      have h_inner : G τ - G τStar = ∑ n : Fin N, (τ n - τStar n) * (δt * Ru n - δt * Rd n) := by
        dsimp [G]
        rw [totalUplinkData_eq_sum_approxRateUB, totalUplinkData_eq_sum_approxRateUB,
          totalThroughput_eq_sum_approxRateDest, totalThroughput_eq_sum_approxRateDest]
        have h_eq :
            (∑ n : Fin N, τ n * δt * Ru n + σ * S - ∑ n : Fin N, τ n * δt * Rd n) -
              (∑ n : Fin N, τStar n * δt * Ru n + σ * S -
                ∑ n : Fin N, τStar n * δt * Rd n) =
              ∑ n : Fin N, (τ n * δt * Ru n - τStar n * δt * Ru n) -
                ∑ n : Fin N, (τ n * δt * Rd n - τStar n * δt * Rd n) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          ring
        rw [h_eq, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp [Rd, Ru]
        ring
      rw [← mul_sub, h_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    have hH_diff :
        lam2 * Hfun τ - lam2 * Hfun τStar =
          ∑ n : Fin N, (τ n - τStar n) * (lam2 * δt * Rd n) := by
      have h_inner : Hfun τ - Hfun τStar = ∑ n : Fin N, (τ n - τStar n) * (δt * Rd n) := by
        dsimp [Hfun]
        have hsub :
            (totalThroughput B δt Θ Ps α H ws wd τ η q - S) -
              (totalThroughput B δt Θ Ps α H ws wd τStar η q - S) =
              totalThroughput B δt Θ Ps α H ws wd τ η q -
                totalThroughput B δt Θ Ps α H ws wd τStar η q := by ring
        rw [hsub, hF_diff]
      rw [← mul_sub, h_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    have hI_diff :
        (∑ n : Fin N, lam3 n * Ifun τ n) - (∑ n : Fin N, lam3 n * Ifun τStar n) =
          ∑ n : Fin N, (τ n - τStar n) * -((∑ k ∈ Finset.Ici n, lam3 k) * (χ1 n + δt * Pc)) := by
      rw [← Finset.sum_sub_distrib]
      have h_sub :
          ∑ k : Fin N, (lam3 k * Ifun τ k - lam3 k * Ifun τStar k) =
            ∑ k : Fin N, lam3 k * ∑ i ∈ Finset.Iic k, -((τ i - τStar i) * (χ1 i + δt * Pc)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_sub]
        congr 1
        dsimp [Ifun]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h_sub, sum_mul_Iic_eq_sum_Ici_mul]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    have h0_diff :
        (∑ n : Fin N, lam0 n * τ n) - (∑ n : Fin N, lam0 n * τStar n) =
          ∑ n : Fin N, (τ n - τStar n) * lam0 n := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    have h4_diff :
        (∑ n : Fin N, lam4 n * (1 - τ n)) - (∑ n : Fin N, lam4 n * (1 - τStar n)) =
          ∑ n : Fin N, (τ n - τStar n) * (-lam4 n) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    have hsum0 :
        ∑ n : Fin N, (τ n - τStar n) *
          (δt * Rd n + lam1 * (δt * Ru n - δt * Rd n) + lam2 * δt * Rd n -
            (∑ k ∈ Finset.Ici n, lam3 k) * (χ1 n + δt * Pc) + lam0 n - lam4 n) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [show δt * Rd n + lam1 * (δt * Ru n - δt * Rd n) + lam2 * δt * Rd n -
          (∑ k ∈ Finset.Ici n, lam3 k) * (χ1 n + δt * Pc) + lam0 n - lam4 n = 0 from hstat n,
        mul_zero]
    dsimp [L]
    have hsplit :
        (totalThroughput B δt Θ Ps α H ws wd τ η q + lam1 * G τ + lam2 * Hfun τ +
            ∑ n : Fin N, lam3 n * Ifun τ n + ∑ n : Fin N, lam0 n * τ n +
            ∑ n : Fin N, lam4 n * (1 - τ n)) -
          (totalThroughput B δt Θ Ps α H ws wd τStar η q + lam1 * G τStar + lam2 * Hfun τStar +
            ∑ n : Fin N, lam3 n * Ifun τStar n + ∑ n : Fin N, lam0 n * τStar n +
            ∑ n : Fin N, lam4 n * (1 - τStar n)) =
          (totalThroughput B δt Θ Ps α H ws wd τ η q -
              totalThroughput B δt Θ Ps α H ws wd τStar η q) +
            (lam1 * G τ - lam1 * G τStar) + (lam2 * Hfun τ - lam2 * Hfun τStar) +
            ((∑ n : Fin N, lam3 n * Ifun τ n) - (∑ n : Fin N, lam3 n * Ifun τStar n)) +
            ((∑ n : Fin N, lam0 n * τ n) - (∑ n : Fin N, lam0 n * τStar n)) +
            ((∑ n : Fin N, lam4 n * (1 - τ n)) - (∑ n : Fin N, lam4 n * (1 - τStar n))) := by
      ring
    rw [hsplit, hF_diff, hG_diff, hH_diff, hI_diff, h0_diff, h4_diff, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    rw [← hsum0]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  linarith

section AppendixBLagrangian

/-- Objective functional `F(τ) = ∑ n, τ n * δt * Rd n` in the Lagrangian of `P₁^τ`. -/
noncomputable def lagrangianF {N : ℕ} (δt : ℝ) (Rd τ : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, τ n * δt * Rd n

/-- Unfolding lemma for `lagrangianF`. -/
theorem lagrangianF_def {N : ℕ} (δt : ℝ) (Rd τ : Fin N → ℝ) :
    lagrangianF δt Rd τ = ∑ n : Fin N, τ n * δt * Rd n := by rfl

/-- Cache-constraint functional `G(τ)` in the Lagrangian of `P₁^τ`. -/
noncomputable def lagrangianG {N : ℕ} (δt σ S : ℝ) (Rd Ru τ : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, τ n * δt * Ru n + σ * S - ∑ n : Fin N, τ n * δt * Rd n

/-- Unfolding lemma for `lagrangianG`. -/
theorem lagrangianG_def {N : ℕ} (δt σ S : ℝ) (Rd Ru τ : Fin N → ℝ) :
    lagrangianG δt σ S Rd Ru τ =
      ∑ n : Fin N, τ n * δt * Ru n + σ * S - ∑ n : Fin N, τ n * δt * Rd n := by rfl

/-- Demand-constraint functional `H(τ)` in the Lagrangian of `P₁^τ`. -/
noncomputable def lagrangianH {N : ℕ} (δt S : ℝ) (Rd τ : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, τ n * δt * Rd n - S

/-- Unfolding lemma for `lagrangianH`. -/
theorem lagrangianH_def {N : ℕ} (δt S : ℝ) (Rd τ : Fin N → ℝ) :
    lagrangianH δt S Rd τ = ∑ n : Fin N, τ n * δt * Rd n - S := by rfl

/-- Energy-constraint functional `I(τ)` in the Lagrangian of `P₁^τ`. -/
noncomputable def lagrangianI {N : ℕ} (δt Pc : ℝ) (χ1 τ : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, χ1 n * (1 - τ n) - ∑ n : Fin N, τ n * δt * Pc

/-- Unfolding lemma for `lagrangianI`. -/
theorem lagrangianI_def {N : ℕ} (δt Pc : ℝ) (χ1 τ : Fin N → ℝ) :
    lagrangianI δt Pc χ1 τ =
      ∑ n : Fin N, χ1 n * (1 - τ n) - ∑ n : Fin N, τ n * δt * Pc := by rfl

/-- Upper box-constraint residual `J(τ) = ∑ n, (1 - τ n)` in the Lagrangian of `P₁^τ`. -/
noncomputable def lagrangianJ {N : ℕ} (τ : Fin N → ℝ) : ℝ := ∑ n : Fin N, (1 - τ n)

/-- Unfolding lemma for `lagrangianJ`. -/
theorem lagrangianJ_def {N : ℕ} (τ : Fin N → ℝ) :
    lagrangianJ τ = ∑ n : Fin N, (1 - τ n) := by rfl

/-- Full Lagrangian `L(τ, lam1, lam2, lam3, lam4)` for the DTS subproblem `P₁^τ`. -/
noncomputable def lagrangianP1Tau {N : ℕ} (δt Pc σ S : ℝ) (Rd Ru χ1 τ : Fin N → ℝ)
    (lam1 lam2 lam3 lam4 : ℝ) : ℝ :=
  lagrangianF δt Rd τ + lam1 * lagrangianG δt σ S Rd Ru τ + lam2 * lagrangianH δt S Rd τ +
    lam3 * lagrangianI δt Pc χ1 τ + lam4 * lagrangianJ τ

/-- Unfolding lemma for `lagrangianP1Tau`. -/
theorem lagrangianP1Tau_def {N : ℕ} (δt Pc σ S : ℝ) (Rd Ru χ1 τ : Fin N → ℝ)
    (lam1 lam2 lam3 lam4 : ℝ) :
    lagrangianP1Tau δt Pc σ S Rd Ru χ1 τ lam1 lam2 lam3 lam4 =
      lagrangianF δt Rd τ + lam1 * lagrangianG δt σ S Rd Ru τ + lam2 * lagrangianH δt S Rd τ +
        lam3 * lagrangianI δt Pc χ1 τ + lam4 * lagrangianJ τ := by rfl

/-- Aggregated KKT stationarity derivative expression for `P₁^τ`. -/
noncomputable def stationarityP1Tau {N : ℕ} (δt Pc : ℝ) (Rd Ru χ1 : Fin N → ℝ)
    (lam1 lam2 lam3 lam4 : ℝ) : ℝ :=
  ∑ n : Fin N, δt * Rd n + lam1 * (∑ n : Fin N, δt * Ru n - ∑ n : Fin N, δt * Rd n) +
    lam2 * ∑ n : Fin N, δt * Rd n - lam3 * (∑ n : Fin N, χ1 n + ∑ _ : Fin N, δt * Pc) - lam4

/-- Unfolding lemma for `stationarityP1Tau`. -/
theorem stationarityP1Tau_def {N : ℕ} (δt Pc : ℝ) (Rd Ru χ1 : Fin N → ℝ)
    (lam1 lam2 lam3 lam4 : ℝ) :
    stationarityP1Tau δt Pc Rd Ru χ1 lam1 lam2 lam3 lam4 =
      ∑ n : Fin N, δt * Rd n + lam1 * (∑ n : Fin N, δt * Ru n - ∑ n : Fin N, δt * Rd n) +
        lam2 * ∑ n : Fin N, δt * Rd n -
        lam3 * (∑ n : Fin N, χ1 n + ∑ _ : Fin N, δt * Pc) - lam4 := by rfl

/-- Complementary slackness conditions for the scalar dual variables `(lam1, lam2, lam3, lam4)`
of `P₁^τ`. -/
def IsP1TauComplementarySlackness {N : ℕ} (δt Pc σ S : ℝ) (Rd Ru χ1 τ : Fin N → ℝ)
    (lam1 lam2 lam3 lam4 : ℝ) : Prop :=
  lam1 * lagrangianG δt σ S Rd Ru τ = 0 ∧ lam2 * lagrangianH δt S Rd τ = 0 ∧
    lam3 * lagrangianI δt Pc χ1 τ = 0 ∧ lam4 * lagrangianJ τ = 0

/-- Characterization of `IsP1TauComplementarySlackness`. -/
@[simp, grind =]
theorem isP1TauComplementarySlackness_iff {N : ℕ} (δt Pc σ S : ℝ) (Rd Ru χ1 τ : Fin N → ℝ)
    (lam1 lam2 lam3 lam4 : ℝ) :
    IsP1TauComplementarySlackness δt Pc σ S Rd Ru χ1 τ lam1 lam2 lam3 lam4 ↔
      lam1 * lagrangianG δt σ S Rd Ru τ = 0 ∧ lam2 * lagrangianH δt S Rd τ = 0 ∧
        lam3 * lagrangianI δt Pc χ1 τ = 0 ∧ lam4 * lagrangianJ τ = 0 := Iff.rfl

/-- Dual variable `lam4` must vanish whenever `N ≠ 0`, `0 < δt`, `0 < Pc`, `τ n ≤ 1`, and
`0 ≤ lagrangianI δt Pc χ1 τ`. -/
theorem appendixB_lambda4_eq_zero {N : ℕ} (hN : N ≠ 0) {δt Pc : ℝ} (hδt : 0 < δt)
    (hPc : 0 < Pc) {χ1 τ : Fin N → ℝ} (hτ : ∀ n, τ n ≤ 1)
    (hI : 0 ≤ lagrangianI δt Pc χ1 τ) {lam4 : ℝ} (hcs : lam4 * lagrangianJ τ = 0) :
    lam4 = 0 := by
  rcases mul_eq_zero.mp hcs with rfl | hJ
  · rfl
  · exfalso
    have h1τ : ∀ n : Fin N, 0 ≤ 1 - τ n := fun n ↦ sub_nonneg.mpr (hτ n)
    have hτ1 : ∀ n : Fin N, τ n = 1 := by
      intro n
      have h0 : 1 - τ n = 0 := by
        rw [lagrangianJ_def] at hJ
        exact Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ h1τ i) |>.mp hJ n (Finset.mem_univ n)
      linarith
    rw [lagrangianI_def] at hI
    have hsum_eq : ∑ n : Fin N, χ1 n * (1 - τ n) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by rw [hτ1 n, sub_self, mul_zero]
    have hcons : ∑ n : Fin N, τ n * δt * Pc = (N : ℝ) * (δt * Pc) := by
      simp_rw [hτ1, one_mul]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_eq, hcons, zero_sub] at hI
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hprod_pos : 0 < (N : ℝ) * (δt * Pc) := mul_pos hN_pos (mul_pos hδt hPc)
    linarith

/-- KKT Case I: if all four dual multipliers vanish and total downlink rate is positive,
stationarity yields a contradiction. -/
theorem appendixB_case1_contradiction {N : ℕ} {δt Pc : ℝ} {Rd Ru χ1 : Fin N → ℝ}
    {lam1 lam2 lam3 lam4 : ℝ} (h1 : lam1 = 0) (h2 : lam2 = 0) (h3 : lam3 = 0) (h4 : lam4 = 0)
    (hstat : stationarityP1Tau δt Pc Rd Ru χ1 lam1 lam2 lam3 lam4 = 0)
    (hpos : 0 < ∑ n : Fin N, δt * Rd n) : False := by
  rw [stationarityP1Tau_def, h1, h2, h3, h4] at hstat
  linarith

/-- KKT Case II: if `lam1 = lam3 = lam4 = 0` and total downlink rate is nonzero, stationarity
forces `lam2 = -1`. -/
theorem appendixB_case2_lambda2_eq_neg_one {N : ℕ} {δt Pc : ℝ} {Rd Ru χ1 : Fin N → ℝ}
    {lam1 lam2 lam3 lam4 : ℝ} (h1 : lam1 = 0) (h3 : lam3 = 0) (h4 : lam4 = 0)
    (hstat : stationarityP1Tau δt Pc Rd Ru χ1 lam1 lam2 lam3 lam4 = 0)
    (hne : ∑ n : Fin N, δt * Rd n ≠ 0) : lam2 = -1 := by
  rw [stationarityP1Tau_def, h1, h3, h4] at hstat
  have hmul : (1 + lam2) * ∑ n : Fin N, δt * Rd n = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h | h
  · linarith
  · exact absurd h hne

/-- KKT Case III: if `lam2 = lam3 = lam4 = 0` and `∑ n, δt * Rd n ≠ ∑ n, δt * Ru n`,
stationarity yields the closed-form formula for `lam1`. -/
theorem appendixB_case3_lambda1_formula {N : ℕ} {δt Pc : ℝ} {Rd Ru χ1 : Fin N → ℝ}
    {lam1 lam2 lam3 lam4 : ℝ} (h2 : lam2 = 0) (h3 : lam3 = 0) (h4 : lam4 = 0)
    (hstat : stationarityP1Tau δt Pc Rd Ru χ1 lam1 lam2 lam3 lam4 = 0)
    (hne : ∑ n : Fin N, δt * Rd n - ∑ n : Fin N, δt * Ru n ≠ 0) :
    lam1 = (∑ n : Fin N, δt * Rd n) / (∑ n : Fin N, δt * Rd n - ∑ n : Fin N, δt * Ru n) := by
  rw [stationarityP1Tau_def, h2, h3, h4] at hstat
  rw [eq_div_iff hne]
  linarith

/-- KKT Cases IV–VI (and VII): when the three constant-slot boundary ratios are pairwise
distinct, no constant `τ` simultaneously saturates any two of `lagrangianG`, `lagrangianH`,
and `lagrangianI`. -/
theorem appendixB_case4_6_contradiction {N : ℕ} (hN : N ≠ 0)
    {δt Pc σ S χ1 Rd Ru τ : ℝ} (hδt : δt ≠ 0) (hRd : Rd ≠ 0)
    (hdiff : Rd - Ru ≠ 0) (hden : χ1 + δt * Pc ≠ 0)
    (hHG : S / (N * δt * Rd) ≠ σ * S / (N * δt * (Rd - Ru)))
    (hHI : S / (N * δt * Rd) ≠ χ1 / (χ1 + δt * Pc))
    (hGI : σ * S / (N * δt * (Rd - Ru)) ≠ χ1 / (χ1 + δt * Pc)) :
    let τVec : Fin N → ℝ := fun _ ↦ τ
    let RdVec : Fin N → ℝ := fun _ ↦ Rd
    let RuVec : Fin N → ℝ := fun _ ↦ Ru
    let χ1Vec : Fin N → ℝ := fun _ ↦ χ1
    ¬ (lagrangianH δt S RdVec τVec = 0 ∧ lagrangianI δt Pc χ1Vec τVec = 0) ∧
      ¬ (lagrangianG δt σ S RdVec RuVec τVec = 0 ∧ lagrangianI δt Pc χ1Vec τVec = 0) ∧
      ¬ (lagrangianG δt σ S RdVec RuVec τVec = 0 ∧ lagrangianH δt S RdVec τVec = 0) := by
  intro τVec RdVec RuVec χ1Vec
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hH_eq : lagrangianH δt S RdVec τVec = 0 → τ = S / (N * δt * Rd) := by
    intro hH
    rw [lagrangianH_def] at hH
    dsimp only [τVec, RdVec] at hH
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hH
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hN_ne hδt) hRd)]
    linarith
  have hG_eq : lagrangianG δt σ S RdVec RuVec τVec = 0 → τ = σ * S / (N * δt * (Rd - Ru)) := by
    intro hG
    rw [lagrangianG_def] at hG
    dsimp only [τVec, RdVec, RuVec] at hG
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hG
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hN_ne hδt) hdiff)]
    linarith
  have hI_eq : lagrangianI δt Pc χ1Vec τVec = 0 → τ = χ1 / (χ1 + δt * Pc) := by
    intro hI
    rw [lagrangianI_def] at hI
    dsimp only [τVec, χ1Vec] at hI
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hI
    have hmul : (N : ℝ) * (χ1 - τ * (χ1 + δt * Pc)) = 0 := by linarith
    have hzero : χ1 - τ * (χ1 + δt * Pc) = 0 := (mul_eq_zero.mp hmul).resolve_left hN_ne
    rw [eq_div_iff hden]
    linarith
  refine ⟨fun ⟨hH, hI⟩ ↦ hHI ((hH_eq hH).symm.trans (hI_eq hI)),
    fun ⟨hG, hI⟩ ↦ hGI ((hG_eq hG).symm.trans (hI_eq hI)),
    fun ⟨hG, hH⟩ ↦ hHG ((hH_eq hH).symm.trans (hG_eq hG))⟩

/-- KKT Case VIII: if `lam1 = lam2 = lam4 = 0` and `∑ n, χ1 n + ∑ _, δt * Pc ≠ 0`, stationarity
yields the closed-form formula for `lam3`. -/
theorem appendixB_case8_lambda3_formula {N : ℕ} {δt Pc : ℝ} {Rd Ru χ1 : Fin N → ℝ}
    {lam1 lam2 lam3 lam4 : ℝ} (h1 : lam1 = 0) (h2 : lam2 = 0) (h4 : lam4 = 0)
    (hstat : stationarityP1Tau δt Pc Rd Ru χ1 lam1 lam2 lam3 lam4 = 0)
    (hne : ∑ n : Fin N, χ1 n + ∑ _ : Fin N, δt * Pc ≠ 0) :
    lam3 = (∑ n : Fin N, δt * Rd n) / (∑ n : Fin N, χ1 n + ∑ _ : Fin N, δt * Pc) := by
  rw [stationarityP1Tau_def, h1, h2, h4] at hstat
  rw [eq_div_iff hne]
  linarith

end AppendixBLagrangian

section CandidatesAndOptimality

/-- Unclipped cache-saturation DTS ratio `σ * S / (N * δt * (Rd - Ru))`. -/
noncomputable def dtsCacheRaw (σ S : ℝ) (N : ℕ) (δt Rd Ru : ℝ) : ℝ :=
  σ * S / (N * δt * (Rd - Ru))

/-- Unfolding lemma for `dtsCacheRaw`. -/
theorem dtsCacheRaw_def (σ S : ℝ) (N : ℕ) (δt Rd Ru : ℝ) :
    dtsCacheRaw σ S N δt Rd Ru = σ * S / (N * δt * (Rd - Ru)) := by rfl

/-- Clipped cache-saturation DTS ratio `[σ * S / (N * δt * (Rd - Ru))]_0^1`. -/
noncomputable def dtsCacheCandidate (σ S : ℝ) (N : ℕ) (δt Rd Ru : ℝ) : ℝ :=
  clipInterval 0 1 (dtsCacheRaw σ S N δt Rd Ru)

/-- Unfolding lemma for `dtsCacheCandidate`. -/
theorem dtsCacheCandidate_def (σ S : ℝ) (N : ℕ) (δt Rd Ru : ℝ) :
    dtsCacheCandidate σ S N δt Rd Ru = clipInterval 0 1 (dtsCacheRaw σ S N δt Rd Ru) := by rfl

/-- Unclipped LEH-saturation DTS ratio `χ1 / (χ1 + δt * Pc)`. -/
noncomputable def dtsLEHRaw (χ1 δt Pc : ℝ) : ℝ := χ1 / (χ1 + δt * Pc)

/-- Unfolding lemma for `dtsLEHRaw`. -/
theorem dtsLEHRaw_def (χ1 δt Pc : ℝ) : dtsLEHRaw χ1 δt Pc = χ1 / (χ1 + δt * Pc) := by rfl

/-- Clipped LEH-saturation DTS ratio `[χ1 / (χ1 + δt * Pc)]_0^1`. -/
noncomputable def dtsLEHCandidate (χ1 δt Pc : ℝ) : ℝ := clipInterval 0 1 (dtsLEHRaw χ1 δt Pc)

/-- Unfolding lemma for `dtsLEHCandidate`. -/
theorem dtsLEHCandidate_def (χ1 δt Pc : ℝ) :
    dtsLEHCandidate χ1 δt Pc = clipInterval 0 1 (dtsLEHRaw χ1 δt Pc) := by rfl

/-- The unclipped LEH-saturation DTS ratio is non-negative when `0 ≤ χ1` and `0 ≤ δt * Pc`. -/
theorem dtsLEHRaw_nonneg {χ1 δt Pc : ℝ} (hχ1 : 0 ≤ χ1) (hPc : 0 ≤ δt * Pc) :
    0 ≤ dtsLEHRaw χ1 δt Pc := by
  rw [dtsLEHRaw_def]
  exact div_nonneg hχ1 (add_nonneg hχ1 hPc)

/-- The unclipped LEH-saturation DTS ratio is at most `1` when `0 ≤ χ1` and `0 ≤ δt * Pc`. -/
theorem dtsLEHRaw_le_one {χ1 δt Pc : ℝ} (hχ1 : 0 ≤ χ1) (hPc : 0 ≤ δt * Pc) :
    dtsLEHRaw χ1 δt Pc ≤ 1 := by
  rw [dtsLEHRaw_def]
  rcases eq_or_lt_of_le (add_nonneg hχ1 hPc) with hzero | hpos
  · simp [← hzero]
  · exact (div_le_one hpos).mpr (le_add_of_nonneg_right hPc)

/-- The clipped LEH-saturation DTS candidate coincides with `dtsLEHRaw` inside `[0, 1]`. -/
theorem dtsLEHCandidate_eq_raw {χ1 δt Pc : ℝ} (hχ1 : 0 ≤ χ1) (hPc : 0 ≤ δt * Pc) :
    dtsLEHCandidate χ1 δt Pc = dtsLEHRaw χ1 δt Pc := by
  rw [dtsLEHCandidate_def]
  exact clipInterval_eq_self (dtsLEHRaw_nonneg hχ1 hPc) (dtsLEHRaw_le_one hχ1 hPc)

/-- At `τ = dtsLEHRaw χ1 δt Pc`, slot consumption equals slot harvested energy. -/
theorem dtsLEHRaw_slot_energy_eq {χ1 δt Pc : ℝ} (hpos : 0 < χ1 + δt * Pc) :
    dtsLEHRaw χ1 δt Pc * (δt * Pc) = χ1 * (1 - dtsLEHRaw χ1 δt Pc) := by
  rw [dtsLEHRaw_def]
  field_simp [hpos.ne']
  ring

/-- A DTS ratio `τ` satisfies the slot energy constraint iff `τ ≤ dtsLEHRaw χ1 δt Pc`. -/
theorem le_dtsLEHRaw_iff_slot_energy {χ1 δt Pc τ : ℝ} (hpos : 0 < χ1 + δt * Pc) :
    τ * (δt * Pc) ≤ χ1 * (1 - τ) ↔ τ ≤ dtsLEHRaw χ1 δt Pc := by
  rw [dtsLEHRaw_def, le_div_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- Across `N` slots with `N ≠ 0`, `δt ≠ 0`, and `Ru n < Rd n`, `dtsCacheRaw` saturates the
cache constraint with equality. -/
theorem dtsCacheRaw_cache_eq {σ S : ℝ} {N : ℕ} (hN : N ≠ 0) {δt : ℝ} (hδt : δt ≠ 0)
    {Rd Ru : Fin N → ℝ} (hR : ∀ n : Fin N, Ru n < Rd n) :
    ∑ n : Fin N, dtsCacheRaw σ S N δt (Rd n) (Ru n) * δt * (Rd n - Ru n) = σ * S := by
  have h_term : ∀ n : Fin N,
      dtsCacheRaw σ S N δt (Rd n) (Ru n) * δt * (Rd n - Ru n) = σ * S / N := by
    intro n
    have hdiff : Rd n - Ru n ≠ 0 := sub_ne_zero.mpr (hR n).ne'
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [dtsCacheRaw_def]
    field_simp [hN_ne, hδt, hdiff]
  simp_rw [h_term]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN)

/-- Feasible closed-form optimal DTS ratio for a slot: takes the minimum of the
cache-saturation and LEH-saturation candidates when `Ru < Rd`, and `dtsLEHCandidate`
otherwise. -/
noncomputable def optimalDTSLEHSlot (σ S : ℝ) (N : ℕ) (δt Pc χ1 Rd Ru : ℝ) : ℝ :=
  if Ru < Rd then min (dtsCacheCandidate σ S N δt Rd Ru) (dtsLEHCandidate χ1 δt Pc)
  else dtsLEHCandidate χ1 δt Pc

/-- Unfolding lemma for `optimalDTSLEHSlot`. -/
theorem optimalDTSLEHSlot_def (σ S : ℝ) (N : ℕ) (δt Pc χ1 Rd Ru : ℝ) :
    optimalDTSLEHSlot σ S N δt Pc χ1 Rd Ru =
      if Ru < Rd then min (dtsCacheCandidate σ S N δt Rd Ru) (dtsLEHCandidate χ1 δt Pc)
      else dtsLEHCandidate χ1 δt Pc := by rfl

/-- Scalar single-slot optimality of `optimalDTSLEHSlot`: `τStar` lies in `[0, 1]`, satisfies
both energy and cache constraints, and maximizes `τ * δt * Rd` over all feasible `τ ∈ [0, 1]`. -/
theorem theorem1_optimalDTSLEHSlot_isOptimal {σ S δt Pc χ1 Rd Ru : ℝ}
    (hσS : 0 ≤ σ * S) (hδt : 0 < δt) (hPc : 0 < Pc) (hχ1 : 0 ≤ χ1) (hRd : 0 ≤ Rd) :
    let τStar := optimalDTSLEHSlot σ S 1 δt Pc χ1 Rd Ru
    (0 ≤ τStar ∧ τStar ≤ 1) ∧
      τStar * δt * Pc ≤ χ1 * (1 - τStar) ∧
      τStar * δt * Rd ≤ τStar * δt * Ru + σ * S ∧
      ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → τ * δt * Pc ≤ χ1 * (1 - τ) →
        τ * δt * Rd ≤ τ * δt * Ru + σ * S → τ * δt * Rd ≤ τStar * δt * Rd := by
  intro τStar
  have hδPc_pos : 0 < δt * Pc := mul_pos hδt hPc
  have hden_pos : 0 < χ1 + δt * Pc := add_pos_of_nonneg_of_pos hχ1 hδPc_pos
  have hleh_eq : dtsLEHCandidate χ1 δt Pc = dtsLEHRaw χ1 δt Pc :=
    dtsLEHCandidate_eq_raw hχ1 hδPc_pos.le
  have hleh_bounds : 0 ≤ dtsLEHCandidate χ1 δt Pc ∧ dtsLEHCandidate χ1 δt Pc ≤ 1 :=
    ⟨le_clipInterval_left 0 1 _, clipInterval_le_right zero_le_one _⟩
  have hcache_bounds : 0 ≤ dtsCacheCandidate σ S 1 δt Rd Ru ∧
      dtsCacheCandidate σ S 1 δt Rd Ru ≤ 1 :=
    ⟨le_clipInterval_left 0 1 _, clipInterval_le_right zero_le_one _⟩
  have hτ_box : 0 ≤ τStar ∧ τStar ≤ 1 := by
    dsimp [τStar]
    rw [optimalDTSLEHSlot_def]
    split_ifs
    · exact ⟨le_min hcache_bounds.1 hleh_bounds.1, (min_le_right _ _).trans hleh_bounds.2⟩
    · exact hleh_bounds
  have hτ_le_leh : τStar ≤ dtsLEHRaw χ1 δt Pc := by
    dsimp [τStar]
    rw [optimalDTSLEHSlot_def, hleh_eq]
    split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  have hτ_energy : τStar * δt * Pc ≤ χ1 * (1 - τStar) := by
    rw [mul_assoc, le_dtsLEHRaw_iff_slot_energy hden_pos]
    exact hτ_le_leh
  have hτ_cache : τStar * δt * Rd ≤ τStar * δt * Ru + σ * S := by
    by_cases hlt : Ru < Rd
    · have hdiff_pos : 0 < Rd - Ru := sub_pos.mpr hlt
      have hden_c_pos : 0 < (1 : ℕ) * δt * (Rd - Ru) := by
        simpa using mul_pos hδt hdiff_pos
      have hraw_nn : 0 ≤ dtsCacheRaw σ S 1 δt Rd Ru := by
        rw [dtsCacheRaw_def]
        exact div_nonneg hσS hden_c_pos.le
      have hcand_le_raw : dtsCacheCandidate σ S 1 δt Rd Ru ≤ dtsCacheRaw σ S 1 δt Rd Ru := by
        rw [dtsCacheCandidate_def]
        exact clipInterval_le_self 1 hraw_nn
      have hτ_le_raw : τStar ≤ dtsCacheRaw σ S 1 δt Rd Ru := by
        have hτ_le_cand : τStar ≤ dtsCacheCandidate σ S 1 δt Rd Ru := by
          dsimp [τStar]
          rw [optimalDTSLEHSlot_def]
          split_ifs
          exact min_le_left _ _
        exact hτ_le_cand.trans hcand_le_raw
      rw [dtsCacheRaw_def, Nat.cast_one, one_mul, le_div_iff₀ (mul_pos hδt hdiff_pos)] at hτ_le_raw
      linarith
    · have hRd_le_Ru : Rd ≤ Ru := not_lt.mp hlt
      have hmul_le : τStar * δt * Rd ≤ τStar * δt * Ru :=
        mul_le_mul_of_nonneg_left hRd_le_Ru (mul_nonneg hτ_box.1 hδt.le)
      linarith
  refine ⟨hτ_box, hτ_energy, hτ_cache, fun τ _ hτ1 hE hC ↦ ?_⟩
  have hτ_le_leh' : τ ≤ dtsLEHCandidate χ1 δt Pc := by
    rw [hleh_eq, ← le_dtsLEHRaw_iff_slot_energy hden_pos]
    linarith
  have hτ_le_star : τ ≤ τStar := by
    dsimp [τStar]
    rw [optimalDTSLEHSlot_def]
    split_ifs with hlt
    · refine le_min ?_ hτ_le_leh'
      have hdiff_pos : 0 < Rd - Ru := sub_pos.mpr hlt
      have hraw : τ ≤ dtsCacheRaw σ S 1 δt Rd Ru := by
        rw [dtsCacheRaw_def, Nat.cast_one, one_mul, le_div_iff₀ (mul_pos hδt hdiff_pos)]
        linarith
      rw [dtsCacheCandidate_def]
      exact le_clipInterval 0 hτ1 hraw
    · exact hτ_le_leh'
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right hτ_le_star (mul_nonneg hδt.le hRd)

private theorem constantChannel_multiSlot_optimal_aux {N : ℕ} (hN : 0 < N)
    {B δt ω0 Θ Ps Pc μ α H σ S : ℝ} {ws wd q0 : HorizPos}
    {q : Fin N → HorizPos} {η : Fin N → ℝ} {η0 : ℝ}
    (hB : 0 ≤ B) (hδt : 0 < δt) (hω0 : 0 ≤ ω0) (hΘ : 0 ≤ Θ) (hPs : 0 ≤ Ps)
    (hPc : 0 < Pc) (hμ : 0 ≤ μ) (hη0 : 0 ≤ η0)
    (hq : ∀ n : Fin N, q n = q0) (hη : ∀ n : Fin N, η n = η0)
    (hFeas : ∃ τ0 : Fin N → ℝ, IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd q η τ0) :
    let χ1 := chi1 μ δt ω0 Ps α H q0 ws
    let Rd := approxRateDest B Θ η0 Ps α H q0 ws wd
    let Ru := approxRateUB B ω0 Ps α H q0 ws
    let τStar : Fin N → ℝ := fun _ ↦ optimalDTSLEHSlot σ S N δt Pc χ1 Rd Ru
    IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd q η τStar ∧
      ∀ τ : Fin N → ℝ, IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd q η τ →
        totalThroughput B δt Θ Ps α H ws wd τ η q ≤
          totalThroughput B δt Θ Ps α H ws wd τStar η q := by
  intro χ1 Rd Ru τStar
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hχ1_nn : 0 ≤ χ1 := chi1_nonneg hμ hδt.le hω0 hPs q0 ws
  have hRd_nn : 0 ≤ Rd := approxRateDest_nonneg hB hΘ hη0 hPs q0 ws wd
  have hδPc_pos : 0 < δt * Pc := mul_pos hδt hPc
  have hden_pos : 0 < χ1 + δt * Pc := add_pos_of_nonneg_of_pos hχ1_nn hδPc_pos
  have hleh_eq : dtsLEHCandidate χ1 δt Pc = dtsLEHRaw χ1 δt Pc :=
    dtsLEHCandidate_eq_raw hχ1_nn hδPc_pos.le
  have hsum_const : ∀ t : ℝ, ∑ _ : Fin N, t = (N : ℝ) * t := fun t ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hThroughput_eq : ∀ τ : Fin N → ℝ,
      totalThroughput B δt Θ Ps α H ws wd τ η q = (∑ n : Fin N, τ n) * δt * Rd := by
    intro τ
    rw [totalThroughput_eq_sum_approxRateDest]
    have hslot : ∀ n : Fin N,
        τ n * δt * approxRateDest B Θ (η n) Ps α H (q n) ws wd = τ n * (δt * Rd) := by
      intro n
      rw [hq n, hη n]
      dsimp [Rd]
      ring
    simp_rw [hslot, ← Finset.sum_mul]
    ring
  have hUplink_eq : ∀ τ : Fin N → ℝ,
      totalUplinkData B δt ω0 Ps α H ws τ q = (∑ n : Fin N, τ n) * δt * Ru := by
    intro τ
    rw [totalUplinkData_eq_sum_approxRateUB]
    have hslot : ∀ n : Fin N, τ n * δt * approxRateUB B ω0 Ps α H (q n) ws = τ n * (δt * Ru) := by
      intro n
      rw [hq n]
      dsimp [Ru]
      ring
    simp_rw [hslot, ← Finset.sum_mul]
    ring
  have hbar_le : ∀ τ : Fin N → ℝ,
      IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd q η τ →
      let τBar := (∑ n : Fin N, τ n) / N
      0 ≤ τBar ∧ τBar ≤ 1 ∧ τBar ≤ optimalDTSLEHSlot σ S N δt Pc χ1 Rd Ru ∧
        (Ru < Rd → (N : ℝ) * τBar * δt * (Rd - Ru) ≤ σ * S) ∧
        (Rd ≤ Ru → 0 ≤ (N : ℝ) * τBar * δt * (Ru - Rd) + σ * S) := by
    intro τ hτ τBar
    rw [isP1TauFeasible_iff] at hτ
    rcases hτ with ⟨hτ_cache, _, hτ_eng, hτ_box⟩
    rw [isCacheFeasible_iff, hThroughput_eq, hUplink_eq] at hτ_cache
    rw [isDTSBoxFeasible_iff] at hτ_box
    have hτ_tot := hτ_eng.isTotalLEHEnergyFeasible
    rw [isTotalLEHEnergyFeasible_iff] at hτ_tot
    simp_rw [backcomEnergyConsumption_def, lehHarvestedEnergy_eq_chi1_mul, hq] at hτ_tot
    have hsum_τ : ∑ n : Fin N, τ n = (N : ℝ) * τBar := by
      dsimp [τBar]
      exact (mul_div_cancel₀ _ hN_ne).symm
    have hbar_nn : 0 ≤ τBar :=
      div_nonneg (Finset.sum_nonneg fun n _ ↦ (hτ_box n).1) hN_pos.le
    have hbar_le1 : τBar ≤ 1 := by
      rw [div_le_one hN_pos]
      calc ∑ n : Fin N, τ n ≤ ∑ _ : Fin N, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ (hτ_box n).2
        _ = N := by rw [hsum_const, mul_one]
    have h_tot_ineq : (N : ℝ) * τBar * (δt * Pc) ≤ (N : ℝ) * χ1 * (1 - τBar) := by
      have hlhs : ∑ n : Fin N, τ n * δt * Pc = (N : ℝ) * τBar * (δt * Pc) := by
        simp_rw [mul_assoc, ← Finset.sum_mul, hsum_τ]
        ring
      have hrhs : ∑ n : Fin N, chi1 μ δt ω0 Ps α H q0 ws * (1 - τ n) =
          (N : ℝ) * χ1 * (1 - τBar) := by
        simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_const, mul_one, hsum_τ]
        dsimp [χ1]
        ring
      rw [hlhs, hrhs] at hτ_tot
      exact hτ_tot
    have hbar_energy : τBar * (δt * Pc) ≤ χ1 * (1 - τBar) := by
      have hmul : (N : ℝ) * (τBar * (δt * Pc)) ≤ (N : ℝ) * (χ1 * (1 - τBar)) := by linarith
      exact le_of_mul_le_mul_left hmul hN_pos
    have hbar_leh : τBar ≤ dtsLEHCandidate χ1 δt Pc := by
      rw [hleh_eq, ← le_dtsLEHRaw_iff_slot_energy hden_pos]
      exact hbar_energy
    have hcache_lt : Ru < Rd → (N : ℝ) * τBar * δt * (Rd - Ru) ≤ σ * S := by
      intro _
      rw [hsum_τ] at hτ_cache
      nlinarith
    have hcache_ge : Rd ≤ Ru → 0 ≤ (N : ℝ) * τBar * δt * (Ru - Rd) + σ * S := by
      intro _
      rw [hsum_τ] at hτ_cache
      nlinarith
    have hbar_opt : τBar ≤ optimalDTSLEHSlot σ S N δt Pc χ1 Rd Ru := by
      rw [optimalDTSLEHSlot_def]
      split_ifs with hlt
      · refine le_min ?_ hbar_leh
        have hdiff_pos : 0 < Rd - Ru := sub_pos.mpr hlt
        have hden_c : 0 < (N : ℝ) * δt * (Rd - Ru) := mul_pos (mul_pos hN_pos hδt) hdiff_pos
        have hraw : τBar ≤ dtsCacheRaw σ S N δt Rd Ru := by
          rw [dtsCacheRaw_def, le_div_iff₀ hden_c]
          linarith [hcache_lt hlt]
        rw [dtsCacheCandidate_def]
        exact le_clipInterval 0 hbar_le1 hraw
      · exact hbar_leh
    exact ⟨hbar_nn, hbar_le1, hbar_opt, hcache_lt, hcache_ge⟩
  rcases hFeas with ⟨τ0, hτ0⟩
  rcases hbar_le τ0 hτ0 with ⟨h0_nn, _, h0_le_opt, h0_lt, h0_ge⟩
  have hleh_bounds : 0 ≤ dtsLEHCandidate χ1 δt Pc ∧ dtsLEHCandidate χ1 δt Pc ≤ 1 :=
    ⟨le_clipInterval_left 0 1 _, clipInterval_le_right zero_le_one _⟩
  have hcache_bounds : 0 ≤ dtsCacheCandidate σ S N δt Rd Ru ∧
      dtsCacheCandidate σ S N δt Rd Ru ≤ 1 :=
    ⟨le_clipInterval_left 0 1 _, clipInterval_le_right zero_le_one _⟩
  have hstar_box : IsDTSBoxFeasible τStar := by
    rw [isDTSBoxFeasible_iff]
    intro _
    dsimp [τStar]
    rw [optimalDTSLEHSlot_def]
    split_ifs
    · exact ⟨le_min hcache_bounds.1 hleh_bounds.1, (min_le_right _ _).trans hleh_bounds.2⟩
    · exact hleh_bounds
  have hstar_le_leh : optimalDTSLEHSlot σ S N δt Pc χ1 Rd Ru ≤ dtsLEHRaw χ1 δt Pc := by
    rw [optimalDTSLEHSlot_def, hleh_eq]
    split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  have hstar_eng : IsCumulativeLEHEnergyFeasible τStar q δt Pc μ Ps ω0 α H ws := by
    refine IsSlotLEHEnergyFeasible.isCumulativeLEHEnergyFeasible ?_
    rw [isSlotLEHEnergyFeasible_iff]
    intro n
    rw [backcomEnergyConsumption_def, lehHarvestedEnergy_eq_chi1_mul, hq n]
    change optimalDTSLEHSlot σ S N δt Pc χ1 Rd Ru * δt * Pc ≤
      χ1 * (1 - optimalDTSLEHSlot σ S N δt Pc χ1 Rd Ru)
    rw [mul_assoc, le_dtsLEHRaw_iff_slot_energy hden_pos]
    exact hstar_le_leh
  have hstar_cache : IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τStar η q := by
    rw [isCacheFeasible_iff, hThroughput_eq, hUplink_eq, hsum_const]
    by_cases hlt : Ru < Rd
    · have hdiff_pos : 0 < Rd - Ru := sub_pos.mpr hlt
      have hden_c : 0 < (N : ℝ) * δt * (Rd - Ru) := mul_pos (mul_pos hN_pos hδt) hdiff_pos
      have hσS_nn : 0 ≤ σ * S := by
        have hlhs_nn : 0 ≤ (N : ℝ) * ((∑ n : Fin N, τ0 n) / N) * δt * (Rd - Ru) :=
          mul_nonneg (mul_nonneg (mul_nonneg hN_pos.le h0_nn) hδt.le) hdiff_pos.le
        exact hlhs_nn.trans (h0_lt hlt)
      have hraw_nn : 0 ≤ dtsCacheRaw σ S N δt Rd Ru := by
        rw [dtsCacheRaw_def]
        exact div_nonneg hσS_nn hden_c.le
      have hcand_le_raw : dtsCacheCandidate σ S N δt Rd Ru ≤ dtsCacheRaw σ S N δt Rd Ru := by
        rw [dtsCacheCandidate_def]
        exact clipInterval_le_self 1 hraw_nn
      have hopt_le_raw : optimalDTSLEHSlot σ S N δt Pc χ1 Rd Ru ≤ dtsCacheRaw σ S N δt Rd Ru := by
        rw [optimalDTSLEHSlot_def]
        split_ifs
        exact (min_le_left _ _).trans hcand_le_raw
      rw [dtsCacheRaw_def, le_div_iff₀ hden_c] at hopt_le_raw
      linarith
    · have hRd_le_Ru : Rd ≤ Ru := not_lt.mp hlt
      have hdiff_nn : 0 ≤ Ru - Rd := sub_nonneg.mpr hRd_le_Ru
      have h0_ineq := h0_ge hRd_le_Ru
      have hmul_le :
          (N : ℝ) * ((∑ n : Fin N, τ0 n) / N) * δt * (Ru - Rd) ≤
            (N : ℝ) * optimalDTSLEHSlot σ S N δt Pc χ1 Rd Ru * δt * (Ru - Rd) := by
        apply mul_le_mul_of_nonneg_right _ hdiff_nn
        apply mul_le_mul_of_nonneg_right _ hδt.le
        exact mul_le_mul_of_nonneg_left h0_le_opt hN_pos.le
      linarith
  have hstar_dem : IsDemandFeasible B δt Θ Ps α H S ws wd τStar η q := by
    rw [isDemandFeasible_iff, hThroughput_eq, hsum_const]
    have hτ0_dem := (isP1TauFeasible_iff ..).mp hτ0 |>.2.1
    rw [isDemandFeasible_iff, hThroughput_eq] at hτ0_dem
    have hsum0 : ∑ n : Fin N, τ0 n = (N : ℝ) * ((∑ n : Fin N, τ0 n) / N) :=
      (mul_div_cancel₀ _ hN_ne).symm
    rw [hsum0] at hτ0_dem
    have hle :
        (N : ℝ) * ((∑ n : Fin N, τ0 n) / N) * δt * Rd ≤
          (N : ℝ) * optimalDTSLEHSlot σ S N δt Pc χ1 Rd Ru * δt * Rd := by
      apply mul_le_mul_of_nonneg_right _ hRd_nn
      apply mul_le_mul_of_nonneg_right _ hδt.le
      exact mul_le_mul_of_nonneg_left h0_le_opt hN_pos.le
    exact hτ0_dem.trans hle
  refine ⟨(isP1TauFeasible_iff ..).mpr ⟨hstar_cache, hstar_dem, hstar_eng, hstar_box⟩, ?_⟩
  intro τ hτ
  rcases hbar_le τ hτ with ⟨_, _, hbar_opt, _, _⟩
  rw [hThroughput_eq, hThroughput_eq, hsum_const]
  have hsum : ∑ n : Fin N, τ n = (N : ℝ) * ((∑ n : Fin N, τ n) / N) :=
    (mul_div_cancel₀ _ hN_ne).symm
  rw [hsum]
  apply mul_le_mul_of_nonneg_right _ hRd_nn
  apply mul_le_mul_of_nonneg_right _ hδt.le
  exact mul_le_mul_of_nonneg_left hbar_opt hN_pos.le

/-- Single-slot (`N = 1`) optimality directly on `IsP1TauFeasible` and `totalThroughput`. -/
theorem theorem1_p1Tau_singleSlot_optimal
    {B δt ω0 Θ Ps Pc μ α H σ S : ℝ} {ws wd : HorizPos}
    {q : Fin 1 → HorizPos} {η : Fin 1 → ℝ}
    (hB : 0 ≤ B) (hδt : 0 < δt) (hω0 : 0 ≤ ω0) (hΘ : 0 ≤ Θ) (hPs : 0 ≤ Ps)
    (hPc : 0 < Pc) (hμ : 0 ≤ μ) (hη0 : 0 ≤ η 0)
    (hFeas : ∃ τ0 : Fin 1 → ℝ, IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd q η τ0) :
    let χ1 := chi1 μ δt ω0 Ps α H (q 0) ws
    let Rd := approxRateDest B Θ (η 0) Ps α H (q 0) ws wd
    let Ru := approxRateUB B ω0 Ps α H (q 0) ws
    let τStar : Fin 1 → ℝ := fun _ ↦ optimalDTSLEHSlot σ S 1 δt Pc χ1 Rd Ru
    IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd q η τStar ∧
      ∀ τ : Fin 1 → ℝ, IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd q η τ →
        totalThroughput B δt Θ Ps α H ws wd τ η q ≤
          totalThroughput B δt Θ Ps α H ws wd τStar η q :=
  constantChannel_multiSlot_optimal_aux Nat.zero_lt_one hB hδt hω0 hΘ hPs hPc hμ hη0
    (fun n ↦ by rw [Fin.eq_zero n]) (fun n ↦ by rw [Fin.eq_zero n]) hFeas

/-- Multi-slot (`0 < N`) constant-channel optimality directly on `IsP1TauFeasible` and
`totalThroughput` when active-slot positions and backscatter coefficients are constant across
slots. -/
theorem theorem1_constantChannel_multiSlot_optimal {N : ℕ} (hN : 0 < N)
    {B δt ω0 Θ Ps Pc μ α H σ S : ℝ} {ws wd q0 : HorizPos}
    {q : Fin (N + 1) → HorizPos} {η : Fin N → ℝ} {η0 : ℝ}
    (hB : 0 ≤ B) (hδt : 0 < δt) (hω0 : 0 ≤ ω0) (hΘ : 0 ≤ Θ) (hPs : 0 ≤ Ps)
    (hPc : 0 < Pc) (hμ : 0 ≤ μ) (hη0 : 0 ≤ η0)
    (hq : ∀ n : Fin N, activeSlotPos q n = q0) (hη : ∀ n : Fin N, η n = η0)
    (hFeas : ∃ τ0 : Fin N → ℝ,
      IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd (activeSlotPos q) η τ0) :
    let χ1 := chi1 μ δt ω0 Ps α H q0 ws
    let Rd := approxRateDest B Θ η0 Ps α H q0 ws wd
    let Ru := approxRateUB B ω0 Ps α H q0 ws
    let τStar : Fin N → ℝ := fun _ ↦ optimalDTSLEHSlot σ S N δt Pc χ1 Rd Ru
    IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd (activeSlotPos q) η τStar ∧
      ∀ τ : Fin N → ℝ,
        IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd (activeSlotPos q) η τ →
          totalThroughput B δt Θ Ps α H ws wd τ η (activeSlotPos q) ≤
            totalThroughput B δt Θ Ps α H ws wd τStar η (activeSlotPos q) :=
  constantChannel_multiSlot_optimal_aux hN hB hδt hω0 hΘ hPs hPc hμ hη0 hq hη hFeas

end CandidatesAndOptimality

end DTSSubproblem

end Papers.arxiv_2011_07955
