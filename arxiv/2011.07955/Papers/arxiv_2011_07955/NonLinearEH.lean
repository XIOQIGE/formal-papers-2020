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

public import Papers.arxiv_2011_07955.LinearEHBackscatter

/-!
# Non-Linear Energy Harvesting (NLEH) DTS and Backscatter Subproblems

Formalization of Sections IV-A and IV-B (lines 622–651, 656–660, 665–672) of
`arXiv:2011.07955v1` (`Main_Arxiv.tex`) under standard Lean axioms,
covering the dynamic time-splitting (DTS) subproblem `\mathcal{P}_2^{\boldsymbol{\tau}}`
(Proposition 2) and the backscatter coefficient subproblem `\mathcal{P}_2^{\boldsymbol{\eta}}`
(reduction to Theorem 2).

## Main declarations

- **Section IV-A (`\mathcal{P}_2^{\boldsymbol{\tau}}`, Proposition 2)**: `chi2`, `chi2_def`,
  `chi2_eq_mul_nlehHarvestedPower`, `nlehHarvestedEnergy_eq_chi2_mul`, `chi2_nonneg`, `chi2_pos`,
  `IsP2TauFeasible`, `isP2TauFeasible_iff`, `isP2Feasible_iff_isP2TauFeasible`,
  `p2Tau_kkt_sufficient`, `dtsNLEHCacheCandidate`, `dtsNLEHEnergyRaw`, `dtsNLEHEnergyCandidate`,
  `dtsNLEHEnergyRaw_nonneg`, `dtsNLEHEnergyRaw_le_one`, `dtsNLEHEnergyCandidate_eq_raw`,
  `dtsNLEHEnergyRaw_slot_energy_eq`, `le_dtsNLEHEnergyRaw_iff_slot_energy`, `optimalDTSNLEHSlot`,
  `proposition2_optimalDTSNLEHSlot_isOptimal`, `proposition2_constantChannel_multiSlot_optimal`,
  `proposition2_p2Tau_singleSlot_optimal`.
- **Section IV-B (`\mathcal{P}_2^{\boldsymbol{\eta}}`)**: `IsP2EtaFeasible`,
  `isP2EtaFeasible_iff`, `isP2EtaFeasible_iff_isP1EtaFeasible`, `isP2EtaFeasible_iff_explicit`,
  `isP2_eta_slice_iff_isP2EtaFeasible`, `isP1_eta_slice_iff_isP2EtaFeasible`,
  `isP2EtaFeasible_of_isP11EtaFeasible`, `theorem2_p2Eta_constantSlot_multiSlot_optimal`.

## Source correspondence

Anchored to `Main_Arxiv.tex` (`arXiv:2011.07955v1`), lines
622–651, 656–660, and 665–672:
- Section IV-A (Eq. (58), Proposition 2, Eq. (59)): `chi2`
  through `proposition2_p2Tau_singleSlot_optimal`.
- Section IV-B (Eq. (60), Eqs. (60a)–(60b)): `IsP2EtaFeasible`
  through `theorem2_p2Eta_constantSlot_multiSlot_optimal`.

## Implementation notes

- Equation (57c) writes `\sum_{i=1}^n` with summand index `n`; this module sums over
  `i ∈ Finset.Iic n` with summand index `i`.

## Formalization notes

- Proposition 2 (Eqs. (59a)–(59b)) states two candidate
  formulas without taking their minimum; feasibility requires `min` when `\bar{R}_d > \bar{R}_u`.
  Moreover, equal `1 / N` cache splitting and slot-wise energy saturation are optimal for `N = 1`
  (`proposition2_p2Tau_singleSlot_optimal`) and for general `N ≥ 1` with slot-invariant `(q, η)`
  (`proposition2_constantChannel_multiSlot_optimal`), whereas slot-varying horizons with `N ≥ 2`
  are governed by `p2Tau_kkt_sufficient`. See `README.md` (`## Formalization Notes`, Items 1–2).
-/

public section

namespace Papers.arxiv_2011_07955

section Section4ADTSOptimization

/-- Non-linear harvested energy capacity `χ₂` per full slot duration `δ_t` at UAV position `q`. -/
noncomputable def chi2 (δt Ξ β ν Ps ω0 α H : ℝ) (q ws : HorizPos) : ℝ :=
  (δt * Ξ / (1 - nlehOffset β ν)) *
    (1 / (1 + Real.exp (-β * Ps * ω0 / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) + β * ν)) -
      nlehOffset β ν)

/-- Unfolding lemma for `chi2`. -/
theorem chi2_def (δt Ξ β ν Ps ω0 α H : ℝ) (q ws : HorizPos) :
    chi2 δt Ξ β ν Ps ω0 α H q ws =
      (δt * Ξ / (1 - nlehOffset β ν)) *
        (1 / (1 + Real.exp (-β * Ps * ω0 / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) + β * ν)) -
          nlehOffset β ν) := by rfl

/-- Expresses `chi2` as `δ_t` times the instantaneous NLEH harvested power at expected RF power.
-/
theorem chi2_eq_mul_nlehHarvestedPower (δt Ξ β ν Ps ω0 α H : ℝ) (q ws : HorizPos) :
    chi2 δt Ξ β ν Ps ω0 α H q ws =
      δt * nlehHarvestedPower Ξ β ν (Ps * ω0 / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2)) := by
  rw [chi2_def, nlehHarvestedPower_def]
  have hexp :
      -β * (Ps * ω0 / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2)) + β * ν =
        -β * Ps * ω0 / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) + β * ν := by ring
  rw [hexp]
  ring

/-- Expresses `nlehHarvestedEnergy` as `(1 - τ) * chi2`. -/
theorem nlehHarvestedEnergy_eq_chi2_mul (τ δt Ξ β ν Ps ω0 α H : ℝ) (q ws : HorizPos) :
    nlehHarvestedEnergy τ δt Ξ β ν Ps ω0 α H q ws =
      (1 - τ) * chi2 δt Ξ β ν Ps ω0 α H q ws := by
  rw [nlehHarvestedEnergy_eq_mul_nlehHarvestedPower, chi2_eq_mul_nlehHarvestedPower]
  ring

/-- The per-slot NLEH energy capacity `chi2` is non-negative under non-negative parameters and
positive `β * ν` and `H`. -/
theorem chi2_nonneg {δt Ξ β ν Ps ω0 α H : ℝ} (hδt : 0 ≤ δt) (hΞ : 0 ≤ Ξ) (hβ : 0 ≤ β)
    (hβν : 0 < β * ν) (hPs : 0 ≤ Ps) (hω0 : 0 ≤ ω0) (hH : 0 < H) (q ws : HorizPos) :
    0 ≤ chi2 δt Ξ β ν Ps ω0 α H q ws := by
  rw [chi2_eq_mul_nlehHarvestedPower]
  have hsq : 0 < H ^ 2 + ‖q - ws‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hH) (sq_nonneg _)
  exact mul_nonneg hδt (nlehHarvestedPower_nonneg hΞ hβ hβν
    (div_nonneg (mul_nonneg hPs hω0) (Real.rpow_pos_of_pos hsq _).le))

/-- The per-slot NLEH energy capacity `chi2` is strictly positive when all physical and circuit
parameters are strictly positive. -/
theorem chi2_pos {δt Ξ β ν Ps ω0 α H : ℝ} (hδt : 0 < δt) (hΞ : 0 < Ξ) (hβ : 0 < β) (hν : 0 < ν)
    (hPs : 0 < Ps) (hω0 : 0 < ω0) (hH : 0 < H) (q ws : HorizPos) :
    0 < chi2 δt Ξ β ν Ps ω0 α H q ws := by
  rw [chi2_eq_mul_nlehHarvestedPower]
  have hsq : 0 < H ^ 2 + ‖q - ws‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hH) (sq_nonneg _)
  have hPrx : 0 < Ps * ω0 / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) :=
    div_pos (mul_pos hPs hω0) (Real.rpow_pos_of_pos hsq _)
  have hpow_pos : 0 < nlehHarvestedPower Ξ β ν (Ps * ω0 / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2)) := by
    simpa only [nlehHarvestedPower_zero] using nlehHarvestedPower_strictMono hΞ hβ hν hPrx
  exact mul_pos hδt hpow_pos

/-- Feasibility predicate for the NLEH DTS ratio optimization subproblem
`\mathcal{P}_2^{\boldsymbol{\tau}}`. -/
def IsP2TauFeasible {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H σ S : ℝ) (ws wd : HorizPos)
    (q : Fin N → HorizPos) (η τ : Fin N → ℝ) : Prop :=
  IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ η q ∧
    IsDemandFeasible B δt Θ Ps α H S ws wd τ η q ∧
    IsCumulativeNLEHEnergyFeasible τ q δt Pc Ξ β ν Ps ω0 α H ws ∧
    IsDTSBoxFeasible τ

/-- Characterization of `IsP2TauFeasible`. -/
@[simp, grind =]
theorem isP2TauFeasible_iff {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H σ S : ℝ) (ws wd : HorizPos)
    (q : Fin N → HorizPos) (η τ : Fin N → ℝ) :
    IsP2TauFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S ws wd q η τ ↔
      IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ η q ∧
        IsDemandFeasible B δt Θ Ps α H S ws wd τ η q ∧
        IsCumulativeNLEHEnergyFeasible τ q δt Pc Ξ β ν Ps ω0 α H ws ∧
        IsDTSBoxFeasible τ := Iff.rfl

/-- Bridge relating full `IsP2Feasible` to the DTS subproblem predicate `IsP2TauFeasible`. -/
theorem isP2Feasible_iff_isP2TauFeasible {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (q : Fin (N + 1) → HorizPos) (η τ : Fin N → ℝ) :
    IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF q η τ ↔
      IsP2TauFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S ws wd (activeSlotPos q) η τ ∧
        IsTrajectoryFeasible q qI qF Vmax δt ∧ IsBackscatterBoxFeasible ηmax η := by
  rw [isP2Feasible_iff, isP2TauFeasible_iff]
  tauto

/-- KKT sufficiency for the linear DTS subproblem `\mathcal{P}_2^{\boldsymbol{\tau}}` over `N`
slots: non-negative multipliers `(lam1, lam2, lamE, lamLo, lamHi)` satisfying coordinate-wise
stationarity and complementary slackness at feasible `τStar` certify global optimality over
`IsP2TauFeasible`. -/
theorem p2Tau_kkt_sufficient {N : ℕ} {B δt ω0 Θ Ps Pc Ξ β ν α H σ S : ℝ}
    {ws wd : HorizPos} {q : Fin N → HorizPos} {η τStar : Fin N → ℝ}
    (hStar : IsP2TauFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S ws wd q η τStar)
    {lam1 lam2 : ℝ} {lamE lamLo lamHi : Fin N → ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamE : ∀ n : Fin N, 0 ≤ lamE n)
    (hlamLo : ∀ i : Fin N, 0 ≤ lamLo i) (hlamHi : ∀ i : Fin N, 0 ≤ lamHi i)
    (hstat : ∀ i : Fin N,
      δt * approxRateDest B Θ (η i) Ps α H (q i) ws wd +
        lam1 * (δt * approxRateUB B ω0 Ps α H (q i) ws -
          δt * approxRateDest B Θ (η i) Ps α H (q i) ws wd) +
        lam2 * (δt * approxRateDest B Θ (η i) Ps α H (q i) ws wd) -
        (∑ n ∈ Finset.Ici i, lamE n) * (chi2 δt Ξ β ν Ps ω0 α H (q i) ws + δt * Pc) +
        lamLo i - lamHi i = 0)
    (hcs1 : lam1 * (totalUplinkData B δt ω0 Ps α H ws τStar q + σ * S -
      totalThroughput B δt Θ Ps α H ws wd τStar η q) = 0)
    (hcs2 : lam2 * (totalThroughput B δt Θ Ps α H ws wd τStar η q - S) = 0)
    (hcsE : ∀ n : Fin N, lamE n *
      (∑ i ∈ Finset.Iic n, nlehHarvestedEnergy (τStar i) δt Ξ β ν Ps ω0 α H (q i) ws -
        ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (τStar i) δt Pc) = 0)
    (hcsLo : ∀ i : Fin N, lamLo i * τStar i = 0)
    (hcsHi : ∀ i : Fin N, lamHi i * (1 - τStar i) = 0) :
    IsP2TauFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S ws wd q η τStar ∧
      ∀ τ : Fin N → ℝ, IsP2TauFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S ws wd q η τ →
        totalThroughput B δt Θ Ps α H ws wd τ η q ≤
          totalThroughput B δt Θ Ps α H ws wd τStar η q := by
  refine ⟨hStar, fun τ hτ ↦ ?_⟩
  let L : (Fin N → ℝ) → ℝ := fun x ↦
    totalThroughput B δt Θ Ps α H ws wd x η q +
      lam1 * (totalUplinkData B δt ω0 Ps α H ws x q + σ * S -
        totalThroughput B δt Θ Ps α H ws wd x η q) +
      lam2 * (totalThroughput B δt Θ Ps α H ws wd x η q - S) +
      ∑ n : Fin N, lamE n *
        (∑ i ∈ Finset.Iic n, nlehHarvestedEnergy (x i) δt Ξ β ν Ps ω0 α H (q i) ws -
          ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (x i) δt Pc) +
      ∑ i : Fin N, lamLo i * x i + ∑ i : Fin N, lamHi i * (1 - x i)
  rw [isP2TauFeasible_iff] at hτ
  rcases hτ with ⟨hC, hD, hE, hB⟩
  rw [isCacheFeasible_iff] at hC
  rw [isDemandFeasible_iff] at hD
  rw [isCumulativeNLEHEnergyFeasible_iff] at hE
  rw [isDTSBoxFeasible_iff] at hB
  have hL_ge : totalThroughput B δt Θ Ps α H ws wd τ η q ≤ L τ := by
    have h1 : 0 ≤ lam1 * (totalUplinkData B δt ω0 Ps α H ws τ q + σ * S -
        totalThroughput B δt Θ Ps α H ws wd τ η q) := mul_nonneg hlam1 (sub_nonneg.mpr hC)
    have h2 : 0 ≤ lam2 * (totalThroughput B δt Θ Ps α H ws wd τ η q - S) :=
      mul_nonneg hlam2 (sub_nonneg.mpr hD)
    have h3 : 0 ≤ ∑ n : Fin N, lamE n *
        (∑ i ∈ Finset.Iic n, nlehHarvestedEnergy (τ i) δt Ξ β ν Ps ω0 α H (q i) ws -
          ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (τ i) δt Pc) :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg (hlamE n) (sub_nonneg.mpr (hE n))
    have h4 : 0 ≤ ∑ i : Fin N, lamLo i * τ i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlamLo i) (hB i).1
    have h5 : 0 ≤ ∑ i : Fin N, lamHi i * (1 - τ i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlamHi i) (sub_nonneg.mpr (hB i).2)
    dsimp [L]; linarith
  have hL_star : L τStar = totalThroughput B δt Θ Ps α H ws wd τStar η q := by
    have hE0 : ∑ n : Fin N, lamE n *
        (∑ i ∈ Finset.Iic n, nlehHarvestedEnergy (τStar i) δt Ξ β ν Ps ω0 α H (q i) ws -
          ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (τStar i) δt Pc) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ hcsE n
    have hLo0 : ∑ i : Fin N, lamLo i * τStar i = 0 := Finset.sum_eq_zero fun i _ ↦ hcsLo i
    have hHi0 : ∑ i : Fin N, lamHi i * (1 - τStar i) = 0 := Finset.sum_eq_zero fun i _ ↦ hcsHi i
    dsimp [L]; linarith [hcs1, hcs2, hE0, hLo0, hHi0]
  have hswap : ∀ F : Fin N → ℝ,
      ∑ n : Fin N, lamE n * ∑ i ∈ Finset.Iic n, F i =
        ∑ i : Fin N, (∑ n ∈ Finset.Ici i, lamE n) * F i := by
    intro F
    calc ∑ n : Fin N, lamE n * ∑ i ∈ Finset.Iic n, F i
        = ∑ n : Fin N, ∑ i : Fin N, if i ≤ n then lamE n * F i else 0 := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
      _ = ∑ i : Fin N, ∑ n : Fin N, if i ≤ n then lamE n * F i else 0 := Finset.sum_comm
      _ = ∑ i : Fin N, (∑ n ∈ Finset.Ici i, lamE n) * F i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul, ← Finset.sum_filter]
          exact Finset.sum_congr (by ext n; simp) fun _ _ ↦ rfl
  have hL_diff : L τ - L τStar = 0 := by
    have hE_eq :
        ∑ n : Fin N, lamE n * (∑ i ∈ Finset.Iic n, nlehHarvestedEnergy (τ i) δt Ξ β ν Ps ω0 α H
              (q i) ws - ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (τ i) δt Pc) -
        ∑ n : Fin N, lamE n * (∑ i ∈ Finset.Iic n, nlehHarvestedEnergy (τStar i) δt Ξ β ν Ps ω0
              α H (q i) ws - ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (τStar i) δt Pc) =
        ∑ i : Fin N, -((τ i - τStar i) * ((∑ n ∈ Finset.Ici i, lamE n) *
            (chi2 δt Ξ β ν Ps ω0 α H (q i) ws + δt * Pc))) := by
      simp_rw [nlehHarvestedEnergy_eq_chi2_mul, backcomEnergyConsumption_def]
      have h1 : ∀ n : Fin N,
          ∑ i ∈ Finset.Iic n, (1 - τ i) * chi2 δt Ξ β ν Ps ω0 α H (q i) ws -
            ∑ i ∈ Finset.Iic n, τ i * δt * Pc =
          ∑ i ∈ Finset.Iic n, ((1 - τ i) * chi2 δt Ξ β ν Ps ω0 α H (q i) ws - τ i * δt * Pc) :=
        fun _ ↦ (Finset.sum_sub_distrib _ _).symm
      have h2 : ∀ n : Fin N,
          ∑ i ∈ Finset.Iic n, (1 - τStar i) * chi2 δt Ξ β ν Ps ω0 α H (q i) ws -
            ∑ i ∈ Finset.Iic n, τStar i * δt * Pc =
          ∑ i ∈ Finset.Iic n,
            ((1 - τStar i) * chi2 δt Ξ β ν Ps ω0 α H (q i) ws - τStar i * δt * Pc) :=
        fun _ ↦ (Finset.sum_sub_distrib _ _).symm
      simp_rw [h1, h2]
      rw [hswap, hswap, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hF_eq :
        totalThroughput B δt Θ Ps α H ws wd τ η q -
            totalThroughput B δt Θ Ps α H ws wd τStar η q =
          ∑ i : Fin N, (τ i - τStar i) * (δt * approxRateDest B Θ (η i) Ps α H (q i) ws wd) := by
      rw [totalThroughput_eq_sum_approxRateDest, totalThroughput_eq_sum_approxRateDest,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hU_eq :
        totalUplinkData B δt ω0 Ps α H ws τ q - totalUplinkData B δt ω0 Ps α H ws τStar q =
          ∑ i : Fin N, (τ i - τStar i) * (δt * approxRateUB B ω0 Ps α H (q i) ws) := by
      rw [totalUplinkData_eq_sum_approxRateUB, totalUplinkData_eq_sum_approxRateUB,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hG_eq :
        lam1 * (totalUplinkData B δt ω0 Ps α H ws τ q + σ * S -
            totalThroughput B δt Θ Ps α H ws wd τ η q) -
          lam1 * (totalUplinkData B δt ω0 Ps α H ws τStar q + σ * S -
            totalThroughput B δt Θ Ps α H ws wd τStar η q) =
          ∑ i : Fin N, (τ i - τStar i) * (lam1 * (δt * approxRateUB B ω0 Ps α H (q i) ws -
            δt * approxRateDest B Θ (η i) Ps α H (q i) ws wd)) := by
      have h_in :
          (totalUplinkData B δt ω0 Ps α H ws τ q + σ * S -
              totalThroughput B δt Θ Ps α H ws wd τ η q) -
            (totalUplinkData B δt ω0 Ps α H ws τStar q + σ * S -
              totalThroughput B δt Θ Ps α H ws wd τStar η q) =
            (totalUplinkData B δt ω0 Ps α H ws τ q - totalUplinkData B δt ω0 Ps α H ws τStar q) -
              (totalThroughput B δt Θ Ps α H ws wd τ η q -
                totalThroughput B δt Θ Ps α H ws wd τStar η q) := by ring
      rw [← mul_sub, h_in, hU_eq, hF_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hH_eq :
        lam2 * (totalThroughput B δt Θ Ps α H ws wd τ η q - S) -
          lam2 * (totalThroughput B δt Θ Ps α H ws wd τStar η q - S) =
          ∑ i : Fin N, (τ i - τStar i) *
            (lam2 * (δt * approxRateDest B Θ (η i) Ps α H (q i) ws wd)) := by
      have h_in :
          (totalThroughput B δt Θ Ps α H ws wd τ η q - S) -
            (totalThroughput B δt Θ Ps α H ws wd τStar η q - S) =
            totalThroughput B δt Θ Ps α H ws wd τ η q -
              totalThroughput B δt Θ Ps α H ws wd τStar η q := by ring
      rw [← mul_sub, h_in, hF_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hLo_eq : ∑ i : Fin N, lamLo i * τ i - ∑ i : Fin N, lamLo i * τStar i =
        ∑ i : Fin N, (τ i - τStar i) * lamLo i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hHi_eq : ∑ i : Fin N, lamHi i * (1 - τ i) - ∑ i : Fin N, lamHi i * (1 - τStar i) =
        ∑ i : Fin N, -((τ i - τStar i) * lamHi i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h_alg :
        (∑ i : Fin N, (τ i - τStar i) * (δt * approxRateDest B Θ (η i) Ps α H (q i) ws wd +
            lam1 * (δt * approxRateUB B ω0 Ps α H (q i) ws -
              δt * approxRateDest B Θ (η i) Ps α H (q i) ws wd) +
            lam2 * (δt * approxRateDest B Θ (η i) Ps α H (q i) ws wd) -
            (∑ n ∈ Finset.Ici i, lamE n) * (chi2 δt Ξ β ν Ps ω0 α H (q i) ws + δt * Pc) +
            lamLo i - lamHi i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hstat i, mul_zero]
    have hsplit :
        L τ - L τStar =
          ∑ i : Fin N, (τ i - τStar i) * (δt * approxRateDest B Θ (η i) Ps α H (q i) ws wd +
            lam1 * (δt * approxRateUB B ω0 Ps α H (q i) ws -
              δt * approxRateDest B Θ (η i) Ps α H (q i) ws wd) +
            lam2 * (δt * approxRateDest B Θ (η i) Ps α H (q i) ws wd) -
            (∑ n ∈ Finset.Ici i, lamE n) * (chi2 δt Ξ β ν Ps ω0 α H (q i) ws + δt * Pc) +
            lamLo i - lamHi i) := by
      have hL_sub :
          L τ - L τStar =
            (totalThroughput B δt Θ Ps α H ws wd τ η q -
              totalThroughput B δt Θ Ps α H ws wd τStar η q) +
            (lam1 * (totalUplinkData B δt ω0 Ps α H ws τ q + σ * S -
                totalThroughput B δt Θ Ps α H ws wd τ η q) -
              lam1 * (totalUplinkData B δt ω0 Ps α H ws τStar q + σ * S -
                totalThroughput B δt Θ Ps α H ws wd τStar η q)) +
            (lam2 * (totalThroughput B δt Θ Ps α H ws wd τ η q - S) -
              lam2 * (totalThroughput B δt Θ Ps α H ws wd τStar η q - S)) +
            (∑ n : Fin N, lamE n * (∑ i ∈ Finset.Iic n, nlehHarvestedEnergy (τ i) δt Ξ β ν Ps ω0
                  α H (q i) ws - ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (τ i) δt Pc) -
              ∑ n : Fin N, lamE n * (∑ i ∈ Finset.Iic n, nlehHarvestedEnergy (τStar i) δt Ξ β ν
                  Ps ω0 α H (q i) ws -
                ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (τStar i) δt Pc)) +
            (∑ i : Fin N, lamLo i * τ i - ∑ i : Fin N, lamLo i * τStar i) +
            (∑ i : Fin N, lamHi i * (1 - τ i) - ∑ i : Fin N, lamHi i * (1 - τStar i)) := by
        dsimp [L]; ring
      rw [hL_sub, hF_eq, hG_eq, hH_eq, hE_eq, hLo_eq, hHi_eq]
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, h_alg]
  linarith

/-- Cache-limited NLEH DTS ratio candidate `[σ * S / (N * δ_t * (R_d - R_u))]₀¹`. -/
noncomputable def dtsNLEHCacheCandidate (σ S : ℝ) (N : ℕ) (δt Rd Ru : ℝ) : ℝ :=
  clipInterval 0 1 (σ * S / (N * δt * (Rd - Ru)))

/-- Unfolding lemma for `dtsNLEHCacheCandidate`. -/
theorem dtsNLEHCacheCandidate_def (σ S : ℝ) (N : ℕ) (δt Rd Ru : ℝ) :
    dtsNLEHCacheCandidate σ S N δt Rd Ru =
      clipInterval 0 1 (σ * S / (N * δt * (Rd - Ru))) := by rfl

/-- Unclipped energy-limited NLEH DTS ratio `χ₂ / (χ₂ + δ_t * P_c)`. -/
noncomputable def dtsNLEHEnergyRaw (χ2 δt Pc : ℝ) : ℝ :=
  χ2 / (χ2 + δt * Pc)

/-- Unfolding lemma for `dtsNLEHEnergyRaw`. -/
theorem dtsNLEHEnergyRaw_def (χ2 δt Pc : ℝ) :
    dtsNLEHEnergyRaw χ2 δt Pc = χ2 / (χ2 + δt * Pc) := by rfl

/-- Clipped energy-limited NLEH DTS ratio candidate `[χ₂ / (χ₂ + δ_t * P_c)]₀¹`. -/
noncomputable def dtsNLEHEnergyCandidate (χ2 δt Pc : ℝ) : ℝ :=
  clipInterval 0 1 (dtsNLEHEnergyRaw χ2 δt Pc)

/-- Unfolding lemma for `dtsNLEHEnergyCandidate`. -/
theorem dtsNLEHEnergyCandidate_def (χ2 δt Pc : ℝ) :
    dtsNLEHEnergyCandidate χ2 δt Pc = clipInterval 0 1 (dtsNLEHEnergyRaw χ2 δt Pc) := by rfl

/-- The unclipped energy-limited DTS ratio is non-negative when `0 ≤ χ₂` and `0 ≤ δ_t * P_c`. -/
theorem dtsNLEHEnergyRaw_nonneg {χ2 δt Pc : ℝ} (hχ2 : 0 ≤ χ2) (hδPc : 0 ≤ δt * Pc) :
    0 ≤ dtsNLEHEnergyRaw χ2 δt Pc := by
  rw [dtsNLEHEnergyRaw_def]
  exact div_nonneg hχ2 (add_nonneg hχ2 hδPc)

/-- The unclipped energy-limited DTS ratio is at most `1` when `0 ≤ χ₂` and `0 ≤ δ_t * P_c`. -/
theorem dtsNLEHEnergyRaw_le_one {χ2 δt Pc : ℝ} (hχ2 : 0 ≤ χ2) (hδPc : 0 ≤ δt * Pc) :
    dtsNLEHEnergyRaw χ2 δt Pc ≤ 1 := by
  rw [dtsNLEHEnergyRaw_def]
  rcases eq_or_lt_of_le (add_nonneg hχ2 hδPc) with hzero | hpos
  · rw [← hzero, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (by linarith)

/-- Because `dtsNLEHEnergyRaw` already lies in `[0, 1]`, clipping leaves it unchanged. -/
theorem dtsNLEHEnergyCandidate_eq_raw {χ2 δt Pc : ℝ} (hχ2 : 0 ≤ χ2) (hδPc : 0 ≤ δt * Pc) :
    dtsNLEHEnergyCandidate χ2 δt Pc = dtsNLEHEnergyRaw χ2 δt Pc := by
  rw [dtsNLEHEnergyCandidate_def]
  exact clipInterval_eq_self (dtsNLEHEnergyRaw_nonneg hχ2 hδPc) (dtsNLEHEnergyRaw_le_one hχ2 hδPc)

/-- At `τ = dtsNLEHEnergyRaw χ2 δt Pc`, backscatter energy consumption equals harvested NLEH
energy whenever `0 < χ2 + δt * Pc`. -/
theorem dtsNLEHEnergyRaw_slot_energy_eq {χ2 δt Pc : ℝ} (hsum : 0 < χ2 + δt * Pc) :
    dtsNLEHEnergyRaw χ2 δt Pc * (δt * Pc) = (1 - dtsNLEHEnergyRaw χ2 δt Pc) * χ2 := by
  rw [dtsNLEHEnergyRaw_def]
  field_simp [hsum.ne']
  ring

/-- Slot energy feasibility `τ * (δ_t * P_c) ≤ (1 - τ) * χ₂` is equivalent to
`τ ≤ dtsNLEHEnergyRaw χ₂ δ_t P_c` whenever `0 < χ₂ + δ_t * P_c`. -/
theorem le_dtsNLEHEnergyRaw_iff_slot_energy {τ χ2 δt Pc : ℝ} (hsum : 0 < χ2 + δt * Pc) :
    τ * (δt * Pc) ≤ (1 - τ) * χ2 ↔ τ ≤ dtsNLEHEnergyRaw χ2 δt Pc := by
  rw [dtsNLEHEnergyRaw_def, le_div_iff₀ hsum]
  constructor <;> intro h <;> linarith

/-- Closed-form NLEH DTS ratio candidate selecting the tighter of the cache-limited and
energy-limited candidates when `R_u < R_d`, and the energy-limited candidate otherwise. -/
noncomputable def optimalDTSNLEHSlot (σ S : ℝ) (N : ℕ) (δt Pc χ2 Rd Ru : ℝ) : ℝ :=
  if Ru < Rd then
    min (dtsNLEHCacheCandidate σ S N δt Rd Ru) (dtsNLEHEnergyCandidate χ2 δt Pc)
  else dtsNLEHEnergyCandidate χ2 δt Pc

/-- Unfolding lemma for `optimalDTSNLEHSlot`. -/
theorem optimalDTSNLEHSlot_def (σ S : ℝ) (N : ℕ) (δt Pc χ2 Rd Ru : ℝ) :
    optimalDTSNLEHSlot σ S N δt Pc χ2 Rd Ru =
      if Ru < Rd then
        min (dtsNLEHCacheCandidate σ S N δt Rd Ru) (dtsNLEHEnergyCandidate χ2 δt Pc)
      else dtsNLEHEnergyCandidate χ2 δt Pc := by rfl

/-- For a single-slot horizon (`N = 1`), `optimalDTSNLEHSlot` lies in `[0, 1]`, satisfies the NLEH
energy and cache constraints, and maximizes `τ * δ_t * R_d` over all feasible `τ`. -/
theorem proposition2_optimalDTSNLEHSlot_isOptimal {σ S δt Pc χ2 Rd Ru : ℝ}
    (hσS : 0 ≤ σ * S) (hχ2 : 0 ≤ χ2) (hδt : 0 < δt) (hPc : 0 < Pc) (hRd : 0 ≤ Rd) :
    let τStar := optimalDTSNLEHSlot σ S 1 δt Pc χ2 Rd Ru
    (0 ≤ τStar ∧ τStar ≤ 1) ∧
      τStar * (δt * Pc) ≤ (1 - τStar) * χ2 ∧
      τStar * δt * Rd ≤ τStar * δt * Ru + σ * S ∧
      ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → τ * (δt * Pc) ≤ (1 - τ) * χ2 →
        τ * δt * Rd ≤ τ * δt * Ru + σ * S → τ * δt * Rd ≤ τStar * δt * Rd := by
  intro τStar
  have hsum_pos : 0 < χ2 + δt * Pc := by linarith [mul_pos hδt hPc]
  have hE_eq : dtsNLEHEnergyCandidate χ2 δt Pc = dtsNLEHEnergyRaw χ2 δt Pc :=
    dtsNLEHEnergyCandidate_eq_raw hχ2 (mul_pos hδt hPc).le
  have hCacheBox : 0 ≤ dtsNLEHCacheCandidate σ S 1 δt Rd Ru ∧
      dtsNLEHCacheCandidate σ S 1 δt Rd Ru ≤ 1 := by
    rw [dtsNLEHCacheCandidate_def]
    exact ⟨le_clipInterval_left 0 1 _, clipInterval_le_right zero_le_one _⟩
  have hEnBox : 0 ≤ dtsNLEHEnergyCandidate χ2 δt Pc ∧
      dtsNLEHEnergyCandidate χ2 δt Pc ≤ 1 := by
    rw [dtsNLEHEnergyCandidate_def]
    exact ⟨le_clipInterval_left 0 1 _, clipInterval_le_right zero_le_one _⟩
  have hbox : 0 ≤ τStar ∧ τStar ≤ 1 := by
    dsimp [τStar]; rw [optimalDTSNLEHSlot_def]; split_ifs
    · exact ⟨le_min hCacheBox.1 hEnBox.1, (min_le_right _ _).trans hEnBox.2⟩
    · exact hEnBox
  have henergy : τStar * (δt * Pc) ≤ (1 - τStar) * χ2 := by
    rw [le_dtsNLEHEnergyRaw_iff_slot_energy hsum_pos, ← hE_eq]
    dsimp [τStar]; rw [optimalDTSNLEHSlot_def]; split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  have hcache : τStar * δt * Rd ≤ τStar * δt * Ru + σ * S := by
    by_cases hR : Ru < Rd
    · have hden_pos : 0 < ((1 : ℕ) : ℝ) * δt * (Rd - Ru) := by
        simpa only [Nat.cast_one, one_mul] using mul_pos hδt (sub_pos.mpr hR)
      have hle_cache : τStar ≤ dtsNLEHCacheCandidate σ S 1 δt Rd Ru := by
        dsimp [τStar]; rw [optimalDTSNLEHSlot_def]; simp [hR]
      have hle_raw : τStar ≤ σ * S / (((1 : ℕ) : ℝ) * δt * (Rd - Ru)) := by
        refine hle_cache.trans ?_
        rw [dtsNLEHCacheCandidate_def]
        exact clipInterval_le_self 1 (div_nonneg hσS hden_pos.le)
      have hmul := (le_div_iff₀ hden_pos).mp hle_raw
      simp only [Nat.cast_one, one_mul] at hmul; linarith
    · have hmul : τStar * δt * Rd ≤ τStar * δt * Ru :=
        mul_le_mul_of_nonneg_left (not_lt.mp hR) (mul_nonneg hbox.1 hδt.le)
      linarith
  refine ⟨hbox, henergy, hcache, fun τ _ hτ1 hτE hτC ↦ ?_⟩
  have hτ_le_E : τ ≤ dtsNLEHEnergyCandidate χ2 δt Pc := by
    rw [hE_eq]; exact (le_dtsNLEHEnergyRaw_iff_slot_energy hsum_pos).mp hτE
  have hτ_le_star : τ ≤ τStar := by
    dsimp [τStar]; rw [optimalDTSNLEHSlot_def]; split_ifs with hR
    · refine le_min ?_ hτ_le_E
      have hden_pos : 0 < ((1 : ℕ) : ℝ) * δt * (Rd - Ru) := by
        simpa only [Nat.cast_one, one_mul] using mul_pos hδt (sub_pos.mpr hR)
      have hτ_raw : τ ≤ σ * S / (((1 : ℕ) : ℝ) * δt * (Rd - Ru)) := by
        rw [le_div_iff₀ hden_pos]; simp only [Nat.cast_one, one_mul]; linarith
      rw [dtsNLEHCacheCandidate_def]; exact le_clipInterval 0 hτ1 hτ_raw
    · exact hτ_le_E
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ_le_star hδt.le) hRd

/-- Multi-slot (`0 < N`) optimality of the closed-form Proposition 2 allocation for
`\mathcal{P}_2^{\boldsymbol{\tau}}` whenever active UAV slot positions and backscatter coefficients
are slot-invariant. -/
theorem proposition2_constantChannel_multiSlot_optimal
    {N : ℕ} {B δt ω0 Θ Ps Pc Ξ β ν α H σ S : ℝ} {ws wd q0 : HorizPos}
    {q : Fin (N + 1) → HorizPos} {η : Fin N → ℝ} {η0 : ℝ}
    (hN : 0 < N) (hq : ∀ n : Fin N, activeSlotPos q n = q0) (hη : ∀ n : Fin N, η n = η0)
    (hB : 0 ≤ B) (hδt : 0 < δt) (hω0 : 0 ≤ ω0) (hΘ : 0 ≤ Θ) (hPs : 0 ≤ Ps)
    (hPc : 0 < Pc) (hΞ : 0 ≤ Ξ) (hβ : 0 ≤ β) (hβν : 0 < β * ν) (hH : 0 < H)
    (hσS : 0 ≤ σ * S) (hη0 : 0 ≤ η0)
    (hFeasExists : ∃ τ0 : Fin N → ℝ,
      IsP2TauFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S ws wd (activeSlotPos q) η τ0) :
    let Rd0 := approxRateDest B Θ η0 Ps α H q0 ws wd
    let Ru0 := approxRateUB B ω0 Ps α H q0 ws
    let χ20 := chi2 δt Ξ β ν Ps ω0 α H q0 ws
    let τStar : Fin N → ℝ := fun _ ↦ optimalDTSNLEHSlot σ S N δt Pc χ20 Rd0 Ru0
    IsP2TauFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S ws wd (activeSlotPos q) η τStar ∧
      ∀ τ : Fin N → ℝ,
        IsP2TauFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S ws wd (activeSlotPos q) η τ →
        totalThroughput B δt Θ Ps α H ws wd τ η (activeSlotPos q) ≤
          totalThroughput B δt Θ Ps α H ws wd τStar η (activeSlotPos q) := by
  intro Rd0 Ru0 χ20 τStar
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hχ2_nn : 0 ≤ χ20 := chi2_nonneg hδt.le hΞ hβ hβν hPs hω0 hH q0 ws
  have hRd_nn : 0 ≤ Rd0 := approxRateDest_nonneg hB hΘ hη0 hPs q0 ws wd
  have hsum_pos : 0 < χ20 + δt * Pc := by linarith [mul_pos hδt hPc]
  have hE_eq : dtsNLEHEnergyCandidate χ20 δt Pc = dtsNLEHEnergyRaw χ20 δt Pc :=
    dtsNLEHEnergyCandidate_eq_raw hχ2_nn (mul_pos hδt hPc).le
  have hThru_eq : ∀ f : Fin N → ℝ,
      totalThroughput B δt Θ Ps α H ws wd f η (activeSlotPos q) =
        (∑ n : Fin N, f n) * δt * Rd0 := by
    intro f
    rw [totalThroughput_eq_sum_approxRateDest]
    have hterm : ∀ n : Fin N,
        f n * δt * approxRateDest B Θ (η n) Ps α H (activeSlotPos q n) ws wd =
          f n * (δt * Rd0) := fun n ↦ by rw [hq n, hη n]; ring
    simp_rw [hterm, ← Finset.sum_mul]; ring
  have hUp_eq : ∀ f : Fin N → ℝ,
      totalUplinkData B δt ω0 Ps α H ws f (activeSlotPos q) = (∑ n : Fin N, f n) * δt * Ru0 := by
    intro f
    rw [totalUplinkData_eq_sum_approxRateUB]
    have hterm : ∀ n : Fin N,
        f n * δt * approxRateUB B ω0 Ps α H (activeSlotPos q n) ws = f n * (δt * Ru0) :=
      fun n ↦ by rw [hq n]; ring
    simp_rw [hterm, ← Finset.sum_mul]; ring
  have hBoxStar : IsDTSBoxFeasible τStar := by
    rw [isDTSBoxFeasible_iff]
    intro _
    change 0 ≤ optimalDTSNLEHSlot σ S N δt Pc χ20 Rd0 Ru0 ∧
      optimalDTSNLEHSlot σ S N δt Pc χ20 Rd0 Ru0 ≤ 1
    rw [optimalDTSNLEHSlot_def, dtsNLEHCacheCandidate_def, dtsNLEHEnergyCandidate_def]
    split_ifs
    · exact ⟨le_min (le_clipInterval_left 0 1 _) (le_clipInterval_left 0 1 _),
        (min_le_right _ _).trans (clipInterval_le_right zero_le_one _)⟩
    · exact ⟨le_clipInterval_left 0 1 _, clipInterval_le_right zero_le_one _⟩
  have hCacheStar : IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τStar η (activeSlotPos q) := by
    rw [isCacheFeasible_iff, hThru_eq, hUp_eq]
    have hsum_star : ∑ _ : Fin N, optimalDTSNLEHSlot σ S N δt Pc χ20 Rd0 Ru0 =
        (N : ℝ) * optimalDTSNLEHSlot σ S N δt Pc χ20 Rd0 Ru0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (∑ _ : Fin N, optimalDTSNLEHSlot σ S N δt Pc χ20 Rd0 Ru0) * δt * Rd0 ≤
      (∑ _ : Fin N, optimalDTSNLEHSlot σ S N δt Pc χ20 Rd0 Ru0) * δt * Ru0 + σ * S
    rw [hsum_star]
    by_cases hR : Ru0 < Rd0
    · have hden_pos : 0 < (N : ℝ) * δt * (Rd0 - Ru0) :=
        mul_pos (mul_pos hN_pos hδt) (sub_pos.mpr hR)
      have hle_c : optimalDTSNLEHSlot σ S N δt Pc χ20 Rd0 Ru0 ≤
          dtsNLEHCacheCandidate σ S N δt Rd0 Ru0 := by
        rw [optimalDTSNLEHSlot_def]; simp [hR]
      have hle_raw : optimalDTSNLEHSlot σ S N δt Pc χ20 Rd0 Ru0 ≤
          σ * S / ((N : ℝ) * δt * (Rd0 - Ru0)) := by
        refine hle_c.trans ?_
        rw [dtsNLEHCacheCandidate_def]
        exact clipInterval_le_self 1 (div_nonneg hσS hden_pos.le)
      have hmul := (le_div_iff₀ hden_pos).mp hle_raw
      linarith
    · have hbox0 := ((isDTSBoxFeasible_iff ..).mp hBoxStar ⟨0, hN⟩).1
      have hmul : (N : ℝ) * optimalDTSNLEHSlot σ S N δt Pc χ20 Rd0 Ru0 * δt * Rd0 ≤
          (N : ℝ) * optimalDTSNLEHSlot σ S N δt Pc χ20 Rd0 Ru0 * δt * Ru0 :=
        mul_le_mul_of_nonneg_left (not_lt.mp hR) (mul_nonneg (mul_nonneg hN_pos.le hbox0) hδt.le)
      linarith
  have hEnStar :
      IsCumulativeNLEHEnergyFeasible τStar (activeSlotPos q) δt Pc Ξ β ν Ps ω0 α H ws := by
    refine IsSlotNLEHEnergyFeasible.isCumulativeNLEHEnergyFeasible ?_
    rw [isSlotNLEHEnergyFeasible_iff]
    intro n
    rw [backcomEnergyConsumption_def, nlehHarvestedEnergy_eq_chi2_mul, hq n]
    have hle_raw : optimalDTSNLEHSlot σ S N δt Pc χ20 Rd0 Ru0 ≤ dtsNLEHEnergyRaw χ20 δt Pc := by
      rw [← hE_eq, optimalDTSNLEHSlot_def]; split_ifs
      · exact min_le_right _ _
      · exact le_rfl
    have he := (le_dtsNLEHEnergyRaw_iff_slot_energy hsum_pos).mpr hle_raw
    change optimalDTSNLEHSlot σ S N δt Pc χ20 Rd0 Ru0 * δt * Pc ≤
      (1 - optimalDTSNLEHSlot σ S N δt Pc χ20 Rd0 Ru0) * χ20
    linarith
  have hMaxRaw : ∀ τ : Fin N → ℝ,
      IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ η (activeSlotPos q) →
      IsCumulativeNLEHEnergyFeasible τ (activeSlotPos q) δt Pc Ξ β ν Ps ω0 α H ws →
      IsDTSBoxFeasible τ →
      totalThroughput B δt Θ Ps α H ws wd τ η (activeSlotPos q) ≤
        totalThroughput B δt Θ Ps α H ws wd τStar η (activeSlotPos q) := by
    intro τ hτC hτE hτB
    rw [isCacheFeasible_iff, hThru_eq, hUp_eq] at hτC
    rw [isDTSBoxFeasible_iff] at hτB
    have hE_last := hτE.isTotalNLEHEnergyFeasible
    rw [isTotalNLEHEnergyFeasible_iff] at hE_last
    simp_rw [backcomEnergyConsumption_def, nlehHarvestedEnergy_eq_chi2_mul, hq] at hE_last
    let s : ℝ := ∑ n : Fin N, τ n
    have hs_eq1 : ∑ n : Fin N, τ n * δt * Pc = s * (δt * Pc) := by
      dsimp [s]; simp_rw [mul_assoc, ← Finset.sum_mul]
    have hs_eq2 : ∑ n : Fin N, (1 - τ n) * χ20 = ((N : ℝ) - s) * χ20 := by
      dsimp [s]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hs_eq1, hs_eq2] at hE_last
    have h_avg_le_one : s / N ≤ 1 := by
      have hs_le_N : s ≤ N := by
        calc s = ∑ n : Fin N, τ n := rfl
          _ ≤ ∑ _ : Fin N, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ (hτB n).2
          _ = N := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one]
      exact (div_le_one hN_pos).mpr hs_le_N
    have h_avg_le_E : s / N ≤ dtsNLEHEnergyCandidate χ20 δt Pc := by
      rw [hE_eq, dtsNLEHEnergyRaw_def, div_le_div_iff₀ hN_pos hsum_pos]
      linarith
    have h_avg_le_star : s / N ≤ optimalDTSNLEHSlot σ S N δt Pc χ20 Rd0 Ru0 := by
      rw [optimalDTSNLEHSlot_def]; split_ifs with hR
      · refine le_min ?_ h_avg_le_E
        have hden_pos : 0 < (N : ℝ) * δt * (Rd0 - Ru0) :=
          mul_pos (mul_pos hN_pos hδt) (sub_pos.mpr hR)
        have hraw : s / N ≤ σ * S / ((N : ℝ) * δt * (Rd0 - Ru0)) := by
          rw [div_le_div_iff₀ hN_pos hden_pos]
          have hmul : s * (δt * (Rd0 - Ru0)) ≤ σ * S := by linarith
          calc s * ((N : ℝ) * δt * (Rd0 - Ru0)) = (N : ℝ) * (s * (δt * (Rd0 - Ru0))) := by ring
            _ ≤ (N : ℝ) * (σ * S) := mul_le_mul_of_nonneg_left hmul hN_pos.le
            _ = σ * S * (N : ℝ) := by ring
        rw [dtsNLEHCacheCandidate_def]; exact le_clipInterval 0 h_avg_le_one hraw
      · exact h_avg_le_E
    have hs_le_star : s ≤ ∑ _ : Fin N, optimalDTSNLEHSlot σ S N δt Pc χ20 Rd0 Ru0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact (div_le_iff₀' hN_pos).mp h_avg_le_star
    rw [hThru_eq, hThru_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs_le_star hδt.le) hRd_nn
  obtain ⟨τ0, hτ0⟩ := hFeasExists
  rw [isP2TauFeasible_iff] at hτ0
  have hDemStar : IsDemandFeasible B δt Θ Ps α H S ws wd τStar η (activeSlotPos q) := by
    rw [isDemandFeasible_iff]
    exact ((isDemandFeasible_iff ..).mp hτ0.2.1).trans (hMaxRaw τ0 hτ0.1 hτ0.2.2.1 hτ0.2.2.2)
  exact ⟨(isP2TauFeasible_iff ..).mpr ⟨hCacheStar, hDemStar, hEnStar, hBoxStar⟩,
    fun τ hτ ↦ by rw [isP2TauFeasible_iff] at hτ; exact hMaxRaw τ hτ.1 hτ.2.2.1 hτ.2.2.2⟩

/-- Single-slot (`N = 1`) specialization of Proposition 2 directly in terms of `IsP2TauFeasible`
and `totalThroughput`. -/
theorem proposition2_p2Tau_singleSlot_optimal
    {B δt ω0 Θ Ps Pc Ξ β ν α H σ S : ℝ} {ws wd : HorizPos}
    {q : Fin 2 → HorizPos} {η : Fin 1 → ℝ}
    (hB : 0 ≤ B) (hδt : 0 < δt) (hω0 : 0 ≤ ω0) (hΘ : 0 ≤ Θ) (hPs : 0 ≤ Ps)
    (hPc : 0 < Pc) (hΞ : 0 ≤ Ξ) (hβ : 0 ≤ β) (hβν : 0 < β * ν) (hH : 0 < H)
    (hσS : 0 ≤ σ * S) (hη0 : 0 ≤ η 0)
    (hFeasExists : ∃ τ0 : Fin 1 → ℝ,
      IsP2TauFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S ws wd (activeSlotPos q) η τ0) :
    let Rd := approxRateDest B Θ (η 0) Ps α H (activeSlotPos q 0) ws wd
    let Ru := approxRateUB B ω0 Ps α H (activeSlotPos q 0) ws
    let χ2 := chi2 δt Ξ β ν Ps ω0 α H (activeSlotPos q 0) ws
    let τStar : Fin 1 → ℝ := fun _ ↦ optimalDTSNLEHSlot σ S 1 δt Pc χ2 Rd Ru
    IsP2TauFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S ws wd (activeSlotPos q) η τStar ∧
      ∀ τ : Fin 1 → ℝ,
        IsP2TauFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S ws wd (activeSlotPos q) η τ →
        totalThroughput B δt Θ Ps α H ws wd τ η (activeSlotPos q) ≤
          totalThroughput B δt Θ Ps α H ws wd τStar η (activeSlotPos q) :=
  proposition2_constantChannel_multiSlot_optimal zero_lt_one
    (fun n ↦ by rw [Fin.eq_zero n]) (fun n ↦ by rw [Fin.eq_zero n])
    hB hδt hω0 hΘ hPs hPc hΞ hβ hβν hH hσS hη0 hFeasExists

end Section4ADTSOptimization

section Section4BBackscatterOptimization

/-- Feasibility predicate for the NLEH backscatter coefficient optimization subproblem
`\mathcal{P}_2^{\boldsymbol{\eta}}` (Eq. (60)). -/
def IsP2EtaFeasible {N : ℕ} (B δt ω0 Θ Ps α H σ S ηmax : ℝ) (ws wd : HorizPos)
    (q : Fin N → HorizPos) (τ η : Fin N → ℝ) : Prop :=
  IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ η q ∧
    IsDemandFeasible B δt Θ Ps α H S ws wd τ η q ∧
    IsBackscatterBoxFeasible ηmax η

/-- Characterization of `IsP2EtaFeasible`. -/
@[simp, grind =]
theorem isP2EtaFeasible_iff {N : ℕ} (B δt ω0 Θ Ps α H σ S ηmax : ℝ) (ws wd : HorizPos)
    (q : Fin N → HorizPos) (τ η : Fin N → ℝ) :
    IsP2EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd q τ η ↔
      IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ η q ∧
        IsDemandFeasible B δt Θ Ps α H S ws wd τ η q ∧
        IsBackscatterBoxFeasible ηmax η := Iff.rfl

/-- Exact equivalence `\mathcal{P}_2^{\boldsymbol{\eta}} ≡ \mathcal{P}_1^{\boldsymbol{\eta}}`
established in Section IV-B (Eq. (60) vs. Eq. (35)): because the NLEH energy
harvesting constraint is independent of `η`, both subproblems have identical feasible sets and
objectives. -/
theorem isP2EtaFeasible_iff_isP1EtaFeasible {N : ℕ} (B δt ω0 Θ Ps α H σ S ηmax : ℝ)
    (ws wd : HorizPos) (q : Fin N → HorizPos) (τ η : Fin N → ℝ) :
    IsP2EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd q τ η ↔
      IsP1EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd q τ η := by
  rw [isP2EtaFeasible_iff, isP1EtaFeasible_iff]

/-- Explicit formulation of `IsP2EtaFeasible` using the canonical `varphi1` and `varphi2`
channel-to-noise coefficients (Eqs. (60a)–(60b)). -/
theorem isP2EtaFeasible_iff_explicit {N : ℕ} (B δt ω0 Θ Ps α H σ S ηmax : ℝ) (ws wd : HorizPos)
    (q : Fin N → HorizPos) (τ η : Fin N → ℝ) :
    IsP2EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd q τ η ↔
      (B * ∑ n : Fin N, τ n * δt * Real.logb 2 (1 + varphi2 ω0 Ps α H (q n) ws) + σ * S ≥
        B * ∑ n : Fin N, τ n * δt * Real.logb 2 (1 + varphi1 Θ Ps α H (q n) ws wd * η n)) ∧
      (B * ∑ n : Fin N, τ n * δt * Real.logb 2 (1 + varphi1 Θ Ps α H (q n) ws wd * η n) ≥ S) ∧
      ((0 < ηmax ∧ ηmax < 1) ∧ ∀ n : Fin N, 0 ≤ η n ∧ η n ≤ ηmax) := by
  rw [isP2EtaFeasible_iff, isCacheFeasible_iff, isDemandFeasible_iff, isBackscatterBoxFeasible_iff,
    totalThroughput_eq_varphi4, varphi4_def, totalUplinkData_add_eq_varphi3, varphi3_def]

/-- For fixed `(q, τ)` satisfying the NLEH energy, trajectory, and DTS box constraints,
`IsP2Feasible` reduces to `IsP2EtaFeasible`. -/
theorem isP2_eta_slice_iff_isP2EtaFeasible {N : ℕ}
    {B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ} {ws wd qI qF : HorizPos}
    {q : Fin (N + 1) → HorizPos} {τ η : Fin N → ℝ}
    (hEn : IsCumulativeNLEHEnergyFeasible τ (activeSlotPos q) δt Pc Ξ β ν Ps ω0 α H ws)
    (hTraj : IsTrajectoryFeasible q qI qF Vmax δt) (hBox : IsDTSBoxFeasible τ) :
    IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF q η τ ↔
      IsP2EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ η := by
  rw [isP2Feasible_iff, isP2EtaFeasible_iff]
  exact ⟨fun ⟨hC, hD, _, _, _, hB⟩ ↦ ⟨hC, hD, hB⟩,
    fun ⟨hC, hD, hB⟩ ↦ ⟨hC, hD, hEn, hTraj, hBox, hB⟩⟩

/-- For fixed `(q, τ)` satisfying the LEH energy, trajectory, and DTS box constraints,
`IsP1Feasible` reduces to the identical `IsP2EtaFeasible` constraint set. -/
theorem isP1_eta_slice_iff_isP2EtaFeasible {N : ℕ}
    {B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ} {ws wd qI qF : HorizPos}
    {q : Fin (N + 1) → HorizPos} {τ η : Fin N → ℝ}
    (hEn : IsCumulativeLEHEnergyFeasible τ (activeSlotPos q) δt Pc μ Ps ω0 α H ws)
    (hTraj : IsTrajectoryFeasible q qI qF Vmax δt) (hBox : IsDTSBoxFeasible τ) :
    IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF q η τ ↔
      IsP2EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ η := by
  rw [isP1Feasible_iff, isP2EtaFeasible_iff]
  exact ⟨fun ⟨hC, hD, _, _, _, hB⟩ ↦ ⟨hC, hD, hB⟩,
    fun ⟨hC, hD, hB⟩ ↦ ⟨hC, hD, hEn, hTraj, hBox, hB⟩⟩

/-- Soundness of the SCA convexification `IsP11EtaFeasible` for `\mathcal{P}_2^{\boldsymbol{\eta}}`:
every SCA-feasible backscatter allocation is feasible for `\mathcal{P}_2^{\boldsymbol{\eta}}`. -/
theorem isP2EtaFeasible_of_isP11EtaFeasible {N : ℕ} {B δt ω0 Θ Ps α H σ S ηmax : ℝ}
    {ws wd : HorizPos} {q : Fin N → HorizPos} {τ ηj η : Fin N → ℝ}
    (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hΘ : 0 ≤ Θ) (hPs : 0 ≤ Ps)
    (hτ : ∀ n, 0 ≤ τ n) (hηj : ∀ n, 0 ≤ ηj n)
    (h : IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd q τ ηj η) :
    IsP2EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd q τ η := by
  rw [isP2EtaFeasible_iff_isP1EtaFeasible]
  exact isP1EtaFeasible_of_isP11EtaFeasible hB hδt hΘ hPs hτ hηj h

/-- Section IV-B reduction of `\mathcal{P}_2^{\boldsymbol{\eta}}` to Theorem 2: under constant-slot
`(τ, q, η^j)` (including `N = 1`), the closed-form Theorem 2 candidate `backscatterCandidate`
maximizes `totalThroughput` over the SCA convexification of `\mathcal{P}_2^{\boldsymbol{\eta}}` and
satisfies `IsP2EtaFeasible`. -/
theorem theorem2_p2Eta_constantSlot_multiSlot_optimal
    {N : ℕ} {B δt ω0 Θ Ps α H σ S ηmax τ0 ηj0 : ℝ} {ws wd q0 : HorizPos}
    {q : Fin (N + 1) → HorizPos} {τ ηj : Fin N → ℝ}
    (hN : 0 < N) (hB : 0 < B) (hδt : 0 < δt) (hΘ : 0 < Θ) (hPs : 0 < Ps) (hH : 0 < H)
    (hτ0 : 0 < τ0) (hτ : ∀ n : Fin N, τ n = τ0) (hq : ∀ n : Fin N, activeSlotPos q n = q0)
    (hηj0 : 0 ≤ ηj0) (hηj : ∀ n : Fin N, ηj n = ηj0)
    (hFeasExists : ∃ η0 : Fin N → ℝ,
      IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηj η0) :
    let φ1 := fun n ↦ varphi1 Θ Ps α H (activeSlotPos q n) ws wd
    let φ3 := totalUplinkData B δt ω0 Ps α H ws τ (activeSlotPos q) + σ * S
    let φ4 := varphi4 B δt τ φ1 ηj
    let φ5 := varphi5Sum B δt τ φ1 ηj
    let ηStar : Fin N → ℝ := fun _ ↦ backscatterCandidate ηmax φ3 φ4 φ5 ηj0
    IsP2EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηStar ∧
      IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηj ηStar ∧
      ∀ η : Fin N → ℝ,
        IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηj η →
        totalThroughput B δt Θ Ps α H ws wd τ η (activeSlotPos q) ≤
          totalThroughput B δt Θ Ps α H ws wd τ ηStar (activeSlotPos q) := by
  intro φ1 φ3 φ4 φ5 ηStar
  obtain ⟨hFeasStar, hOpt⟩ := theorem2_constantSlot_multiSlot_optimal hN hB hδt hΘ hPs hH hτ0 hτ
    hq hηj0 hηj hFeasExists
  have hP2Star : IsP2EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηStar :=
    isP2EtaFeasible_of_isP11EtaFeasible hB.le hδt.le hΘ.le hPs.le
      (fun n ↦ by rw [hτ n]; exact hτ0.le) (fun n ↦ by rw [hηj n]; exact hηj0) hFeasStar
  exact ⟨hP2Star, hFeasStar, hOpt⟩

end Section4BBackscatterOptimization

end Papers.arxiv_2011_07955
