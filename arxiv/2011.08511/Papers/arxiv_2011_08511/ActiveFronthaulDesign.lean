module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Agheli, Mohammad Javad Emadi, Hamzeh
   Beyranvand, "Designing Cost- and Energy-Efficient Cell-Free Massive MIMO Network with Fiber
   and FSO Fronthaul Links", arXiv:2011.08511 (v1), https://arxiv.org/abs/2011.08511. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08511.FronthaulDesign

/-!
# Variable-Active-AP Fronthaul Allocation Model and Table II Counterexample

This module formalizes the literal variable-active-AP $\mathcal{P}_1$ model
($M_{\mathrm{FSO}} + M_{\mathrm{OF}} \le M$, switching off inactive access points) and proves the
Table II benchmark counterexample demonstrating non-monotonicity of energy efficiency in
$M_{\mathrm{FSO}}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_08511.activeAPCapacity`,
  `Papers.arxiv_2011_08511.activeAPQuantizationDistortion`,
  `Papers.arxiv_2011_08511.p1ActiveObjective`,
  `Papers.arxiv_2011_08511.p1ActiveObjective_eq_p1PartitionObjective`,
  `Papers.arxiv_2011_08511.p1ActiveObjective_eq_formula`, and
  `Papers.arxiv_2011_08511.p1ActiveObjective_lt_zero_fso_table2_counterexample`.

## Source correspondence

* Section IV-B (`\label{Sec:Sec4}`), Equation (16) (`\label{Eq:Eq23}`, variable-active-AP
  $M_{\mathrm{FSO}} + M_{\mathrm{OF}} \le M$ interpretation) and Section V, Table II
  (`\label{Table:Tab2}`): `activeAPCapacity`, `activeAPQuantizationDistortion`, `p1ActiveObjective`,
  `p1ActiveObjective_eq_p1PartitionObjective`, `p1ActiveObjective_eq_formula`, and
  `p1ActiveObjective_lt_zero_fso_table2_counterexample`.

## Source notes

* Under Section II's full-partition network model (`Manuscript.tex:122`,
  $M_{\mathrm{OF}} = M - M_{\mathrm{FSO}}$), substituting $M_{\mathrm{FSO}} = M - M_{\mathrm{OF}}$
  in `\label{Eq:Eq23}` yields an exact unconditioned equivalence (`FronthaulDesign.lean`). Under the
  literal variable-active-AP interpretation formalized here (`p1ActiveObjective`, switching off the
  $M - (M_{\mathrm{FSO}} + M_{\mathrm{OF}})$ unallocated APs), energy efficiency is not monotone
  in $M_{\mathrm{FSO}}$: `p1ActiveObjective_lt_zero_fso_table2_counterexample` proves on Table II
  at $M = 100, K = 10, M_{\mathrm{OF}} = 48, N = 2, C_{\mathrm{FSO}} = 2, \beta = 10^{-11}$ that
  $(52, 48, 2)$ achieves strictly lower energy efficiency than $(0, 48, 2)$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal NNReal Real

namespace Papers.arxiv_2011_08511

/-! ### Variable-Active-AP $\mathcal{P}_1$ Model (`M_FSO + M_OF ≤ M`) and Counterexample -/

/-- Per-AP fronthaul link capacity under a variable active-AP allocation (`M_FSO + M_OF ≤ M`):
the first `M_FSO` APs use FSO links of capacity `C_FSO`, the next `M_OF` APs use optical-fiber
links of capacity $N C_{\mathrm{FSO}}$, and the remaining `M - (M_FSO + M_OF)` APs are inactive
with zero capacity. -/
def activeAPCapacity {M : ℕ} (M_FSO M_OF : ℕ) (C_FSO N : ℝ) (m : Fin M) : ℝ :=
  if m.1 < M_FSO then C_FSO
  else if m.1 < M_FSO + M_OF then fiberFronthaulCapacity N C_FSO
  else 0

/-- Definitional expansion of `activeAPCapacity`. -/
theorem activeAPCapacity_def {M : ℕ} (M_FSO M_OF : ℕ) (C_FSO N : ℝ) (m : Fin M) :
    activeAPCapacity M_FSO M_OF C_FSO N m =
      if m.1 < M_FSO then C_FSO
      else if m.1 < M_FSO + M_OF then fiberFronthaulCapacity N C_FSO
      else 0 := by rfl

/-- Optimal per-AP quantization distortion variance under a variable active-AP allocation: active
APs (`m.1 < M_FSO + M_OF`) experience `apQuantizationDistortion` at `activeAPCapacity`, whereas
inactive APs (`M_FSO + M_OF ≤ m.1`) forward nothing and contribute zero distortion. -/
noncomputable def activeAPQuantizationDistortion {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq : Fin M → ℝ) (M_FSO M_OF : ℕ) (C_FSO N : ℝ)
    (m : Fin M) : ℝ :=
  if m.1 < M_FSO + M_OF then
    apQuantizationDistortion ρ_u η β δSq (activeAPCapacity M_FSO M_OF C_FSO N) m
  else 0

/-- Definitional expansion of `activeAPQuantizationDistortion`. -/
theorem activeAPQuantizationDistortion_def {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq : Fin M → ℝ) (M_FSO M_OF : ℕ) (C_FSO N : ℝ)
    (m : Fin M) :
    activeAPQuantizationDistortion ρ_u η β δSq M_FSO M_OF C_FSO N m =
      if m.1 < M_FSO + M_OF then
        apQuantizationDistortion ρ_u η β δSq (activeAPCapacity M_FSO M_OF C_FSO N) m
      else 0 := by rfl

/-- Cost-aware energy efficiency objective of $\mathcal{P}_1$ under the literal variable-active-AP
interpretation (`M_FSO + M_OF ≤ M`): only the `M_FSO` FSO-connected and `M_OF` fiber-connected APs
participate in uplink reception, quantization, circuit/fronthaul power consumption, and deployment
cost, while the remaining `M - (M_FSO + M_OF)` APs are switched off. -/
noncomputable def p1ActiveObjective {M K : ℕ} (B_s ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq P_AP P_0 : Fin M → ℝ)
    (C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF : ℝ) (M_FSO M_OF : ℕ) (N : ℝ) : ℝ :=
  energyEfficiency B_s ρ_u η
    (fun m k ↦ if m.1 < M_FSO + M_OF then β m k else 0)
    (fun m ↦ if m.1 < M_FSO + M_OF then δSq m else 0)
    (activeAPQuantizationDistortion ρ_u η β δSq M_FSO M_OF C_FSO N)
    (fun m ↦ if m.1 < M_FSO + M_OF then P_AP m else 0)
    (activeAPCapacity M_FSO M_OF C_FSO N)
    (fun m ↦ if m.1 < M_FSO then P_fh_FSO else if m.1 < M_FSO + M_OF then P_fh_OF else 0)
    (fun m ↦ if m.1 < M_FSO + M_OF then P_0 m else 0)
    (fun m ↦ if m.1 < M_FSO then μ_FSO else if m.1 < M_FSO + M_OF then μ_OF else 0)

/-- Definitional expansion of `p1ActiveObjective`. -/
theorem p1ActiveObjective_def {M K : ℕ} (B_s ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq P_AP P_0 : Fin M → ℝ)
    (C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF : ℝ) (M_FSO M_OF : ℕ) (N : ℝ) :
    p1ActiveObjective B_s ρ_u η β δSq P_AP P_0 C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF
        M_FSO M_OF N =
      energyEfficiency B_s ρ_u η
        (fun m k ↦ if m.1 < M_FSO + M_OF then β m k else 0)
        (fun m ↦ if m.1 < M_FSO + M_OF then δSq m else 0)
        (activeAPQuantizationDistortion ρ_u η β δSq M_FSO M_OF C_FSO N)
        (fun m ↦ if m.1 < M_FSO + M_OF then P_AP m else 0)
        (activeAPCapacity M_FSO M_OF C_FSO N)
        (fun m ↦ if m.1 < M_FSO then P_fh_FSO else if m.1 < M_FSO + M_OF then P_fh_OF else 0)
        (fun m ↦ if m.1 < M_FSO + M_OF then P_0 m else 0)
        (fun m ↦ if m.1 < M_FSO then μ_FSO else if m.1 < M_FSO + M_OF then μ_OF else 0) := by
  rfl

/-- On the full-partition boundary $M_{\mathrm{FSO}} + M_{\mathrm{OF}} = M$, the variable-active-AP
objective `p1ActiveObjective` coincides identically with `p1PartitionObjective`. -/
theorem p1ActiveObjective_eq_p1PartitionObjective {M K M_FSO M_OF : ℕ}
    (hsum : M_FSO + M_OF = M)
    (B_s ρ_u : ℝ) (η : Fin K → ℝ) (β : Fin M → Fin K → ℝ) (δSq P_AP P_0 : Fin M → ℝ)
    (C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF N : ℝ) :
    p1ActiveObjective B_s ρ_u η β δSq P_AP P_0 C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF
        M_FSO M_OF N =
      p1PartitionObjective B_s ρ_u η β δSq P_AP P_0 C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF
        M_FSO N := by
  have hm (m : Fin M) : m.1 < M_FSO + M_OF := m.isLt.trans_eq hsum.symm
  have hC : activeAPCapacity (M := M) M_FSO M_OF C_FSO N = apFronthaulCapacity M_FSO C_FSO N := by
    ext m; simp [activeAPCapacity_def, apFronthaulCapacity_def, hm m]
  have hD : activeAPQuantizationDistortion ρ_u η β δSq M_FSO M_OF C_FSO N =
      apQuantizationDistortion ρ_u η β δSq (apFronthaulCapacity M_FSO C_FSO N) := by
    ext m; simp [activeAPQuantizationDistortion_def, hm m, hC]
  have hβ : (fun m : Fin M ↦ fun k : Fin K ↦ if m.1 < M_FSO + M_OF then β m k else 0) = β := by
    ext m k; simp [hm m]
  have hδ : (fun m : Fin M ↦ if m.1 < M_FSO + M_OF then δSq m else 0) = δSq := by
    ext m; simp [hm m]
  have hPAP : (fun m : Fin M ↦ if m.1 < M_FSO + M_OF then P_AP m else 0) = P_AP := by
    ext m; simp [hm m]
  have hP0 : (fun m : Fin M ↦ if m.1 < M_FSO + M_OF then P_0 m else 0) = P_0 := by
    ext m; simp [hm m]
  have hPfh :
      (fun m : Fin M ↦
        if m.1 < M_FSO then P_fh_FSO else if m.1 < M_FSO + M_OF then P_fh_OF else 0) =
      fun m : Fin M ↦ if m.1 < M_FSO then P_fh_FSO else P_fh_OF := by
    ext m; simp [hm m]
  have hμ :
      (fun m : Fin M ↦
        if m.1 < M_FSO then μ_FSO else if m.1 < M_FSO + M_OF then μ_OF else 0) =
      fun m : Fin M ↦ if m.1 < M_FSO then μ_FSO else μ_OF := by
    ext m; simp [hm m]
  rw [p1ActiveObjective_def, p1PartitionObjective_def, hβ, hδ, hD, hPAP, hC, hPfh, hP0, hμ]

private theorem sum_fin_ite_lt_add {M M_FSO M_OF : ℕ} (hM : M_FSO + M_OF ≤ M)
    (v1 v2 v3 : ℝ) :
    ∑ m : Fin M, (if m.1 < M_FSO then v1 else if m.1 < M_FSO + M_OF then v2 else v3) =
      (M_FSO : ℝ) * v1 + (M_OF : ℝ) * v2 + ((M - (M_FSO + M_OF) : ℕ) : ℝ) * v3 := by
  have h :
      (fun m : Fin M ↦ if m.1 < M_FSO then v1 else if m.1 < M_FSO + M_OF then v2 else v3) =
        fun m : Fin M ↦
          (if m.1 < M_FSO then v1 - v2 else 0) + (if m.1 < M_FSO + M_OF then v2 else v3) := by
    ext m
    by_cases h1 : m.1 < M_FSO
    · have h2 : m.1 < M_FSO + M_OF := by omega
      simp [h1, h2]
    · by_cases h2 : m.1 < M_FSO + M_OF <;> simp [h1, h2]
  rw [h, Finset.sum_add_distrib, sum_fin_ite_lt (by omega), sum_fin_ite_lt hM]
  simp only [mul_zero, add_zero, Nat.cast_add]
  ring

/-- Exact closed-form evaluation of `p1ActiveObjective` for $M_{\mathrm{FSO}} + M_{\mathrm{OF}}
\le M$ under homogeneous channel fading $\beta_0$, power control $\eta_0$, thermal noise
$\delta_0^2$, and uniform per-AP circuit/constant powers $P_m, P_{0,m}$. -/
theorem p1ActiveObjective_eq_formula {M K M_FSO M_OF : ℕ} (hM : M_FSO + M_OF ≤ M)
    (B_s ρ_u η₀ β₀ δSq₀ P_m P_0m C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF N : ℝ) :
    p1ActiveObjective (M := M) (K := K) B_s ρ_u (fun _ ↦ η₀) (fun _ _ ↦ β₀) (fun _ ↦ δSq₀)
        (fun _ ↦ P_m) (fun _ ↦ P_0m) C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF M_FSO M_OF N =
      ((K : ℝ) * B_s *
        Real.logb 2
          (1 + (((M_FSO : ℝ) + (M_OF : ℝ)) ^ 2 * ρ_u * η₀ * β₀ ^ 2) /
            (((M_FSO : ℝ) + (M_OF : ℝ)) * ((K : ℝ) * ρ_u * η₀ * β₀ ^ 2 + δSq₀ * β₀) +
              (M_FSO : ℝ) * alphaFSO (K : ℝ) ρ_u η₀ β₀ δSq₀ C_FSO +
              (M_OF : ℝ) * (alphaOF (K : ℝ) ρ_u η₀ β₀ δSq₀ /
                ((2 : ℝ) ^ (N * C_FSO) - 1))))) /
        ((K : ℝ) * ρ_u * η₀ + ((M_FSO : ℝ) + (M_OF : ℝ)) * (P_m + P_0m) +
          (M_FSO : ℝ) * gammaFSO B_s C_FSO P_fh_FSO μ_FSO +
          (M_OF : ℝ) * N * gammaOF B_s C_FSO P_fh_OF μ_OF) := by
  let β_act : Fin M → Fin K → ℝ := fun m _ ↦ if m.1 < M_FSO + M_OF then β₀ else 0
  let δ_act : Fin M → ℝ := fun m ↦ if m.1 < M_FSO + M_OF then δSq₀ else 0
  let C_act : Fin M → ℝ := activeAPCapacity M_FSO M_OF C_FSO N
  let D_act : Fin M → ℝ :=
    activeAPQuantizationDistortion ρ_u (fun _ : Fin K ↦ η₀) (fun _ _ ↦ β₀) (fun _ ↦ δSq₀)
      M_FSO M_OF C_FSO N
  have hβ_sum : ∑ m : Fin M, (if m.1 < M_FSO + M_OF then β₀ else 0) =
      ((M_FSO : ℝ) + (M_OF : ℝ)) * β₀ := by
    rw [sum_fin_ite_lt hM β₀ 0]; push_cast; ring
  have hSINR (k : Fin K) :
      uplinkSINR ρ_u (fun _ : Fin K ↦ η₀) β_act δ_act D_act k =
        (((M_FSO : ℝ) + (M_OF : ℝ)) ^ 2 * ρ_u * η₀ * β₀ ^ 2) /
          (((M_FSO : ℝ) + (M_OF : ℝ)) * ((K : ℝ) * ρ_u * η₀ * β₀ ^ 2 + δSq₀ * β₀) +
            (M_FSO : ℝ) * alphaFSO (K : ℝ) ρ_u η₀ β₀ δSq₀ C_FSO +
            (M_OF : ℝ) * (alphaOF (K : ℝ) ρ_u η₀ β₀ δSq₀ /
              ((2 : ℝ) ^ (N * C_FSO) - 1))) := by
    rw [uplinkSINR_def]
    have hnum : ρ_u * η₀ * (∑ m : Fin M, β_act m k) ^ 2 =
        ((M_FSO : ℝ) + (M_OF : ℝ)) ^ 2 * ρ_u * η₀ * β₀ ^ 2 := by
      simp only [β_act, hβ_sum]; ring
    have hden_congr :
        (fun m : Fin M ↦
          (ρ_u * (∑ k' : Fin K, η₀ * β_act m k') + δ_act m + D_act m) * β_act m k) =
        fun m : Fin M ↦
          if m.1 < M_FSO then
            ((K : ℝ) * ρ_u * η₀ * β₀ ^ 2 + δSq₀ * β₀) +
              alphaFSO (K : ℝ) ρ_u η₀ β₀ δSq₀ C_FSO
          else if m.1 < M_FSO + M_OF then
            ((K : ℝ) * ρ_u * η₀ * β₀ ^ 2 + δSq₀ * β₀) +
              alphaOF (K : ℝ) ρ_u η₀ β₀ δSq₀ / ((2 : ℝ) ^ (N * C_FSO) - 1)
          else 0 := by
      ext m
      by_cases h1 : m.1 < M_FSO
      · have h2 : m.1 < M_FSO + M_OF := by omega
        simp only [β_act, δ_act, D_act, h1, h2, ↓reduceIte, activeAPQuantizationDistortion_def,
          apQuantizationDistortion_def, optimalQuantizationDistortion_def, activeAPCapacity_def,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, alphaFSO_def]
        ring
      · by_cases h2 : m.1 < M_FSO + M_OF
        · simp only [β_act, δ_act, D_act, h1, h2, ↓reduceIte, activeAPQuantizationDistortion_def,
            apQuantizationDistortion_def, optimalQuantizationDistortion_def, activeAPCapacity_def,
            fiberFronthaulCapacity_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, alphaOF_def]
          ring
        · simp [β_act, h1, h2]
    have hden :
        ∑ m : Fin M, (ρ_u * (∑ k' : Fin K, η₀ * β_act m k') + δ_act m + D_act m) * β_act m k =
          ((M_FSO : ℝ) + (M_OF : ℝ)) * ((K : ℝ) * ρ_u * η₀ * β₀ ^ 2 + δSq₀ * β₀) +
            (M_FSO : ℝ) * alphaFSO (K : ℝ) ρ_u η₀ β₀ δSq₀ C_FSO +
            (M_OF : ℝ) * (alphaOF (K : ℝ) ρ_u η₀ β₀ δSq₀ /
              ((2 : ℝ) ^ (N * C_FSO) - 1)) := by
      rw [Finset.sum_congr rfl fun m _ ↦ congrFun hden_congr m, sum_fin_ite_lt_add hM]; ring
    rw [hnum, hden]
  have hRate :
      B_s * uplinkSumRate ρ_u (fun _ : Fin K ↦ η₀) β_act δ_act D_act =
        (K : ℝ) * B_s *
          Real.logb 2
            (1 + (((M_FSO : ℝ) + (M_OF : ℝ)) ^ 2 * ρ_u * η₀ * β₀ ^ 2) /
              (((M_FSO : ℝ) + (M_OF : ℝ)) * ((K : ℝ) * ρ_u * η₀ * β₀ ^ 2 + δSq₀ * β₀) +
                (M_FSO : ℝ) * alphaFSO (K : ℝ) ρ_u η₀ β₀ δSq₀ C_FSO +
                (M_OF : ℝ) * (alphaOF (K : ℝ) ρ_u η₀ β₀ δSq₀ /
                  ((2 : ℝ) ^ (N * C_FSO) - 1)))) := by
    rw [uplinkSumRate_def]; simp_rw [uplinkAchievableRate_def, hSINR]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum_w (w_FSO w_OF : ℝ) :
      ∑ m : Fin M, C_act m *
          (if m.1 < M_FSO then w_FSO else if m.1 < M_FSO + M_OF then w_OF else 0) =
        (M_FSO : ℝ) * (C_FSO * w_FSO) + (M_OF : ℝ) * (N * C_FSO * w_OF) := by
    have hcongr :
        (fun m : Fin M ↦ C_act m *
          (if m.1 < M_FSO then w_FSO else if m.1 < M_FSO + M_OF then w_OF else 0)) =
        fun m : Fin M ↦
          if m.1 < M_FSO then C_FSO * w_FSO
          else if m.1 < M_FSO + M_OF then N * C_FSO * w_OF else 0 := by
      ext m; simp only [C_act, activeAPCapacity_def, fiberFronthaulCapacity_def]; split_ifs <;> ring
    rw [hcongr, sum_fin_ite_lt_add hM]; ring
  have hPowerCost :
      networkPowerConsumption B_s ρ_u (fun _ : Fin K ↦ η₀)
          (fun m ↦ if m.1 < M_FSO + M_OF then P_m else 0) C_act
          (fun m ↦ if m.1 < M_FSO then P_fh_FSO else if m.1 < M_FSO + M_OF then P_fh_OF else 0)
          (fun m ↦ if m.1 < M_FSO + M_OF then P_0m else 0) +
        fronthaulDeploymentCost C_act
          (fun m ↦ if m.1 < M_FSO then μ_FSO else if m.1 < M_FSO + M_OF then μ_OF else 0) =
      (K : ℝ) * ρ_u * η₀ + ((M_FSO : ℝ) + (M_OF : ℝ)) * (P_m + P_0m) +
        (M_FSO : ℝ) * gammaFSO B_s C_FSO P_fh_FSO μ_FSO +
        (M_OF : ℝ) * N * gammaOF B_s C_FSO P_fh_OF μ_OF := by
    rw [networkPowerConsumption_def, fronthaulDeploymentCost_def,
      sum_fin_ite_lt hM P_m 0, sum_fin_ite_lt hM P_0m 0,
      hsum_w P_fh_FSO P_fh_OF, hsum_w μ_FSO μ_OF, gammaFSO_def, gammaOF_def]
    simp only [userTransmitPower_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, mul_zero, add_zero]
    ring
  rw [p1ActiveObjective_def, energyEfficiency_def]
  change (B_s * uplinkSumRate ρ_u (fun _ : Fin K ↦ η₀) β_act δ_act D_act) / _ = _
  rw [hRate, hPowerCost]

/-- Table II benchmark counterexample refuting monotonicity of the variable-active-AP objective
`p1ActiveObjective` in $M_{\mathrm{FSO}}$ under all standing parameter, positivity, and ordering
hypotheses (`Manuscript.tex:122, 307, 311–318`, Table II `\label{Table:Tab2}`): at
$M = 100$, $K = 10$, $M_{\mathrm{OF}} = 48$, $N = 2$, $C_{\mathrm{FSO}} = 2$, $\beta = 10^{-11}$,
and $\delta^2 = \mathrm{table2NoisePower}$, activating all $52$ FSO links (`M_FSO = 52`) yields
strictly lower energy efficiency than switching them off (`M_FSO = 0`), because total power drops
from $110.656\,\mathrm{W}$ to $56.42\,\mathrm{W}$ while the sum spectral efficiency remains above
$2 K B_s$. -/
theorem p1ActiveObjective_lt_zero_fso_table2_counterexample :
    let M : ℕ := 100; let K : ℕ := 10; let M_FSO : ℕ := 52; let M_OF : ℕ := 48
    let C_FSO : ℝ := 2; let N : ℝ := 2
    let B_s : ℝ := 20e6; let ρ_u : ℝ := 0.1; let η : ℝ := 0.5; let β : ℝ := 1e-11
    let δSq : ℝ := table2NoisePower; let P_m : ℝ := 0.2; let P_0m : ℝ := 0.825
    let P_fh_FSO : ℝ := 0.3e-9; let P_fh_OF : ℝ := 0.25e-9
    let μ_FSO : ℝ := 0.003; let μ_OF : ℝ := 0.03
    0 < B_s ∧ 0 < ρ_u ∧ 0 ≤ η ∧ η ≤ 1 ∧ 0 < β ∧ 0 < δSq ∧
      0 ≤ P_m ∧ 0 ≤ P_0m ∧ 0 < C_FSO ∧ 1 ≤ N ∧
      0 ≤ P_fh_OF ∧ P_fh_OF ≤ P_fh_FSO ∧ 0 < μ_FSO ∧ μ_FSO ≤ μ_OF ∧
      IsFeasibleP1 M (M_FSO : ℝ) (M_OF : ℝ) N ∧
      IsFeasibleP1 M (0 : ℝ) (M_OF : ℝ) N ∧
      p1ActiveObjective (M := M) (K := K) B_s ρ_u (fun _ ↦ η) (fun _ _ ↦ β)
          (fun _ ↦ δSq) (fun _ ↦ P_m) (fun _ ↦ P_0m) C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF
          M_FSO M_OF N <
        p1ActiveObjective (M := M) (K := K) B_s ρ_u (fun _ ↦ η) (fun _ _ ↦ β)
          (fun _ ↦ δSq) (fun _ ↦ P_m) (fun _ ↦ P_0m) C_FSO P_fh_FSO P_fh_OF μ_FSO μ_OF
          0 M_OF N := by
  dsimp only
  have hδ_pos : 0 < table2NoisePower := table2NoisePower_pos
  have hδ_bounds := table2NoisePower_bounds
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hδ_pos,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by rw [isFeasibleP1_iff]; norm_num,
    by rw [isFeasibleP1_iff]; norm_num, ?_⟩
  rw [p1ActiveObjective_eq_formula (by decide), p1ActiveObjective_eq_formula (by decide)]
  set α : ℝ := (5e-12 + table2NoisePower) * 1e-11
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hαOF : alphaOF (10 : ℝ) 0.1 0.5 1e-11 table2NoisePower = α := by
    dsimp [α]; rw [alphaOF_def]; ring
  have hαFSO : alphaFSO (10 : ℝ) 0.1 0.5 1e-11 table2NoisePower 2 = α / 3 := by
    rw [alphaFSO_eq_alphaOF_div, hαOF]; norm_num
  have hΓFSO : gammaFSO 20e6 2 0.3e-9 0.003 = 9 / 500 := by norm_num [gammaFSO_def]
  have hΓOF : gammaOF 20e6 2 0.25e-9 0.03 = 7 / 100 := by norm_num [gammaOF_def]
  have hpow4 : (2 : ℝ) ^ ((2 : ℝ) * 2) - 1 = 15 := by norm_num
  simp only [Nat.cast_ofNat, Nat.cast_zero, hαFSO, hαOF, hΓFSO, hΓOF, hpow4]
  have hterm : (10 : ℝ) * 0.1 * 0.5 * (1e-11 : ℝ) ^ 2 + table2NoisePower * 1e-11 = α := by
    dsimp [α]; ring
  have h52_sinr :
      1 + ((52 + 48 : ℝ) ^ 2 * 0.1 * 0.5 * (1e-11 : ℝ) ^ 2) /
          ((52 + 48 : ℝ) * α + 52 * (α / 3) + 48 * (α / 15)) =
        1 + 5e-20 / ((1808 / 15) * α) := by ring
  have h0_sinr :
      1 + ((0 + 48 : ℝ) ^ 2 * 0.1 * 0.5 * (1e-11 : ℝ) ^ 2) /
          ((0 + 48 : ℝ) * α + 0 * (α / 3) + 48 * (α / 15)) =
        1 + 1.152e-20 / ((256 / 5) * α) := by ring
  have h52_den :
      (10 : ℝ) * 0.1 * 0.5 + (52 + 48) * (0.2 + 0.825) + 52 * (9 / 500) + 48 * 2 * (7 / 100) =
        13832 / 125 := by norm_num
  have h0_den :
      (10 : ℝ) * 0.1 * 0.5 + (0 + 48) * (0.2 + 0.825) + 0 * (9 / 500) + 48 * 2 * (7 / 100) =
        2821 / 50 := by norm_num
  rw [hterm, h52_sinr, h0_sinr, h52_den, h0_den]
  have h52_arg_pos : 0 < 1 + 5e-20 / ((1808 / 15) * α) := by positivity
  have h52_arg_lt : 1 + 5e-20 / ((1808 / 15) * α) < 9 := by
    have hdiv : 5e-20 / ((1808 / 15) * α) < 8 := by
      rw [div_lt_iff₀ (by positivity)]; dsimp [α]; linarith [hδ_bounds.1]
    linarith
  have hpow72 : (9 : ℝ) < (2 : ℝ) ^ ((7 : ℝ) / 2) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((7 : ℝ) / 2)) 2, ← Real.rpow_mul (by positivity),
      show (7 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h52_log_lt : Real.logb 2 (1 + 5e-20 / ((1808 / 15) * α)) < 7 / 2 :=
    (Real.logb_lt_iff_lt_rpow (by norm_num) h52_arg_pos).mpr (lt_trans h52_arg_lt hpow72)
  have h0_arg_gt : 4 < 1 + 1.152e-20 / ((256 / 5) * α) := by
    have hdiv : 3 < 1.152e-20 / ((256 / 5) * α) := by
      rw [lt_div_iff₀ (by positivity)]; dsimp [α]; linarith [hδ_bounds.2]
    linarith
  have h0_log_gt : 2 < Real.logb 2 (1 + 1.152e-20 / ((256 / 5) * α)) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
    calc
      (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      _ < 1 + 1.152e-20 / ((256 / 5) * α) := h0_arg_gt
  have h52_ee_lt :
      ((10 : ℝ) * 20e6 * Real.logb 2 (1 + 5e-20 / ((1808 / 15) * α))) / (13832 / 125) <
        ((10 : ℝ) * 20e6 * (7 / 2)) / (13832 / 125) := by gcongr
  have h0_ee_gt :
      ((10 : ℝ) * 20e6 * 2) / (2821 / 50) <
        ((10 : ℝ) * 20e6 * Real.logb 2 (1 + 1.152e-20 / ((256 / 5) * α))) / (2821 / 50) := by
    gcongr
  have hgap :
      ((10 : ℝ) * 20e6 * (7 / 2)) / (13832 / 125) < ((10 : ℝ) * 20e6 * 2) / (2821 / 50) := by
    norm_num
  exact h52_ee_lt.trans (hgap.trans h0_ee_gt)

end Papers.arxiv_2011_08511
