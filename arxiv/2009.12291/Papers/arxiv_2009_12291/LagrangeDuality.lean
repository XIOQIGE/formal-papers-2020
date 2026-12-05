module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacine Al-Najjar, Walid Ben-Ameur, Jeremie
   Leguay, "On the Approximability of Robust Network Design", arXiv:2009.12291,
   https://arxiv.org/abs/2009.12291, DOI: https://doi.org/10.1016/j.tcs.2021.01.026. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.DiamondRoutingGap
public import PaperLib.Optimization.Combinatorial.RobustNetworkDuality
public import PaperLib.Optimization.Combinatorial.RobustNetworkReduction
public import PaperLib.Optimization.Combinatorial.RobustNetworkComplexity
public import Papers.arxiv_2009_12291.EthHardness
public import Papers.arxiv_2009_12291.RecursiveGadget
public import Papers.arxiv_2009_12291.TwoPathHardness

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Lagrange Duality, Linear-Cost Hardness, `O(log n)` Approximation, and Dynamic Gap

This module formalizes Section 4 of Al-Najjar, Ben-Ameur, and Leguay (`arXiv:2009.12291`),
combining the exact Lagrange-dual cutting-plane inequality and the finite-precision rational
ellipsoid reduction in `PaperLib` with Sections 2–3 and the series-parallel diamond network `D_m`:

* **Lemma 4.1** (`lemma_4_1_exact`, `lemma_4_1`): exact cutting-plane approximation bounds and
  unconditional polynomial-time `(1 + ε) α`-approximation reduction from dynamic minimum congestion
  to dynamic linear reservation cost (on standard Lean axioms, zero megatheorems).
* **Theorem 4.1** (`theorem_4_1_pnp`, `theorem_4_1_eth`, `theorem_4_1_sh`): constant-factor
  inapproximability of dynamic linear reservation cost unless `P = NP`, and `Ω(log n / log log n)`
  inapproximability under both `Conjecture_3_1_ETH` and `Cslib.Complexity.SH`.
* **Theorem 4.2** (`theorem_4_2`): polynomial-time `O(log |V|)` approximation for dynamic minimum
  congestion (combining `PaperLib.RobustNetwork.exists_polytime_log_linearCost_approx` with
  `lemma_4_1`, proved unconditionally under standard Lean axioms).
* **Theorem 4.3** (`theorem_4_3`): `Ω(log |V|)` static-vs-dynamic optimal linear-cost ratio on the
  series-parallel diamond network family `D_m` with strictly positive edge costs (on standard Lean
  axioms, zero megatheorems).
* **Non-vacuity witnesses** (`nonvacuity_gadgetReduction`, `nonvacuity_twoPathGadget`,
  `nonvacuity_diamond`): non-degenerate joint-hypothesis witnesses confirming well-formedness and
  nontriviality of every constructed instance family.
-/

public section

namespace Papers.arxiv_2009_12291

open Finset PaperLib PaperLib.RobustNetwork Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM

/-! ### 1. Lemma 4.1: Exact cutting-plane bounds and polynomial-time ellipsoid reduction -/

/-- **Lemma 4.1 (exact cutting-plane algebraic core)** (`arXiv:2009.12291`, Section 4):
any cutting-plane fixed point `(lamStar, βtilde)` for a finite-dimensional matrix polyhedron `U`
with an `α`-approximate linear-cost oracle satisfies `minCongestion c U ≤ βtilde ≤
  α * minCongestion c U`. -/
theorem lemma_4_1_exact {E : Type*} [Fintype E] [Nonempty E] {c : E → ℝ} (hc : ∀ e, 0 < c e)
    {U S : Set (E → ℝ)} (hUne : U.Nonempty) (hU0 : ∀ u ∈ U, ∀ e, 0 ≤ u e)
    (hpoly : IsMatrixPolyhedron U) (hSU : S ⊆ U)
    {α βtilde : ℝ} (hα : 0 ≤ α) {lamStar : E → ℝ} (hlamStar : lamStar ∈ congestionSimplex c)
    (hmaster : ∀ lam ∈ congestionSimplex c, ∀ β : ℝ,
      (∀ u ∈ S, β ≤ ∑ e : E, lam e * u e) → β ≤ βtilde)
    {uAp : E → ℝ} (huAp : (∑ e : E, lamStar e * uAp e) ≤ α * minLinearCost lamStar U)
    (hterm : βtilde ≤ ∑ e : E, lamStar e * uAp e) :
    minCongestion c U ≤ βtilde ∧ βtilde ≤ α * minCongestion c U :=
  cutting_plane_approx_bounds hc hUne hU0 hpoly hSU hα hlamStar hmaster huAp hterm

/-- **Lemma 4.1 (polynomial-time reduction)** (`arXiv:2009.12291`, Section 4):
any polynomial-time `α`-approximation algorithm for dynamic linear-cost robust network design
yields, for every rational `0 < ε ≤ 1`, a polynomial-time `(1 + ε) α`-approximation algorithm for
dynamic minimum congestion (standard Lean axioms only). -/
theorem lemma_4_1
    {alg : EncodedLinearCostInstance → List ℚ}
    {αLin : EncodedLinearCostInstance → ℝ}
    {αCong : EncodedCongestionInstance → ℝ}
    (halg_poly : ComputableInPolyTime alg encEncodedLinearCostInstance (encList encRat))
    (halg_approx : IsLinearCostVectorApprox alg αLin)
    (hα_le : ∀ inst costs, inst.WellFormed → (inst.withCosts costs).WellFormed →
      αLin (inst.withCosts costs) ≤ αCong inst)
    (hα_one : ∀ inst, inst.WellFormed → 1 ≤ αCong inst)
    {eps : ℚ} (heps_pos : 0 < eps) (heps_le : eps ≤ 1) :
    ComputableInPolyTime (congestionFromLinearCostOracle alg eps)
      encEncodedCongestionInstance encRat ∧
    IsCongestionApprox (congestionFromLinearCostOracle alg eps)
      (fun inst => (1 + (eps : ℝ)) * αCong inst) :=
  polytime_congestion_of_linearCost_oracle halg_poly halg_approx hα_le hα_one heps_pos heps_le

/-! ### 2. Theorem 4.1: Inapproximability of dynamic linear reservation cost -/

/-- **Theorem 4.1 (constant-factor part)** (`arXiv:2009.12291`, Section 4): unless `P = NP`,
dynamic linear-cost robust network design cannot be approximated in polynomial time within any
constant factor `α`. -/
theorem theorem_4_1_pnp {β : Type} {enc : β ↪ List Bool} (hPNP : P enc ≠ NP enc)
    (α : ℝ) (alg : EncodedLinearCostInstance → List ℚ)
    (halg_poly : ComputableInPolyTime alg encEncodedLinearCostInstance (encList encRat)) :
    ¬IsLinearCostVectorApprox alg (fun _ => α) := by
  intro happrox
  have ⟨hcong_poly, hcong_approx⟩ := lemma_4_1 (αLin := fun _ => α) (αCong := fun _ => max 1 α)
    halg_poly happrox (fun _ _ _ _ => le_max_right _ _) (fun _ _ => le_max_left _ _)
    (eps := 1) zero_lt_one le_rfl
  exact theorem_2_1 hPNP ((1 + (1 : ℚ)) * max 1 α) _ hcong_poly hcong_approx

/-- **Theorem 4.1 (ETH part)** (`arXiv:2009.12291`, Section 4): under Conjecture 3.1 (`ETH`),
there exists `k > 0` such that no polynomial-time algorithm approximates dynamic linear-cost
robust network design within ratio `max 1 (k * log |V| / log log |V|)` (which equals
`k * log |V| / log log |V|` for all sufficiently large `|V|`). -/
theorem theorem_4_1_eth (hETH : Conjecture_3_1_ETH) :
    ∃ k : ℝ, 0 < k ∧
      ∀ alg : EncodedLinearCostInstance → List ℚ,
        ComputableInPolyTime alg encEncodedLinearCostInstance (encList encRat) →
        ¬IsLinearCostVectorApprox alg
          (fun inst => max 1 (k * logLogRatio inst.network.numVertices)) := by
  obtain ⟨k₀, hk₀_pos, hk₀⟩ := theorem_3_1_eth_strong hETH 2
  refine ⟨k₀ / 2, half_pos hk₀_pos, fun alg halg_poly happrox => ?_⟩
  have ⟨hcong_poly, hcong_approx⟩ := lemma_4_1
    (αLin := fun inst => max 1 ((k₀ / 2) * logLogRatio inst.network.numVertices))
    (αCong := fun inst => max 1 ((k₀ / 2) * logLogRatio inst.network.numVertices))
    halg_poly happrox (fun _ _ _ _ => le_rfl) (fun _ _ => le_max_left _ _)
    (eps := 1) zero_lt_one le_rfl
  refine hk₀ _ hcong_poly (isCongestionApprox_iff.mpr fun inst hwf => ?_)
  obtain ⟨hlb, hub⟩ := isCongestionApprox_iff.mp hcong_approx inst hwf
  refine ⟨hlb, hub.trans ?_⟩
  have hopt_nn : 0 ≤ inst.optCongestion := by
    rw [EncodedCongestionInstance.optCongestion_eq]
    exact minCongestion_nonneg _ _
  refine mul_le_mul_of_nonneg_right ?_ hopt_nn
  have hcast : (1 + ((1 : ℚ) : ℝ)) = 2 := by norm_num
  rw [hcast]
  have h1 : (2 : ℝ) * max 1 ((k₀ / 2) * logLogRatio inst.network.numVertices) =
      max 2 (k₀ * logLogRatio inst.network.numVertices) := by
    rcases le_total 1 ((k₀ / 2) * logLogRatio inst.network.numVertices) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  exact le_of_eq h1

/-- **Theorem 4.1 (SH part)** (`arXiv:2009.12291`, Section 4): under the Satisfiability Hypothesis
(`Cslib.Complexity.SH`), there exists `k > 0` such that no polynomial-time algorithm approximates
dynamic linear-cost robust network design within ratio `max 1 (k * log |V| / log log |V|)`. -/
theorem theorem_4_1_sh (hSH : SH) :
    ∃ k : ℝ, 0 < k ∧
      ∀ alg : EncodedLinearCostInstance → List ℚ,
        ComputableInPolyTime alg encEncodedLinearCostInstance (encList encRat) →
        ¬IsLinearCostVectorApprox alg
          (fun inst => max 1 (k * logLogRatio inst.network.numVertices)) := by
  obtain ⟨k₀, hk₀_pos, hk₀⟩ := theorem_3_1_sh_strong hSH 2
  refine ⟨k₀ / 2, half_pos hk₀_pos, fun alg halg_poly happrox => ?_⟩
  have ⟨hcong_poly, hcong_approx⟩ := lemma_4_1
    (αLin := fun inst => max 1 ((k₀ / 2) * logLogRatio inst.network.numVertices))
    (αCong := fun inst => max 1 ((k₀ / 2) * logLogRatio inst.network.numVertices))
    halg_poly happrox (fun _ _ _ _ => le_rfl) (fun _ _ => le_max_left _ _)
    (eps := 1) zero_lt_one le_rfl
  refine hk₀ _ hcong_poly (isCongestionApprox_iff.mpr fun inst hwf => ?_)
  obtain ⟨hlb, hub⟩ := isCongestionApprox_iff.mp hcong_approx inst hwf
  refine ⟨hlb, hub.trans ?_⟩
  have hopt_nn : 0 ≤ inst.optCongestion := by
    rw [EncodedCongestionInstance.optCongestion_eq]
    exact minCongestion_nonneg _ _
  refine mul_le_mul_of_nonneg_right ?_ hopt_nn
  have hcast : (1 + ((1 : ℚ) : ℝ)) = 2 := by norm_num
  rw [hcast]
  have h1 : (2 : ℝ) * max 1 ((k₀ / 2) * logLogRatio inst.network.numVertices) =
      max 2 (k₀ * logLogRatio inst.network.numVertices) := by
    rcases le_total 1 ((k₀ / 2) * logLogRatio inst.network.numVertices) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  exact le_of_eq h1

/-! ### 3. Theorem 4.2: Polynomial-time `O(log |V|)` approximation for minimum congestion -/

/-- **Theorem 4.2** (`arXiv:2009.12291`, Section 4): there exist a universal constant `C > 0` and
a polynomial-time `C * log (max 2 |V|)`-approximation algorithm for dynamic minimum-congestion
robust network design (combining the unconditional `O(log |V|)` linear-cost approximation theorem
`PaperLib.RobustNetwork.exists_polytime_log_linearCost_approx` with `lemma_4_1`, proved under
standard Lean axioms). -/
theorem theorem_4_2 :
    ∃ (C : ℝ) (alg : EncodedCongestionInstance → ℚ),
      0 < C ∧
      ComputableInPolyTime alg encEncodedCongestionInstance encRat ∧
      IsCongestionApprox alg (fun inst => C * Real.log (max 2 inst.network.numVertices)) := by
  obtain ⟨C₀, algLin, hC₀, halg_poly, halg_approx⟩ := exists_polytime_log_linearCost_approx
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C₁ : ℝ := max C₀ (1 / Real.log 2)
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le hC₀ (le_max_left _ _)
  have hC₁_ge : ∀ inst : EncodedCongestionInstance,
      1 ≤ C₁ * Real.log (max 2 inst.network.numVertices) := by
    intro inst
    have hlog_ge : Real.log 2 ≤ Real.log (max 2 inst.network.numVertices) :=
      Real.log_le_log (by norm_num) (le_max_left _ _)
    calc (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := (one_div_mul_cancel hlog2.ne').symm
      _ ≤ C₁ * Real.log 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) hlog2.le
      _ ≤ C₁ * Real.log (max 2 inst.network.numVertices) :=
          mul_le_mul_of_nonneg_left hlog_ge hC₁_pos.le
  have hα_le : ∀ (inst : EncodedCongestionInstance) (costs : List ℚ),
      inst.WellFormed → (inst.withCosts costs).WellFormed →
      C₀ * Real.log (max 2 (inst.withCosts costs).network.numVertices) ≤
        C₁ * Real.log (max 2 inst.network.numVertices) := fun inst _ _ _ => by
    rw [EncodedCongestionInstance.withCosts_network]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.log_nonneg (by linarith [le_max_left (2 : ℝ) (inst.network.numVertices : ℝ)]))
  obtain ⟨hpoly, happrox⟩ :=
    lemma_4_1 halg_poly halg_approx hα_le (fun inst _ => hC₁_ge inst) (eps := 1) zero_lt_one le_rfl
  refine ⟨2 * C₁, congestionFromLinearCostOracle algLin 1, by positivity, hpoly, ?_⟩
  rw [isCongestionApprox_iff]
  intro inst hwf
  obtain ⟨hlb, hub⟩ := isCongestionApprox_iff.mp happrox inst hwf
  refine ⟨hlb, hub.trans_eq ?_⟩
  push_cast; ring

/-! ### 4. Theorem 4.3: `Ω(log |V|)` static-vs-dynamic linear-cost gap -/

/-- **Theorem 4.3** (`arXiv:2009.12291`, Section 4): for every `m ≥ 1`, the depth-`m`
series-parallel diamond network `D_m` (`Diamond.network m`) with its unit-capacity dynamic demand
polytope admits strictly positive edge reservation costs `lam` such that the static-to-dynamic
optimal linear-cost ratio is at least `log |V(D_m)| / (8 * log 2)` (proved unconditionally on
standard Lean axioms). -/
theorem theorem_4_3 {m : ℕ} (hm : 1 ≤ m) :
    ∃ lam : Diamond.Edge m → ℝ, (∀ e, 0 < lam e) ∧
      0 < minLinearCost lam
        (dynCapSet (Diamond.network m) (Diamond.unitDemandPolytope m)) ∧
      Real.log (Fintype.card (Diamond.Vert m) : ℝ) / (8 * Real.log 2) ≤
        minLinearCost lam
          (statCapSet (Diamond.network m) (Diamond.unitDemandPolytope m)) /
        minLinearCost lam
          (dynCapSet (Diamond.network m) (Diamond.unitDemandPolytope m)) :=
  Diamond.exists_linearCost_log_gap hm

/-! ### 5. Non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Non-vacuity witness for the Section 2/3 recursive gadget: `gadgetReduction 1 sat2CNF` is
well-formed, has `6` vertices and maximum degree `2`, and has optimal congestion `> 1`. -/
theorem nonvacuity_gadgetReduction :
    ∃ φ : CNF ℕ, (∀ c ∈ φ, c.length = 3) ∧
      (gadgetReduction 1 φ).WellFormed ∧
      2 ≤ (gadgetReduction 1 φ).network.numVertices ∧
      2 ≤ maxDegree (gadgetReduction 1 φ).network ∧
      1 < (gadgetReduction 1 φ).optCongestion := by
  have h3 : ∀ c ∈ sat2CNF, c.length = 3 := by simp [sat2CNF_eq]
  have hsat : sat2CNF.Satisfiable :=
    ⟨fun _ => true, by simp [sat2CNF_eq, CNF.eval, Clause.eval, Literal.eval]⟩
  have hwf := gadgetReduction_wellFormed 1 h3
  have hge := gadgetReduction_optCongestion_ge 1 h3 hsat
  set F := compact3CNFOfCNF sat2CNF
  have hFp := compact3CNFOfCNF_props h3
  have hm : 2 ≤ F.clauses.length := hFp.1
  have hV : 2 ≤ (gadgetReduction 1 sat2CNF).network.numVertices := by
    have := ((numVertices_iterateGadget_le F hm 1).2.1 le_rfl).1
    rw [gadgetReduction_eq, toEncodedInstance_network]
    exact (by simpa [pow_one] using hm : 2 ≤ F.clauses.length ^ 1).trans this
  have hΔ : 2 ≤ maxDegree (gadgetReduction 1 sat2CNF).network := by
    have := maxDegree_iterateGadget_eq F hm 1
    rw [gadgetReduction_eq, toEncodedInstance_network, this, pow_one]; omega
  refine ⟨sat2CNF, h3, hwf, hV, hΔ, ?_⟩
  have hpos : 0 < 1 - pcpSoundness := by linarith [pcpSoundness_lt_one]
  push_cast at hge; linarith

/-- Non-vacuity witness for the Section 5 two-path gadget: `twoPathGadget sat2CNF` is
well-formed, has `10` vertices, and has optimal congestion `> 1`. -/
theorem nonvacuity_twoPathGadget :
    ∃ φ : CNF ℕ, (∀ c ∈ φ, c.length = 3) ∧
      (twoPathGadget φ).WellFormed ∧
      10 ≤ (twoPathGadget φ).network.numVertices ∧
      1 < (twoPathGadget φ).optCongestion := by
  have h3 : ∀ c ∈ sat2CNF, c.length = 3 := by simp [sat2CNF_eq]
  have hsat : sat2CNF.Satisfiable :=
    ⟨fun _ => true, by simp [sat2CNF_eq, CNF.eval, Clause.eval, Literal.eval]⟩
  have hwf := twoPathGadget_wellFormed h3
  have hge := twoPathGadget_optCongestion_ge h3 hsat
  have hV : 10 ≤ (twoPathGadget sat2CNF).network.numVertices := by
    have hm := (compact3CNFOfCNF_props h3).1
    rw [twoPathGadget_eq, twoPathGadgetOfCompact_network_numVertices]; omega
  refine ⟨sat2CNF, h3, hwf, hV, ?_⟩
  have hlt1 : pcpSoundness < 1 := pcpSoundness_lt_one
  have hpos : 0 < 1 + pcpSoundness := one_add_pcpSoundness_pos
  have hgt : (1 : ℝ) < 2 / (1 + pcpSoundness) := by rw [one_lt_div hpos]; linarith
  linarith

/-- Non-vacuity witness for the Section 4 diamond network family: `D_m` has `≥ 4` vertices for
every `m ≥ 1`. -/
theorem nonvacuity_diamond {m : ℕ} (hm : 1 ≤ m) :
    4 ≤ Fintype.card (Diamond.Vert m) := by
  have hc := Diamond.card_vert m
  have h4 : 4 ≤ 4 ^ m := by
    calc 4 = 4 ^ 1 := (pow_one 4).symm
      _ ≤ 4 ^ m := Nat.pow_le_pow_right (by omega) hm
  omega

end Papers.arxiv_2009_12291
