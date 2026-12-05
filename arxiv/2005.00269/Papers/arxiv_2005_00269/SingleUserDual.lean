module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Mingzhe Chen, Walid Saad, Wei
   Xu, Mohammad Shikh-Bahaei, H. Vincent Poor, Shuguang Cui, "Energy-Efficient Wireless
   Communications with Distributed Reconfigurable Intelligent Surfaces", arXiv:2005.00269 (v1),
   https://arxiv.org/abs/2005.00269. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2005_00269.SingleUserOnOff
public import Papers.arxiv_2005_00269.SingleUserPhase
public import Papers.arxiv_2005_00269.SingleUserPower
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Lagrangian Dual Method, Integrality-Gap Counterexample, and Alternating RIS Optimization

Formalizes the Lagrangian dual method, closed-form dual-primal maximizers, projected subgradient
update, outer Dinkelbach iteration, and single-user alternating optimization of Yang et al.,
*Energy-Efficient Wireless Communications with Distributed Reconfigurable Intelligent Surfaces*
(`arXiv:2005.00269v1`, Subsections III-B and III-C), under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2005_00269.InDualBoxDomain`, `onOffLagrangian`, `onOffDualFunc`, `switchCoeffC`,
  `pairSwitchCoeff`, `onOffLagrangian_eq_separable`: Lagrangian dual and separable decomposition.
- `Papers.arxiv_2005_00269.dualPrimalX`, `dualPrimalY`, `dualPrimalZ`,
  `theorem2_lagrangian_maximizer`, `theorem2_lagrangian_maximizer_unique`,
  `OnOffComplementarySlackness`, `theorem2_integer_optimal_of_complementarySlackness`,
  `theorem2_integer_optimal_of_saddle`: box maximizers and repaired integer optimality.
- `Papers.arxiv_2005_00269.counterexampleNet`, `exists_saddle_witness_L2_M2`,
  `counterexample_strict_integrality_gap_and_dual_infeasible`: integrality-gap counterexample and
  2-RIS saddle witness.
- `Papers.arxiv_2005_00269.dualSubgradientStep`, `algo2DinkelbachUpdate`,
  `algo2_dinkelbach_monotone_and_tendsto`, `IsAlgo3Sequence`, `algo3_feasible_monotone_and_tendsto`,
  `algo3PhaseUpdate`, `algo3PowerUpdate`, `feasibleOnOffFinset`, `algo3OnOffUpdate`,
  `algo3ConcreteIter`, `algo3_concrete_isAlgo3Sequence_and_tendsto`: subgradient step, Dinkelbach
  loop, and concrete alternating convergence.

## Source correspondence
- Subsections III-B and III-C (`RIS_EE_version3.tex:709–901`): Theorem 2, Eqs. (29)–(40),
  Algorithm 2, and Algorithm 3.
-/

public section
namespace Papers.arxiv_2005_00269
open Finset
variable {L M : ℕ} {N : Fin L → ℕ}

/-! ### Part 3A: Dual Box Domain, Lagrangian, Switch Coefficients, and Separable Decomposition -/

/-- Box domain for the inner Lagrangian maximization over $(\boldsymbol{x}, y, \boldsymbol{z})$. -/
def InDualBoxDomain (net : RISNetwork 1 L M N) (p₁ : ℝ) (x : Fin L → ℝ) (y : ℝ)
    (z : RISPair L → ℝ) : Prop :=
  minChannelGainAux net p₁ ≤ y ∧ (∀ q, z q ∈ Set.Icc 0 1) ∧ ∀ l, x l ∈ Set.Icc 0 1
theorem InDualBoxDomain_def : @InDualBoxDomain L M N = fun net p₁ x y z ↦
    minChannelGainAux net p₁ ≤ y ∧ (∀ q, z q ∈ Set.Icc 0 1) ∧ ∀ l, x l ∈ Set.Icc 0 1 := by rfl
@[simp, grind =] theorem inDualBoxDomain_iff (net : RISNetwork 1 L M N) (p₁ : ℝ) (x : Fin L → ℝ)
    (y : ℝ) (z : RISPair L → ℝ) : InDualBoxDomain net p₁ x y z ↔
      minChannelGainAux net p₁ ≤ y ∧ (∀ q, z q ∈ Set.Icc 0 1) ∧ ∀ l, x l ∈ Set.Icc 0 1 := by rfl
/-- Every relaxed-feasible tuple in `FeasibleRelaxedOnOff` belongs to `InDualBoxDomain`. -/
theorem inDualBoxDomain_of_feasibleRelaxedOnOff {net : RISNetwork 1 L M N}
    {θ : ∀ l, Fin (N l) → ℝ} {p₁ : ℝ} {x : Fin L → ℝ} {y : ℝ} {z : RISPair L → ℝ}
    (h : FeasibleRelaxedOnOff net θ p₁ x y z) : InDualBoxDomain net p₁ x y z := by
  obtain ⟨_, hmc, hmin, hx⟩ := (feasibleRelaxedOnOff_iff net θ p₁ x y z).mp h
  exact ⟨hmin, fun q ↦ ((isMcCormickPair_iff x z).mp hmc q).2.1, hx⟩
/-- Partial Lagrangian of the relaxed linearized RIS on-off subproblem. -/
noncomputable def onOffLagrangian (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    (p₁ lam : ℝ) (x : Fin L → ℝ) (y : ℝ) (z : RISPair L → ℝ) (α : ℝ)
    (κ₁ κ₂ κ₃ : RISPair L → ℝ) : ℝ :=
  onOffDinkelbachObj net p₁ lam (x, y) + α * (linearizedChannelGain net θ x z - y) +
    ∑ q, (κ₁ q * (z q - x q.1.1 - x q.1.2 + 1) + κ₂ q * (x q.1.1 - z q) + κ₃ q * (x q.1.2 - z q))
theorem onOffLagrangian_def : @onOffLagrangian L M N = fun net θ p₁ lam x y z α κ₁ κ₂ κ₃ ↦
    onOffDinkelbachObj net p₁ lam (x, y) + α * (linearizedChannelGain net θ x z - y) + ∑ q,
      (κ₁ q * (z q - x q.1.1 - x q.1.2 + 1) + κ₂ q * (x q.1.1 - z q) +
        κ₃ q * (x q.1.2 - z q)) := by rfl
@[simp, grind =] theorem onOffLagrangian_apply (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    (p₁ lam : ℝ) (x : Fin L → ℝ) (y : ℝ) (z : RISPair L → ℝ) (α : ℝ) (κ₁ κ₂ κ₃ : RISPair L → ℝ) :
    onOffLagrangian net θ p₁ lam x y z α κ₁ κ₂ κ₃ = onOffDinkelbachObj net p₁ lam (x, y) +
      α * (linearizedChannelGain net θ x z - y) + ∑ q, (κ₁ q * (z q - x q.1.1 - x q.1.2 + 1) +
        κ₂ q * (x q.1.1 - z q) + κ₃ q * (x q.1.2 - z q)) := by rfl
/-- Dual objective function maximizing `onOffLagrangian` over `InDualBoxDomain`. -/
noncomputable def onOffDualFunc (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    (p₁ lam α : ℝ) (κ₁ κ₂ κ₃ : RISPair L → ℝ) : ℝ :=
  sSup ((fun w : (Fin L → ℝ) × ℝ × (RISPair L → ℝ) ↦
    onOffLagrangian net θ p₁ lam w.1 w.2.1 w.2.2 α κ₁ κ₂ κ₃) ''
      {w | InDualBoxDomain net p₁ w.1 w.2.1 w.2.2})
theorem onOffDualFunc_def : @onOffDualFunc L M N = fun net θ p₁ lam α κ₁ κ₂ κ₃ ↦
    sSup ((fun w : (Fin L → ℝ) × ℝ × (RISPair L → ℝ) ↦
      onOffLagrangian net θ p₁ lam w.1 w.2.1 w.2.2 α κ₁ κ₂ κ₃) ''
        {w | InDualBoxDomain net p₁ w.1 w.2.1 w.2.2}) := by rfl
@[simp, grind =] theorem onOffDualFunc_apply (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    (p₁ lam α : ℝ) (κ₁ κ₂ κ₃ : RISPair L → ℝ) : onOffDualFunc net θ p₁ lam α κ₁ κ₂ κ₃ =
      sSup ((fun w : (Fin L → ℝ) × ℝ × (RISPair L → ℝ) ↦
        onOffLagrangian net θ p₁ lam w.1 w.2.1 w.2.2 α κ₁ κ₂ κ₃) ''
          {w | InDualBoxDomain net p₁ w.1 w.2.1 w.2.2}) := by rfl
/-- Primal switch coefficient $C_l$ multiplying $x_l$ in the Lagrangian decomposition. -/
noncomputable def switchCoeffC (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ) (lam α : ℝ)
    (κ₁ κ₂ κ₃ : RISPair L → ℝ) (l : Fin L) : ℝ :=
  -lam * (N l : ℝ) * net.P_R + α * quadCoeffDl net θ l +
    (∑ m : {m : Fin L // m < l}, (κ₂ ⟨(l, m.1), m.2⟩ - κ₁ ⟨(l, m.1), m.2⟩)) +
    ∑ m : {m : Fin L // l < m}, (κ₃ ⟨(m.1, l), m.2⟩ - κ₁ ⟨(m.1, l), m.2⟩)
theorem switchCoeffC_def : @switchCoeffC L M N = fun net θ lam α κ₁ κ₂ κ₃ l ↦
    -lam * (N l : ℝ) * net.P_R + α * quadCoeffDl net θ l +
      (∑ m : {m : Fin L // m < l}, (κ₂ ⟨(l, m.1), m.2⟩ - κ₁ ⟨(l, m.1), m.2⟩)) +
      ∑ m : {m : Fin L // l < m}, (κ₃ ⟨(m.1, l), m.2⟩ - κ₁ ⟨(m.1, l), m.2⟩) := by rfl
@[simp, grind =] theorem switchCoeffC_apply (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    (lam α : ℝ) (κ₁ κ₂ κ₃ : RISPair L → ℝ) (l : Fin L) : switchCoeffC net θ lam α κ₁ κ₂ κ₃ l =
      -lam * (N l : ℝ) * net.P_R + α * quadCoeffDl net θ l +
        (∑ m : {m : Fin L // m < l}, (κ₂ ⟨(l, m.1), m.2⟩ - κ₁ ⟨(l, m.1), m.2⟩)) +
        ∑ m : {m : Fin L // l < m}, (κ₃ ⟨(m.1, l), m.2⟩ - κ₁ ⟨(m.1, l), m.2⟩) := by rfl
/-- Boundary formula for $C_l$ at the first RIS index ($l = 0$ in `Fin L`). -/
theorem switchCoeffC_first (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ) (lam α : ℝ)
    (κ₁ κ₂ κ₃ : RISPair L → ℝ) {l : Fin L} (hl : l.1 = 0) : switchCoeffC net θ lam α κ₁ κ₂ κ₃ l =
      -lam * (N l : ℝ) * net.P_R + α * quadCoeffDl net θ l +
        ∑ m : {m : Fin L // l < m}, (κ₃ ⟨(m.1, l), m.2⟩ - κ₁ ⟨(m.1, l), m.2⟩) := by
  rw [switchCoeffC_apply]; have : IsEmpty {m : Fin L // m < l} := ⟨fun m ↦ by omega⟩; simp
/-- Interior formula for $C_l$ when $0 < l < L - 1$ (both lower and upper pair sums nonempty). -/
theorem switchCoeffC_middle (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ) (lam α : ℝ)
    (κ₁ κ₂ κ₃ : RISPair L → ℝ) {l : Fin L} (hlo : 0 < l.1) (hhi : l.1 + 1 < L) :
    Nonempty {m : Fin L // m < l} ∧ Nonempty {m : Fin L // l < m} ∧
      switchCoeffC net θ lam α κ₁ κ₂ κ₃ l = -lam * (N l : ℝ) * net.P_R + α * quadCoeffDl net θ l +
        (∑ m : {m : Fin L // m < l}, (κ₂ ⟨(l, m.1), m.2⟩ - κ₁ ⟨(l, m.1), m.2⟩)) +
        ∑ m : {m : Fin L // l < m}, (κ₃ ⟨(m.1, l), m.2⟩ - κ₁ ⟨(m.1, l), m.2⟩) :=
  ⟨⟨⟨⟨0, by omega⟩, hlo⟩⟩, ⟨⟨⟨l.1 + 1, hhi⟩, Nat.lt_succ_self l.1⟩⟩, rfl⟩
/-- Boundary formula for $C_l$ at the last RIS index ($l + 1 = L$ in `Fin L`). -/
theorem switchCoeffC_last (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ) (lam α : ℝ)
    (κ₁ κ₂ κ₃ : RISPair L → ℝ) {l : Fin L} (hl : l.1 + 1 = L) :
    switchCoeffC net θ lam α κ₁ κ₂ κ₃ l = -lam * (N l : ℝ) * net.P_R + α * quadCoeffDl net θ l +
      ∑ m : {m : Fin L // m < l}, (κ₂ ⟨(l, m.1), m.2⟩ - κ₁ ⟨(l, m.1), m.2⟩) := by
  rw [switchCoeffC_apply]
  have : IsEmpty {m : Fin L // l < m} := ⟨fun ⟨m, hm⟩ ↦ by have := m.2; omega⟩; simp
/-- Pairwise switch coefficient multiplying $z_{lm}$ in the Lagrangian decomposition. -/
noncomputable def pairSwitchCoeff (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ) (α : ℝ)
    (κ₁ κ₂ κ₃ : RISPair L → ℝ) (q : RISPair L) : ℝ :=
  α * quadCoeffDlm net θ q + κ₁ q - κ₂ q - κ₃ q
theorem pairSwitchCoeff_def : @pairSwitchCoeff L M N =
    fun net θ α κ₁ κ₂ κ₃ q ↦ α * quadCoeffDlm net θ q + κ₁ q - κ₂ q - κ₃ q := by rfl
@[simp, grind =] theorem pairSwitchCoeff_apply (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    (α : ℝ) (κ₁ κ₂ κ₃ : RISPair L → ℝ) (q : RISPair L) :
    pairSwitchCoeff net θ α κ₁ κ₂ κ₃ q = α * quadCoeffDlm net θ q + κ₁ q - κ₂ q - κ₃ q := by rfl
private theorem sum_pair_fst_mul (F : RISPair L → ℝ) (x : Fin L → ℝ) :
    (∑ l, (∑ m : {m : Fin L // m < l}, F ⟨(l, m.1), m.2⟩) * x l) = ∑ q, F q * x q.1.1 := by
  have hrow : ∀ l : Fin L, (∑ m : {m : Fin L // m < l}, F ⟨(l, m.1), m.2⟩) =
      ∑ q ∈ univ.filter (fun q : RISPair L ↦ q.1.1 = l), F q := fun l ↦
    sum_bij (fun m _ ↦ ⟨(l, m.1), m.2⟩) (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _, rfl⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).2)
      (fun q hq ↦ ⟨⟨q.1.2, (mem_filter.mp hq).2 ▸ q.2⟩, mem_univ _,
        Subtype.ext (Prod.ext (mem_filter.mp hq).2.symm rfl)⟩) (fun _ _ ↦ rfl)
  simp_rw [hrow, sum_filter, sum_mul, ite_zero_mul]; rw [sum_comm]; simp
private theorem sum_pair_snd_mul (F : RISPair L → ℝ) (x : Fin L → ℝ) :
    (∑ l, (∑ m : {m : Fin L // l < m}, F ⟨(m.1, l), m.2⟩) * x l) = ∑ q, F q * x q.1.2 := by
  have hcol : ∀ l : Fin L, (∑ m : {m : Fin L // l < m}, F ⟨(m.1, l), m.2⟩) =
      ∑ q ∈ univ.filter (fun q : RISPair L ↦ q.1.2 = l), F q := fun l ↦
    sum_bij (fun m _ ↦ ⟨(m.1, l), m.2⟩) (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _, rfl⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).1)
      (fun q hq ↦ ⟨⟨q.1.1, (mem_filter.mp hq).2 ▸ q.2⟩, mem_univ _,
        Subtype.ext (Prod.ext rfl (mem_filter.mp hq).2.symm)⟩) (fun _ _ ↦ rfl)
  simp_rw [hcol, sum_filter, sum_mul, ite_zero_mul]; rw [sum_comm]; simp
/-- Separable decomposition of `onOffLagrangian` in $y$, $x_l$, and $z_{lm}$. -/
theorem onOffLagrangian_eq_separable (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    (p₁ lam : ℝ) (x : Fin L → ℝ) (y : ℝ) (z : RISPair L → ℝ) (α : ℝ) (κ₁ κ₂ κ₃ : RISPair L → ℝ) :
    onOffLagrangian net θ p₁ lam x y z α κ₁ κ₂ κ₃ = (onOffAuxRate net p₁ y - α * y) +
      (∑ l, switchCoeffC net θ lam α κ₁ κ₂ κ₃ l * x l) +
      (∑ q, pairSwitchCoeff net θ α κ₁ κ₂ κ₃ q * z q) +
      (-lam * (net.μ * p₁ + net.P_user 0 + net.P_B) + α * quadCoeffD0 net + ∑ q, κ₁ q) := by
  rw [onOffLagrangian_apply, onOffDinkelbachObj_apply, singleUserPower_apply,
    risPowerConsumption_apply, linearizedChannelGain_apply]
  have hx_sum : (∑ l, switchCoeffC net θ lam α κ₁ κ₂ κ₃ l * x l) =
      -lam * (∑ l, x l * (N l : ℝ) * net.P_R) + α * (∑ l, quadCoeffDl net θ l * x l) +
        (∑ q, (κ₂ q - κ₁ q) * x q.1.1) + ∑ q, (κ₃ q - κ₁ q) * x q.1.2 := by
    simp only [switchCoeffC_apply, add_mul, sum_add_distrib, mul_sum]
    rw [sum_pair_fst_mul (fun q ↦ κ₂ q - κ₁ q) x, sum_pair_snd_mul (fun q ↦ κ₃ q - κ₁ q) x,
      show (∑ l, -lam * (N l : ℝ) * net.P_R * x l) = ∑ l, -lam * (x l * (N l : ℝ) * net.P_R) from
        sum_congr rfl fun _ _ ↦ by ring,
      show (∑ l, α * quadCoeffDl net θ l * x l) = ∑ l, α * (quadCoeffDl net θ l * x l) from
        sum_congr rfl fun _ _ ↦ by ring]
  have hz_sum : α * (∑ q, quadCoeffDlm net θ q * z q) + (∑ q, (κ₁ q * (z q - x q.1.1 - x q.1.2 + 1)
        + κ₂ q * (x q.1.1 - z q) + κ₃ q * (x q.1.2 - z q))) =
      (∑ q, pairSwitchCoeff net θ α κ₁ κ₂ κ₃ q * z q) + (∑ q, (κ₂ q - κ₁ q) * x q.1.1) +
        (∑ q, (κ₃ q - κ₁ q) * x q.1.2) + ∑ q, κ₁ q := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by rw [pairSwitchCoeff_apply]; ring
  linarith [hx_sum, hz_sum]

/-! ### Part 3B: Closed-Form Dual-Primal Maximizers and Repaired Optimality Theorem -/

/-- Closed-form Lagrangian maximizer for the RIS on-off vector $\boldsymbol{x}$. -/
noncomputable def dualPrimalX (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ) (lam α : ℝ)
    (κ₁ κ₂ κ₃ : RISPair L → ℝ) (l : Fin L) : ℝ :=
  if 0 < switchCoeffC net θ lam α κ₁ κ₂ κ₃ l then 1 else 0
theorem dualPrimalX_def : @dualPrimalX L M N = fun net θ lam α κ₁ κ₂ κ₃ l ↦
    if 0 < switchCoeffC net θ lam α κ₁ κ₂ κ₃ l then 1 else 0 := by rfl
@[simp, grind =] theorem dualPrimalX_apply (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    (lam α : ℝ) (κ₁ κ₂ κ₃ : RISPair L → ℝ) (l : Fin L) : dualPrimalX net θ lam α κ₁ κ₂ κ₃ l =
      if 0 < switchCoeffC net θ lam α κ₁ κ₂ κ₃ l then 1 else 0 := by rfl
/-- Closed-form Lagrangian maximizer for the auxiliary channel-gain variable $y$. -/
noncomputable def dualPrimalY (net : RISNetwork 1 L M N) (p₁ α : ℝ) : ℝ :=
  max (net.B / (Real.log 2 * α) - net.σ ^ 2 / p₁) (minChannelGainAux net p₁)
theorem dualPrimalY_def : @dualPrimalY L M N = fun net p₁ α ↦
    max (net.B / (Real.log 2 * α) - net.σ ^ 2 / p₁) (minChannelGainAux net p₁) := by rfl
@[simp, grind =] theorem dualPrimalY_apply (net : RISNetwork 1 L M N) (p₁ α : ℝ) :
    dualPrimalY net p₁ α =
      max (net.B / (Real.log 2 * α) - net.σ ^ 2 / p₁) (minChannelGainAux net p₁) := by rfl
/-- Closed-form Lagrangian maximizer for the auxiliary product vector $\boldsymbol{z}$. -/
noncomputable def dualPrimalZ (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ) (α : ℝ)
    (κ₁ κ₂ κ₃ : RISPair L → ℝ) (q : RISPair L) : ℝ :=
  if 0 < pairSwitchCoeff net θ α κ₁ κ₂ κ₃ q then 1 else 0
theorem dualPrimalZ_def : @dualPrimalZ L M N =
    fun net θ α κ₁ κ₂ κ₃ q ↦ if 0 < pairSwitchCoeff net θ α κ₁ κ₂ κ₃ q then 1 else 0 := by rfl
@[simp, grind =] theorem dualPrimalZ_apply (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    (α : ℝ) (κ₁ κ₂ κ₃ : RISPair L → ℝ) (q : RISPair L) : dualPrimalZ net θ α κ₁ κ₂ κ₃ q =
      if 0 < pairSwitchCoeff net θ α κ₁ κ₂ κ₃ q then 1 else 0 := by rfl
/-- Partial derivative of `onOffLagrangian` with respect to $y$. -/
theorem hasDerivAt_onOffLagrangian_y (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    {p₁ : ℝ} (lam : ℝ) (x : Fin L → ℝ) {y : ℝ} (z : RISPair L → ℝ) (α : ℝ)
    (κ₁ κ₂ κ₃ : RISPair L → ℝ) (hσ : 0 < net.σ) (hp₁ : 0 < p₁) (hy : minChannelGainAux net p₁ ≤ y) :
    HasDerivAt (fun t ↦ onOffLagrangian net θ p₁ lam x t z α κ₁ κ₂ κ₃)
      (net.B * p₁ / ((p₁ * y + net.σ ^ 2) * Real.log 2) - α) y := by
  have hσ2 : 0 < net.σ ^ 2 := sq_pos_of_pos hσ
  have hu_pos := one_add_snr_pos_of_minChannelGainAux_le net hσ hp₁ hy
  have hden_ne : p₁ * y + net.σ ^ 2 ≠ 0 :=
    (show p₁ * y + net.σ ^ 2 = net.σ ^ 2 * (1 + p₁ * y / net.σ ^ 2) by
      field_simp [hσ2.ne']; ring) ▸ (mul_pos hσ2 hu_pos).ne'
  have hu_d : HasDerivAt (fun t ↦ 1 + p₁ * t / net.σ ^ 2) (p₁ / net.σ ^ 2) y := by
    simpa using (((hasDerivAt_id y).const_mul p₁).div_const (net.σ ^ 2)).const_add 1
  have hrate_d : HasDerivAt (fun t ↦ onOffAuxRate net p₁ t)
      (net.B * p₁ / ((p₁ * y + net.σ ^ 2) * Real.log 2)) y := by
    have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [show (fun t ↦ onOffAuxRate net p₁ t) =
      fun t ↦ (net.B / Real.log 2) * Real.log (1 + p₁ * t / net.σ ^ 2) by
        ext t; rw [onOffAuxRate_apply, Real.logb]; ring,
      show net.B * p₁ / ((p₁ * y + net.σ ^ 2) * Real.log 2) =
        (net.B / Real.log 2) * ((1 + p₁ * y / net.σ ^ 2)⁻¹ * (p₁ / net.σ ^ 2)) by
        rw [show 1 + p₁ * y / net.σ ^ 2 = (p₁ * y + net.σ ^ 2) / net.σ ^ 2 by
          field_simp [hσ2.ne']; ring]; field_simp [hσ2.ne', hden_ne, hln2]]
    exact ((Real.hasDerivAt_log hu_pos.ne').comp y hu_d).const_mul (net.B / Real.log 2)
  let c := (∑ l, switchCoeffC net θ lam α κ₁ κ₂ κ₃ l * x l) +
    (∑ q, pairSwitchCoeff net θ α κ₁ κ₂ κ₃ q * z q) +
    (-lam * (net.μ * p₁ + net.P_user 0 + net.P_B) + α * quadCoeffD0 net + ∑ q, κ₁ q)
  have hlin : HasDerivAt (fun t ↦ α * t) α y := by simpa using (hasDerivAt_id y).const_mul α
  exact (by simpa using (hrate_d.sub hlin).add_const c :
    HasDerivAt (fun t ↦ (onOffAuxRate net p₁ t - α * t) + c) _ y).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp only [c]; rw [onOffLagrangian_eq_separable]; ring)
private theorem rate_sub_alpha_lt_dualPrimalY (net : RISNetwork 1 L M N) {p₁ α y : ℝ}
    (hB : 0 < net.B) (hσ : 0 < net.σ) (hp₁ : 0 < p₁) (hα : 0 < α)
    (hy : minChannelGainAux net p₁ ≤ y) (hne : y ≠ dualPrimalY net p₁ α) :
    onOffAuxRate net p₁ y - α * y <
      onOffAuxRate net p₁ (dualPrimalY net p₁ α) - α * dualPrimalY net p₁ α := by
  set yStar := dualPrimalY net p₁ α; set y₀ := net.B / (Real.log 2 * α) - net.σ ^ 2 / p₁
  have hσ2 : 0 < net.σ ^ 2 := sq_pos_of_pos hσ
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hyStar : yStar = max y₀ (minChannelGainAux net p₁) := dualPrimalY_apply net p₁ α
  have hu_y := one_add_snr_pos_of_minChannelGainAux_le net hσ hp₁ hy
  have hu_s := one_add_snr_pos_of_minChannelGainAux_le net hσ hp₁ (hyStar ▸ le_max_right _ _)
  have hr_ne : (1 + p₁ * y / net.σ ^ 2) / (1 + p₁ * yStar / net.σ ^ 2) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq hu_s.ne']; intro heq
    exact hne (mul_left_cancel₀ hp₁.ne' ((div_left_inj₀ hσ2.ne').mp (by linarith)))
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hu_y hu_s) hr_ne
  rw [Real.log_div hu_y.ne' hu_s.ne'] at hlog
  set uStar := net.σ ^ 2 * (1 + p₁ * yStar / net.σ ^ 2)
  have huStar_pos : 0 < uStar := mul_pos hσ2 hu_s
  have hden_ne : net.σ ^ 2 + p₁ * yStar ≠ 0 := (show net.σ ^ 2 + p₁ * yStar = uStar by
    simp only [uStar]; field_simp [hσ2.ne']) ▸ huStar_pos.ne'
  have hdiff : onOffAuxRate net p₁ y - onOffAuxRate net p₁ yStar <
      (net.B * p₁ / (Real.log 2 * uStar)) * (y - yStar) := by
    rw [show onOffAuxRate net p₁ y - onOffAuxRate net p₁ yStar = (net.B / Real.log 2) *
      (Real.log (1 + p₁ * y / net.σ ^ 2) - Real.log (1 + p₁ * yStar / net.σ ^ 2)) by
        simp only [onOffAuxRate_apply, Real.logb]; ring]
    refine (mul_lt_mul_of_pos_left hlog (div_pos hB hln2)).trans_eq ?_
    simp only [uStar]; field_simp [hln2.ne', hσ2.ne', hu_s.ne', hden_ne]; ring
  have hprod_nn : 0 ≤ (yStar - y₀) * (y - yStar) := by
    rcases le_total y₀ (minChannelGainAux net p₁) with h | h
    · rw [hyStar, max_eq_right h]; exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)
    · rw [hyStar, max_eq_left h]; simp
  have hgap : (α - net.B * p₁ / (Real.log 2 * uStar)) * (y - yStar) =
      (α * p₁ / uStar) * ((yStar - y₀) * (y - yStar)) := by
    simp only [uStar, y₀]; field_simp [hln2.ne', hσ2.ne', hp₁.ne', hα.ne', hu_s.ne', hden_ne]; ring
  linarith [hdiff, hgap, mul_nonneg (div_nonneg (mul_pos hα hp₁).le huStar_pos.le) hprod_nn]
private theorem mul_le_indicator {c t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    c * t ≤ c * (if 0 < c then 1 else 0) := by
  split_ifs with hc
  · exact mul_le_mul_of_nonneg_left ht.2 hc.le
  · simpa using mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) ht.1
private theorem sum_mul_le_indicator {ι : Type*} [Fintype ι] (c x : ι → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc 0 1) : (∑ i, c i * x i) ≤ ∑ i, c i * (if 0 < c i then 1 else 0) :=
  sum_le_sum fun i _ ↦ mul_le_indicator (hx i)
private theorem eq_indicator_of_sum_eq {ι : Type*} [Fintype ι] {c x : ι → ℝ} (hc : ∀ i, c i ≠ 0)
    (hx : ∀ i, x i ∈ Set.Icc 0 1) (heq : (∑ i, c i * x i) = ∑ i, c i * (if 0 < c i then 1 else 0)) :
    x = fun i ↦ if 0 < c i then 1 else 0 := by
  funext i; by_contra hne
  have hlt : c i * x i < c i * (if 0 < c i then 1 else 0) := by
    split_ifs with hpos
    · exact mul_lt_mul_of_pos_left
        (lt_of_le_of_ne (hx i).2 fun h1 ↦ hne (by simp [hpos, h1])) hpos
    · simpa using mul_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.mp hpos) (hc i))
        (lt_of_le_of_ne (hx i).1 fun h0 ↦ hne (by simp [hpos, h0.symm]))
  linarith [sum_lt_sum (fun j _ ↦ mul_le_indicator (hx j)) ⟨i, mem_univ i, hlt⟩]
/-- Unconditional Lagrangian maximization over `InDualBoxDomain` for any $\alpha > 0$. -/
theorem theorem2_lagrangian_maximizer (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    {p₁ : ℝ} (lam : ℝ) {α : ℝ} (κ₁ κ₂ κ₃ : RISPair L → ℝ)
    (hB : 0 < net.B) (hσ : 0 < net.σ) (hp₁ : 0 < p₁) (hα : 0 < α) :
    let xStar := dualPrimalX net θ lam α κ₁ κ₂ κ₃; let yStar := dualPrimalY net p₁ α
    let zStar := dualPrimalZ net θ α κ₁ κ₂ κ₃
    InDualBoxDomain net p₁ xStar yStar zStar ∧ BinaryOnOff xStar ∧
      IsMaxOn (fun w : (Fin L → ℝ) × ℝ × (RISPair L → ℝ) ↦
          onOffLagrangian net θ p₁ lam w.1 w.2.1 w.2.2 α κ₁ κ₂ κ₃)
        {w | InDualBoxDomain net p₁ w.1 w.2.1 w.2.2} (xStar, yStar, zStar) ∧
      onOffDualFunc net θ p₁ lam α κ₁ κ₂ κ₃ =
        onOffLagrangian net θ p₁ lam xStar yStar zStar α κ₁ κ₂ κ₃ := by
  intro xStar yStar zStar
  have hbox : InDualBoxDomain net p₁ xStar yStar zStar :=
    ⟨le_max_right _ _, fun _ ↦ by simp only [zStar, dualPrimalZ_apply]; split_ifs <;> norm_num,
      fun _ ↦ by simp only [xStar, dualPrimalX_apply]; split_ifs <;> norm_num⟩
  have hbin : BinaryOnOff xStar := (binaryOnOff_iff xStar).mpr fun _ ↦ by
    simp only [xStar, dualPrimalX_apply]; split_ifs <;> simp
  have hmax : IsMaxOn (fun w : (Fin L → ℝ) × ℝ × (RISPair L → ℝ) ↦
        onOffLagrangian net θ p₁ lam w.1 w.2.1 w.2.2 α κ₁ κ₂ κ₃)
      {w | InDualBoxDomain net p₁ w.1 w.2.1 w.2.2} (xStar, yStar, zStar) := by
    rintro ⟨x, y, z⟩ ⟨hy, hz, hx⟩
    change onOffLagrangian net θ p₁ lam x y z α κ₁ κ₂ κ₃ ≤
      onOffLagrangian net θ p₁ lam xStar yStar zStar α κ₁ κ₂ κ₃
    rw [onOffLagrangian_eq_separable net θ p₁ lam x y z,
      onOffLagrangian_eq_separable net θ p₁ lam xStar yStar zStar]
    simp only [xStar, dualPrimalX_apply, zStar, dualPrimalZ_apply]
    have hy_le : onOffAuxRate net p₁ y - α * y ≤ onOffAuxRate net p₁ yStar - α * yStar :=
      if hyeq : y = yStar then hyeq ▸ le_rfl
      else (rate_sub_alpha_lt_dualPrimalY net hB hσ hp₁ hα hy hyeq).le
    linarith [sum_mul_le_indicator (switchCoeffC net θ lam α κ₁ κ₂ κ₃) x hx,
      sum_mul_le_indicator (pairSwitchCoeff net θ α κ₁ κ₂ κ₃) z hz]
  exact ⟨hbox, hbin, hmax, csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨_, ⟨(xStar, yStar, zStar), hbox, rfl⟩⟩ (by rintro _ ⟨w, hw, rfl⟩; exact hmax hw)
    (fun _ hb ↦ ⟨_, ⟨(xStar, yStar, zStar), hbox, rfl⟩, hb⟩)⟩
/-- Strict uniqueness of the Lagrangian maximizer when all switch coefficients are nonzero. -/
theorem theorem2_lagrangian_maximizer_unique (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    {p₁ : ℝ} (lam : ℝ) {α : ℝ} (κ₁ κ₂ κ₃ : RISPair L → ℝ) (hB : 0 < net.B) (hσ : 0 < net.σ)
    (hp₁ : 0 < p₁) (hα : 0 < α) (hC : ∀ l, switchCoeffC net θ lam α κ₁ κ₂ κ₃ l ≠ 0)
    (hP : ∀ q, pairSwitchCoeff net θ α κ₁ κ₂ κ₃ q ≠ 0) {x : Fin L → ℝ} {y : ℝ} {z : RISPair L → ℝ}
    (hbox : InDualBoxDomain net p₁ x y z) (heq : onOffLagrangian net θ p₁ lam x y z α κ₁ κ₂ κ₃ =
      onOffLagrangian net θ p₁ lam (dualPrimalX net θ lam α κ₁ κ₂ κ₃)
        (dualPrimalY net p₁ α) (dualPrimalZ net θ α κ₁ κ₂ κ₃) α κ₁ κ₂ κ₃) :
    x = dualPrimalX net θ lam α κ₁ κ₂ κ₃ ∧ y = dualPrimalY net p₁ α ∧
      z = dualPrimalZ net θ α κ₁ κ₂ κ₃ := by
  rcases hbox with ⟨hy, hz, hx⟩
  rw [onOffLagrangian_eq_separable net θ p₁ lam x y z,
    onOffLagrangian_eq_separable net θ p₁ lam (dualPrimalX net θ lam α κ₁ κ₂ κ₃)
      (dualPrimalY net p₁ α) (dualPrimalZ net θ α κ₁ κ₂ κ₃)] at heq
  simp only [dualPrimalX_apply, dualPrimalZ_apply] at heq
  have hx_le := sum_mul_le_indicator (switchCoeffC net θ lam α κ₁ κ₂ κ₃) x hx
  have hz_le := sum_mul_le_indicator (pairSwitchCoeff net θ α κ₁ κ₂ κ₃) z hz
  have hy_eq : y = dualPrimalY net p₁ α := by
    by_contra hne; linarith [rate_sub_alpha_lt_dualPrimalY net hB hσ hp₁ hα hy hne]
  subst hy_eq
  exact ⟨eq_indicator_of_sum_eq hC hx (by linarith), rfl,
    eq_indicator_of_sum_eq hP hz (by linarith)⟩
private theorem lagrangian_slack_nonneg {net : RISNetwork 1 L M N} {θ : ∀ l, Fin (N l) → ℝ}
    {p₁ : ℝ} {x : Fin L → ℝ} {y : ℝ} {z : RISPair L → ℝ} {α : ℝ} {κ₁ κ₂ κ₃ : RISPair L → ℝ}
    (hfeas : FeasibleRelaxedOnOff net θ p₁ x y z) (hα : 0 ≤ α)
    (hκ : ∀ q, 0 ≤ κ₁ q ∧ 0 ≤ κ₂ q ∧ 0 ≤ κ₃ q) :
    0 ≤ α * (linearizedChannelGain net θ x z - y) ∧
      ∀ q, 0 ≤ κ₁ q * (z q - x q.1.1 - x q.1.2 + 1) ∧
        0 ≤ κ₂ q * (x q.1.1 - z q) ∧ 0 ≤ κ₃ q * (x q.1.2 - z q) := by
  obtain ⟨hy_lin, hmc, _, _⟩ := (feasibleRelaxedOnOff_iff net θ p₁ x y z).mp hfeas
  refine ⟨mul_nonneg hα (sub_nonneg.mpr hy_lin), fun q ↦ ?_⟩
  obtain ⟨m1, _, m2, m3⟩ := (isMcCormickPair_iff x z).mp hmc q; obtain ⟨k1, k2, k3⟩ := hκ q
  exact ⟨mul_nonneg k1 (by linarith), mul_nonneg k2 (by linarith), mul_nonneg k3 (by linarith)⟩
/-- Pointwise weak duality on `FeasibleRelaxedOnOff` for nonnegative Lagrange multipliers. -/
theorem onOffDinkelbachObj_le_onOffLagrangian (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    (p₁ lam : ℝ) {x : Fin L → ℝ} {y : ℝ} {z κ₁ κ₂ κ₃ : RISPair L → ℝ} {α : ℝ}
    (hfeas : FeasibleRelaxedOnOff net θ p₁ x y z) (hα : 0 ≤ α)
    (hκ : ∀ q, 0 ≤ κ₁ q ∧ 0 ≤ κ₂ q ∧ 0 ≤ κ₃ q) :
    onOffDinkelbachObj net p₁ lam (x, y) ≤ onOffLagrangian net θ p₁ lam x y z α κ₁ κ₂ κ₃ := by
  obtain ⟨ht1, hq⟩ := lagrangian_slack_nonneg hfeas hα hκ; rw [onOffLagrangian_apply]
  linarith [sum_nonneg fun q (_ : q ∈ univ) ↦
    add_nonneg (add_nonneg (hq q).1 (hq q).2.1) (hq q).2.2]
/-- Weak duality bounding the relaxed objective by `onOffDualFunc` for $\alpha > 0$. -/
theorem onOffDinkelbachObj_le_onOffDualFunc (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    {p₁ : ℝ} (lam : ℝ) {x : Fin L → ℝ} {y α : ℝ} {z κ₁ κ₂ κ₃ : RISPair L → ℝ} (hB : 0 < net.B)
    (hσ : 0 < net.σ) (hp₁ : 0 < p₁) (hα : 0 < α) (hκ : ∀ q, 0 ≤ κ₁ q ∧ 0 ≤ κ₂ q ∧ 0 ≤ κ₃ q)
    (hfeas : FeasibleRelaxedOnOff net θ p₁ x y z) :
    onOffDinkelbachObj net p₁ lam (x, y) ≤ onOffDualFunc net θ p₁ lam α κ₁ κ₂ κ₃ := by
  obtain ⟨_, _, hmax, hdual⟩ := theorem2_lagrangian_maximizer net θ lam κ₁ κ₂ κ₃ hB hσ hp₁ hα
  rw [hdual]; exact (onOffDinkelbachObj_le_onOffLagrangian net θ p₁ lam hfeas hα.le hκ).trans
    (@hmax (x, y, z) (inDualBoxDomain_of_feasibleRelaxedOnOff hfeas))
/-- Complementary slackness between $(\boldsymbol{x}, y, \boldsymbol{z})$ and multipliers. -/
def OnOffComplementarySlackness (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (y : ℝ) (z : RISPair L → ℝ) (α : ℝ) (κ₁ κ₂ κ₃ : RISPair L → ℝ) : Prop :=
  α * (linearizedChannelGain net θ x z - y) = 0 ∧ ∀ q,
    κ₁ q * (z q - x q.1.1 - x q.1.2 + 1) = 0 ∧ κ₂ q * (x q.1.1 - z q) = 0 ∧
      κ₃ q * (x q.1.2 - z q) = 0
theorem OnOffComplementarySlackness_def : @OnOffComplementarySlackness L M N =
    fun net θ x y z α κ₁ κ₂ κ₃ ↦ α * (linearizedChannelGain net θ x z - y) = 0 ∧ ∀ q,
      κ₁ q * (z q - x q.1.1 - x q.1.2 + 1) = 0 ∧ κ₂ q * (x q.1.1 - z q) = 0 ∧
        κ₃ q * (x q.1.2 - z q) = 0 := by rfl
@[simp, grind =] theorem onOffComplementarySlackness_iff (net : RISNetwork 1 L M N)
    (θ : ∀ l, Fin (N l) → ℝ) (x : Fin L → ℝ) (y : ℝ) (z : RISPair L → ℝ) (α : ℝ)
    (κ₁ κ₂ κ₃ : RISPair L → ℝ) : OnOffComplementarySlackness net θ x y z α κ₁ κ₂ κ₃ ↔
      α * (linearizedChannelGain net θ x z - y) = 0 ∧ ∀ q,
        κ₁ q * (z q - x q.1.1 - x q.1.2 + 1) = 0 ∧ κ₂ q * (x q.1.1 - z q) = 0 ∧
          κ₃ q * (x q.1.2 - z q) = 0 := by rfl
/-- Global integer and relaxed optimality under primal feasibility and complementary slackness. -/
theorem theorem2_integer_optimal_of_complementarySlackness (net : RISNetwork 1 L M N)
    (θ : ∀ l, Fin (N l) → ℝ) {p₁ : ℝ} (lam : ℝ) {α : ℝ} {κ₁ κ₂ κ₃ : RISPair L → ℝ}
    (hB : 0 < net.B) (hσ : 0 < net.σ) (hp₁ : 0 < p₁) (hα : 0 < α)
    (hκ : ∀ q, 0 ≤ κ₁ q ∧ 0 ≤ κ₂ q ∧ 0 ≤ κ₃ q)
    (hfeas : FeasibleLinearizedOnOff net θ p₁ (dualPrimalX net θ lam α κ₁ κ₂ κ₃)
      (dualPrimalY net p₁ α) (dualPrimalZ net θ α κ₁ κ₂ κ₃))
    (hcs : OnOffComplementarySlackness net θ (dualPrimalX net θ lam α κ₁ κ₂ κ₃)
      (dualPrimalY net p₁ α) (dualPrimalZ net θ α κ₁ κ₂ κ₃) α κ₁ κ₂ κ₃) :
    let xStar := dualPrimalX net θ lam α κ₁ κ₂ κ₃; let yStar := dualPrimalY net p₁ α
    let zStar := dualPrimalZ net θ α κ₁ κ₂ κ₃
    let obj : (Fin L → ℝ) × ℝ × (RISPair L → ℝ) → ℝ := fun w ↦
      onOffDinkelbachObj net p₁ lam (w.1, w.2.1)
    IsMaxOn obj {w | FeasibleRelaxedOnOff net θ p₁ w.1 w.2.1 w.2.2} (xStar, yStar, zStar) ∧
    IsMaxOn obj {w | FeasibleLinearizedOnOff net θ p₁ w.1 w.2.1 w.2.2} (xStar, yStar, zStar) ∧
    onOffDualFunc net θ p₁ lam α κ₁ κ₂ κ₃ = onOffDinkelbachObj net p₁ lam (xStar, yStar) ∧
    onOffDinkelbachH net θ p₁ lam = onOffDinkelbachObj net p₁ lam (xStar, yStar) := by
  intro xStar yStar zStar obj
  obtain ⟨_, _, _, hdual⟩ := theorem2_lagrangian_maximizer net θ lam κ₁ κ₂ κ₃ hB hσ hp₁ hα
  have hdual_eq : onOffDualFunc net θ p₁ lam α κ₁ κ₂ κ₃ =
      onOffDinkelbachObj net p₁ lam (xStar, yStar) := by
    rw [hdual, onOffLagrangian_apply, hcs.1, add_zero, sum_eq_zero fun q _ ↦ by
      rw [(hcs.2 q).1, (hcs.2 q).2.1, (hcs.2 q).2.2]; ring, add_zero]
  have hmax_rel : IsMaxOn obj {w | FeasibleRelaxedOnOff net θ p₁ w.1 w.2.1 w.2.2}
      (xStar, yStar, zStar) := fun ⟨_, _, _⟩ hw ↦
    (onOffDinkelbachObj_le_onOffDualFunc net θ lam hB hσ hp₁ hα hκ hw).trans_eq hdual_eq
  have hmax_int : IsMaxOn obj {w | FeasibleLinearizedOnOff net θ p₁ w.1 w.2.1 w.2.2}
      (xStar, yStar, zStar) := fun _ hw ↦
    hmax_rel (feasibleRelaxedOnOff_of_feasibleLinearizedOnOff hw)
  obtain ⟨hf_aux, _, hmax_aux⟩ := (isMaxOn_feasibleLinearizedOnOff_iff net θ p₁ lam
    xStar yStar zStar).mp ⟨hfeas, hmax_int⟩
  rw [onOffDinkelbachObj_def] at hmax_aux
  refine ⟨hmax_rel, hmax_int, hdual_eq, ?_⟩
  rw [onOffDinkelbachH_def, onOffDinkelbachObj_def]
  exact PaperLib.Optimization.Dinkelbach.dinkelbachValue_eq_of_isMaxOn hf_aux hmax_aux
/-- Repaired saddle-point optimality theorem for relaxed KKT pairs with nonzero switch coeffs. -/
theorem theorem2_integer_optimal_of_saddle (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    {p₁ : ℝ} (lam : ℝ) {xRelax : Fin L → ℝ} {yRelax α : ℝ} {zRelax κ₁ κ₂ κ₃ : RISPair L → ℝ}
    (hB : 0 < net.B) (hσ : 0 < net.σ) (hp₁ : 0 < p₁) (hα : 0 < α)
    (hκ : ∀ q, 0 ≤ κ₁ q ∧ 0 ≤ κ₂ q ∧ 0 ≤ κ₃ q)
    (hrel : FeasibleRelaxedOnOff net θ p₁ xRelax yRelax zRelax)
    (hgap : onOffDualFunc net θ p₁ lam α κ₁ κ₂ κ₃ ≤ onOffDinkelbachObj net p₁ lam (xRelax, yRelax))
    (hC : ∀ l, switchCoeffC net θ lam α κ₁ κ₂ κ₃ l ≠ 0)
    (hP : ∀ q, pairSwitchCoeff net θ α κ₁ κ₂ κ₃ q ≠ 0) :
    let xStar := dualPrimalX net θ lam α κ₁ κ₂ κ₃; let yStar := dualPrimalY net p₁ α
    let zStar := dualPrimalZ net θ α κ₁ κ₂ κ₃
    FeasibleLinearizedOnOff net θ p₁ xStar yStar zStar ∧
      OnOffComplementarySlackness net θ xStar yStar zStar α κ₁ κ₂ κ₃ ∧
      IsMaxOn (fun w : (Fin L → ℝ) × ℝ × (RISPair L → ℝ) ↦
          onOffDinkelbachObj net p₁ lam (w.1, w.2.1))
        {w | FeasibleLinearizedOnOff net θ p₁ w.1 w.2.1 w.2.2} (xStar, yStar, zStar) := by
  intro xStar yStar zStar
  obtain ⟨_, hbin, hmax, hdual⟩ := theorem2_lagrangian_maximizer net θ lam κ₁ κ₂ κ₃ hB hσ hp₁ hα
  have hobj_le := onOffDinkelbachObj_le_onOffLagrangian net θ p₁ lam hrel hα.le hκ
  have hlag_le : onOffLagrangian net θ p₁ lam xRelax yRelax zRelax α κ₁ κ₂ κ₃ ≤
      onOffLagrangian net θ p₁ lam xStar yStar zStar α κ₁ κ₂ κ₃ :=
    @hmax (xRelax, yRelax, zRelax) (inDualBoxDomain_of_feasibleRelaxedOnOff hrel)
  obtain ⟨rfl, rfl, rfl⟩ := theorem2_lagrangian_maximizer_unique net θ lam κ₁ κ₂ κ₃
    hB hσ hp₁ hα hC hP (inDualBoxDomain_of_feasibleRelaxedOnOff hrel) (by linarith [hdual])
  obtain ⟨hrel1, hrel_mc, hrel_min, _⟩ := (feasibleRelaxedOnOff_iff _ _ _ _ _ _).mp hrel
  have hfeas_int : FeasibleLinearizedOnOff net θ p₁ xStar yStar zStar :=
    (feasibleLinearizedOnOff_iff _ _ _ _ _ _).mpr ⟨hrel1, hrel_mc, hrel_min, hbin⟩
  obtain ⟨ht1, hterm_nn⟩ := lagrangian_slack_nonneg hrel hα.le hκ
  have hcs : OnOffComplementarySlackness net θ xStar yStar zStar α κ₁ κ₂ κ₃ := by
    have hz0 : α * (linearizedChannelGain net θ xStar zStar - yStar) + ∑ q,
        (κ₁ q * (zStar q - xStar q.1.1 - xStar q.1.2 + 1) + κ₂ q * (xStar q.1.1 - zStar q) +
          κ₃ q * (xStar q.1.2 - zStar q)) = 0 := by
      have := onOffLagrangian_apply net θ p₁ lam xStar yStar zStar α κ₁ κ₂ κ₃; linarith [hdual]
    have hq_nn : ∀ q ∈ (univ : Finset (RISPair L)), 0 ≤
        κ₁ q * (zStar q - xStar q.1.1 - xStar q.1.2 + 1) + κ₂ q * (xStar q.1.1 - zStar q) +
          κ₃ q * (xStar q.1.2 - zStar q) := fun q _ ↦ by
      obtain ⟨n1, n2, n3⟩ := hterm_nn q; linarith
    have hq0 := (sum_eq_zero_iff_of_nonneg hq_nn).mp (by linarith [sum_nonneg hq_nn])
    refine ⟨by linarith [sum_nonneg hq_nn], fun q ↦ ?_⟩
    obtain ⟨n1, n2, n3⟩ := hterm_nn q; have := hq0 q (mem_univ q)
    exact ⟨by linarith, by linarith, by linarith⟩
  exact ⟨hfeas_int, hcs, (theorem2_integer_optimal_of_complementarySlackness net θ lam
    hB hσ hp₁ hα hκ hfeas_int hcs).2.1⟩

/-! ### Part 3C: Explicit 3-RIS $120^\circ$ Counterexample to Unconditional Zero Integrality Gap -/

private theorem norm_sq_eq_re_inner {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) :
    ‖u‖ ^ 2 = Complex.re (@inner ℂ _ _ u u) := by
  simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
/-- Three-RIS single-antenna network with $120^\circ$-separated unit reflected channels. -/
noncomputable def counterexampleNet : RISNetwork 1 3 1 (fun _ ↦ 1) where
  g _ := 0; G _ := 1
  h _ l := EuclideanSpace.single 0 (if l = 0 then 1
    else if l = 1 then (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
    else (-1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)
  B := 1; σ := 1; ν := 1; P_B := 1; P_user _ := 1; P_R := 1; R_req _ := 0; P_max := 2
theorem counterexampleNet_def : counterexampleNet =
    { g := fun _ ↦ 0, G := fun _ ↦ 1, h := fun _ l ↦ EuclideanSpace.single 0 (if l = 0 then 1
        else if l = 1 then (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
        else (-1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I),
      B := 1, σ := 1, ν := 1, P_B := 1, P_user := fun _ ↦ 1, P_R := 1, R_req := fun _ ↦ 0,
      P_max := 2 } := by rfl
/-- Standing parameter values of `counterexampleNet`. -/
@[simp] theorem counterexampleNet_params :
    counterexampleNet.B = 1 ∧ counterexampleNet.σ = 1 ∧ counterexampleNet.ν = 1 ∧
      counterexampleNet.P_B = 1 ∧ counterexampleNet.P_user 0 = 1 ∧ counterexampleNet.P_R = 1 ∧
      counterexampleNet.R_req 0 = 0 ∧ counterexampleNet.P_max = 2 := by simp [counterexampleNet]
private theorem counterexample_quadCoeffs : quadCoeffD0 counterexampleNet = 0 ∧
    (∀ l : Fin 3, quadCoeffDl counterexampleNet (fun _ _ ↦ 0) l = 1) ∧
    ∀ q : RISPair 3, quadCoeffDlm counterexampleNet (fun _ _ ↦ 0) q = -1 := by
  have hcasc : ∀ l : Fin 3, cascadedRISChannel counterexampleNet (fun _ _ ↦ 0) 0 l 0 =
      (if l = 0 then 1 else if l = 1 then (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
       else (-1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) := fun l ↦ by
    simp [cascadedRISChannel_apply, counterexampleNet, risPhaseMatrix_apply, Matrix.mulVec,
      dotProduct]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hinner1 : ∀ u v : EuclideanSpace ℂ (Fin 1),
      Complex.re (@inner ℂ _ _ u v) = (u 0).re * (v 0).re + (u 0).im * (v 0).im := fun u v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Complex.mul_re]; ring
  refine ⟨by simp [quadCoeffD0_apply, counterexampleNet], fun l ↦ ?_, fun ⟨⟨l, m⟩, hlm⟩ ↦ ?_⟩
  · have hg0 : counterexampleNet.g 0 = 0 := rfl
    rw [quadCoeffDl_apply, hg0, inner_zero_left, Complex.zero_re, mul_zero, add_zero,
      norm_sq_eq_re_inner, hinner1, hcasc]; fin_cases l <;> simp <;> nlinarith [hsq3]
  · rw [quadCoeffDlm_apply, hinner1, hcasc, hcasc]
    fin_cases l <;> fin_cases m <;> simp at hlm ⊢ <;> nlinarith [hsq3]
private theorem sum_risPair_three (f : RISPair 3 → ℝ) : (∑ q : RISPair 3, f q) =
    f ⟨(1, 0), by decide⟩ + f ⟨(2, 0), by decide⟩ + f ⟨(2, 1), by decide⟩ := by
  have huniv : (univ : Finset (RISPair 3)) =
      {⟨(1, 0), by decide⟩, ⟨(2, 0), by decide⟩, ⟨(2, 1), by decide⟩} := by
    ext ⟨⟨l, m⟩, hlm⟩; revert hlm; fin_cases l <;> fin_cases m <;> decide
  rw [huniv, sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
/-- Three-RIS counterexample proving strict integrality gap and dual-primal infeasibility. -/
theorem counterexample_strict_integrality_gap_and_dual_infeasible :
    let net := counterexampleNet; let θ₀ : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 0
    let lam₀ : ℝ := 1 / 10; let xHalf : Fin 3 → ℝ := fun _ ↦ 1 / 2
    let αStar : ℝ := 2 / (5 * Real.log 2)
    let κ₁Star : RISPair 3 → ℝ := fun _ ↦ (αStar - 1 / 10) / 2
    (∀ x y z, FeasibleLinearizedOnOff net θ₀ 1 x y z →
        y ≤ 1 ∧ onOffDinkelbachObj net 1 lam₀ (x, y) ≤ 3 / 5) ∧
      FeasibleRelaxedOnOff net θ₀ 1 xHalf (3 / 2) 0 ∧
      4 / 5 < onOffDinkelbachObj net 1 lam₀ (xHalf, 3 / 2) ∧ 0 < αStar ∧ (∀ q, 0 < κ₁Star q) ∧
      (∀ α κ₁ κ₂ κ₃, 0 < α → (∀ q, 0 ≤ κ₁ q ∧ 0 ≤ κ₂ q ∧ 0 ≤ κ₃ q) →
        onOffDualFunc net θ₀ 1 lam₀ αStar κ₁Star 0 0 ≤ onOffDualFunc net θ₀ 1 lam₀ α κ₁ κ₂ κ₃) ∧
      ¬ FeasibleRelaxedOnOff net θ₀ 1 (dualPrimalX net θ₀ lam₀ αStar κ₁Star 0 0)
          (dualPrimalY net 1 αStar) (dualPrimalZ net θ₀ αStar κ₁Star 0 0) ∧
      ∀ α κ₁ κ₂ κ₃, 0 < α → (∀ q, 0 ≤ κ₁ q ∧ 0 ≤ κ₂ q ∧ 0 ≤ κ₃ q) →
        ¬ (FeasibleLinearizedOnOff net θ₀ 1 (dualPrimalX net θ₀ lam₀ α κ₁ κ₂ κ₃)
              (dualPrimalY net 1 α) (dualPrimalZ net θ₀ α κ₁ κ₂ κ₃) ∧
            OnOffComplementarySlackness net θ₀ (dualPrimalX net θ₀ lam₀ α κ₁ κ₂ κ₃)
              (dualPrimalY net 1 α) (dualPrimalZ net θ₀ α κ₁ κ₂ κ₃) α κ₁ κ₂ κ₃) := by
  intro net θ₀ lam₀ xHalf αStar κ₁Star; obtain ⟨hD0, hDl, hDlm⟩ := counterexample_quadCoeffs
  have hmin0 : minChannelGainAux net 1 = 0 := by simp [net, minChannelGainAux_apply]
  have hlin_eq : ∀ x z, linearizedChannelGain net θ₀ x z = (x 0 + x 1 + x 2) -
      (z ⟨(1, 0), by decide⟩ + z ⟨(2, 0), by decide⟩ + z ⟨(2, 1), by decide⟩) := fun x z ↦ by
    rw [linearizedChannelGain_apply, hD0, Fin.sum_univ_three, sum_risPair_three]
    simp only [net, θ₀, hDl, hDlm]; ring
  have hpow_eq : ∀ x, singleUserPower net 1 x = 3 + (x 0 + x 1 + x 2) := fun x ↦ by
    rw [singleUserPower_apply, risPowerConsumption_apply, Fin.sum_univ_three]
    simp [net, counterexampleNet]; ring
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2_lt : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  have hint_bound : ∀ x y z, FeasibleLinearizedOnOff net θ₀ 1 x y z →
      y ≤ 1 ∧ onOffDinkelbachObj net 1 lam₀ (x, y) ≤ 3 / 5 := by
    intro x y z hf
    obtain ⟨haux, rfl⟩ := (feasibleLinearizedOnOff_iff_feasibleOnOffAux net θ₀ 1 x y z).mp hf
    obtain ⟨hy_ch, hy_min, hx⟩ := (feasibleOnOffAux_iff net θ₀ 1 x y).mp haux
    have hx' := (binaryOnOff_iff x).mp hx
    rw [singleUserChannelGain_eq_quadExpansion net θ₀ hx, hlin_eq] at hy_ch; rw [hmin0] at hy_min
    rw [onOffDinkelbachObj_apply, onOffAuxRate_apply, hpow_eq]
    simp only [net, counterexampleNet, lam₀, one_mul, one_pow, div_one]
    rcases hx' 0 with h0 | h0 <;> rcases hx' 1 with h1 | h1 <;> rcases hx' 2 with h2 | h2
    · simp only [h0, h1, h2] at hy_ch ⊢; rw [show y = 0 by linarith]; norm_num
    all_goals
      simp only [h0, h1, h2] at hy_ch ⊢
      have hlog_le : Real.logb 2 (1 + y) ≤ 1 :=
        (Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)).trans_eq
          (Real.logb_self_eq_one (by norm_num))
      exact ⟨by linarith, by linarith⟩
  have hrel_half : FeasibleRelaxedOnOff net θ₀ 1 xHalf (3 / 2) 0 := by
    rw [feasibleRelaxedOnOff_iff, isMcCormickPair_iff]
    exact ⟨by rw [hlin_eq]; simp [xHalf]; norm_num, fun _ ↦ by simp [xHalf]; norm_num,
      by rw [hmin0]; norm_num, fun _ ↦ by simp [xHalf]; norm_num⟩
  have hval_half : 4 / 5 < onOffDinkelbachObj net 1 lam₀ (xHalf, 3 / 2) := by
    rw [onOffDinkelbachObj_apply, onOffAuxRate_apply, hpow_eq]
    simp only [net, counterexampleNet, lam₀, xHalf, one_mul, one_pow, div_one]
    have h32 := Real.log_lt_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 5)
      (by norm_num : (2 : ℝ) ^ 5 < (5 / 2 : ℝ) ^ 4)
    rw [Real.log_pow, Real.log_pow] at h32
    have : 5 / 4 < Real.logb 2 (1 + 3 / 2) := by
      rw [Real.logb, lt_div_iff₀ hln2_pos]; norm_num at h32 ⊢; linarith
    linarith
  have hα_gt : 1 / 10 < αStar := by simp only [αStar]; rw [lt_div_iff₀ (by positivity)]; linarith
  have hα_pos : 0 < αStar := by linarith
  have hC_zero : ∀ l : Fin 3, switchCoeffC net θ₀ lam₀ αStar κ₁Star 0 0 l = 0 := fun l ↦ by
    have hc : ((univ : Finset {m : Fin 3 // m < l}).card : ℝ) +
        ((univ : Finset {m : Fin 3 // l < m}).card : ℝ) = 2 := by
      exact_mod_cast (show (univ : Finset {m : Fin 3 // m < l}).card +
        (univ : Finset {m : Fin 3 // l < m}).card = 2 by fin_cases l <;> decide)
    rw [switchCoeffC_apply, hDl l]
    simp only [Pi.zero_apply, zero_sub, κ₁Star, sum_const, nsmul_eq_mul, net, counterexampleNet,
      lam₀, Nat.cast_one]
    linarith [show ((univ : Finset {m : Fin 3 // m < l}).card : ℝ) * -((αStar - 1 / 10) / 2) +
      ((univ : Finset {m : Fin 3 // l < m}).card : ℝ) * -((αStar - 1 / 10) / 2) =
        -(αStar - 1 / 10) by rw [← add_mul, hc]; ring]
  have hP_neg : ∀ q : RISPair 3, pairSwitchCoeff net θ₀ αStar κ₁Star 0 0 q < 0 := fun q ↦ by
    rw [pairSwitchCoeff_apply, hDlm q]; simp only [κ₁Star, Pi.zero_apply]; linarith
  have hx0 : dualPrimalX net θ₀ lam₀ αStar κ₁Star 0 0 = 0 := by
    ext l; rw [dualPrimalX_apply, hC_zero l]; simp
  have hz0 : dualPrimalZ net θ₀ αStar κ₁Star 0 0 = 0 := by
    ext q; rw [dualPrimalZ_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (hP_neg q).le)]
    rfl
  have hy32 : dualPrimalY net 1 αStar = 3 / 2 := by
    rw [dualPrimalY_apply, hmin0]; simp only [net, counterexampleNet, αStar]
    rw [show (1 : ℝ) / (Real.log 2 * (2 / (5 * Real.log 2))) - 1 ^ 2 / 1 = 3 / 2 by
      field_simp [hln2_pos.ne']; ring]; norm_num
  have hdual_val : onOffDualFunc net θ₀ 1 lam₀ αStar κ₁Star 0 0 =
      onOffDinkelbachObj net 1 lam₀ (xHalf, 3 / 2) := by
    obtain ⟨_, _, _, hdual⟩ := theorem2_lagrangian_maximizer net θ₀ lam₀
      κ₁Star 0 0 (by simp [net]) (by simp [net]) zero_lt_one hα_pos
    rw [hdual, hx0, hy32, hz0, onOffLagrangian_apply, hlin_eq, sum_risPair_three,
      onOffDinkelbachObj_apply, onOffDinkelbachObj_apply, hpow_eq, hpow_eq]
    simp only [Pi.zero_apply, κ₁Star, xHalf, lam₀]; ring
  refine ⟨hint_bound, hrel_half, hval_half, hα_pos, fun _ ↦ by simp only [κ₁Star]; linarith,
    fun α κ₁ κ₂ κ₃ hα hκ ↦ hdual_val ▸ onOffDinkelbachObj_le_onOffDualFunc net θ₀ lam₀
      (by simp [net]) (by simp [net]) zero_lt_one hα hκ hrel_half,
    by rw [hx0, hy32, hz0, feasibleRelaxedOnOff_iff, hlin_eq]; simp, ?_⟩
  rintro α κ₁ κ₂ κ₃ hα hκ ⟨hf_int, hcs⟩
  obtain ⟨_, _, hd_eq, _⟩ := theorem2_integer_optimal_of_complementarySlackness net θ₀ lam₀
    (by simp [net]) (by simp [net]) zero_lt_one hα hκ hf_int hcs
  linarith [(hint_bound _ _ _ hf_int).2, onOffDinkelbachObj_le_onOffDualFunc net θ₀ lam₀
    (by simp [net]) (by simp [net]) zero_lt_one hα hκ hrel_half]

/-! ### Part 4: Subgradient Update, Dinkelbach Outer Loop, Alternating Optimization, and Witness -/

/-- Dual multiplier tuple $(\alpha, \kappa_1, \kappa_2, \kappa_3)$ of the relaxed problem. -/
abbrev DualMultipliers (L : ℕ) : Type := ℝ × (RISPair L → ℝ) × (RISPair L → ℝ) × (RISPair L → ℝ)
/-- Projected subgradient dual update with step size $\phi$. -/
noncomputable def dualSubgradientStep (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    (φ : ℝ) (x : Fin L → ℝ) (y : ℝ) (z : RISPair L → ℝ) (α : ℝ)
    (κ₁ κ₂ κ₃ : RISPair L → ℝ) : DualMultipliers L :=
  (max (α - φ * (linearizedChannelGain net θ x z - y)) 0,
    (fun q ↦ max (κ₁ q - φ * (z q - x q.1.1 - x q.1.2 + 1)) 0),
    (fun q ↦ max (κ₂ q - φ * (x q.1.1 - z q)) 0), (fun q ↦ max (κ₃ q - φ * (x q.1.2 - z q)) 0))
theorem dualSubgradientStep_def : @dualSubgradientStep L M N = fun net θ φ x y z α κ₁ κ₂ κ₃ ↦
    (max (α - φ * (linearizedChannelGain net θ x z - y)) 0,
      (fun q ↦ max (κ₁ q - φ * (z q - x q.1.1 - x q.1.2 + 1)) 0),
      (fun q ↦ max (κ₂ q - φ * (x q.1.1 - z q)) 0),
      (fun q ↦ max (κ₃ q - φ * (x q.1.2 - z q)) 0)) := by rfl
@[simp, grind =] theorem dualSubgradientStep_apply (net : RISNetwork 1 L M N)
    (θ : ∀ l, Fin (N l) → ℝ) (φ : ℝ) (x : Fin L → ℝ) (y : ℝ) (z : RISPair L → ℝ) (α : ℝ)
    (κ₁ κ₂ κ₃ : RISPair L → ℝ) : dualSubgradientStep net θ φ x y z α κ₁ κ₂ κ₃ =
      (max (α - φ * (linearizedChannelGain net θ x z - y)) 0,
        (fun q ↦ max (κ₁ q - φ * (z q - x q.1.1 - x q.1.2 + 1)) 0),
        (fun q ↦ max (κ₂ q - φ * (x q.1.1 - z q)) 0),
        (fun q ↦ max (κ₃ q - φ * (x q.1.2 - z q)) 0)) := by rfl
/-- Projected subgradient updates preserve dual multiplier nonnegativity. -/
theorem dualSubgradientStep_nonneg (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ) (φ : ℝ)
    (x : Fin L → ℝ) (y : ℝ) (z : RISPair L → ℝ) (α : ℝ) (κ₁ κ₂ κ₃ : RISPair L → ℝ) :
    let d := dualSubgradientStep net θ φ x y z α κ₁ κ₂ κ₃
    0 ≤ d.1 ∧ ∀ q, 0 ≤ d.2.1 q ∧ 0 ≤ d.2.2.1 q ∧ 0 ≤ d.2.2.2 q := by
  simp [dualSubgradientStep_apply]
/-- Exact subgradient inequality on `onOffDualFunc` at `(dualPrimalX, dualPrimalY, dualPrimalZ)`. -/
theorem onOffDualFunc_ge_add_subgradient (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    {p₁ : ℝ} (lam : ℝ) {α α' : ℝ} (κ₁ κ₂ κ₃ κ₁' κ₂' κ₃' : RISPair L → ℝ)
    (hB : 0 < net.B) (hσ : 0 < net.σ) (hp₁ : 0 < p₁) (hα : 0 < α) (hα' : 0 < α') :
    let xStar := dualPrimalX net θ lam α κ₁ κ₂ κ₃; let yStar := dualPrimalY net p₁ α
    let zStar := dualPrimalZ net θ α κ₁ κ₂ κ₃
    onOffDualFunc net θ p₁ lam α κ₁ κ₂ κ₃ +
        (α' - α) * (linearizedChannelGain net θ xStar zStar - yStar) +
        (∑ q, ((κ₁' q - κ₁ q) * (zStar q - xStar q.1.1 - xStar q.1.2 + 1) +
          (κ₂' q - κ₂ q) * (xStar q.1.1 - zStar q) + (κ₃' q - κ₃ q) * (xStar q.1.2 - zStar q))) ≤
      onOffDualFunc net θ p₁ lam α' κ₁' κ₂' κ₃' := by
  intro xStar yStar zStar
  obtain ⟨hbox, _, _, hdual⟩ := theorem2_lagrangian_maximizer net θ lam κ₁ κ₂ κ₃ hB hσ hp₁ hα
  obtain ⟨_, _, hmax', hdual'⟩ := theorem2_lagrangian_maximizer net θ lam κ₁' κ₂' κ₃' hB hσ hp₁ hα'
  have hsum : (∑ q, (κ₁ q * (zStar q - xStar q.1.1 - xStar q.1.2 + 1) +
        κ₂ q * (xStar q.1.1 - zStar q) + κ₃ q * (xStar q.1.2 - zStar q))) +
      (∑ q, ((κ₁' q - κ₁ q) * (zStar q - xStar q.1.1 - xStar q.1.2 + 1) +
        (κ₂' q - κ₂ q) * (xStar q.1.1 - zStar q) + (κ₃' q - κ₃ q) * (xStar q.1.2 - zStar q))) =
      ∑ q, (κ₁' q * (zStar q - xStar q.1.1 - xStar q.1.2 + 1) +
        κ₂' q * (xStar q.1.1 - zStar q) + κ₃' q * (xStar q.1.2 - zStar q)) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  have hle : onOffLagrangian net θ p₁ lam xStar yStar zStar α' κ₁' κ₂' κ₃' ≤
      onOffLagrangian net θ p₁ lam (dualPrimalX net θ lam α' κ₁' κ₂' κ₃')
        (dualPrimalY net p₁ α') (dualPrimalZ net θ α' κ₁' κ₂' κ₃') α' κ₁' κ₂' κ₃' :=
    @hmax' (xStar, yStar, zStar) hbox
  rw [hdual, hdual']; simp only [onOffLagrangian_apply] at hle ⊢; linarith
/-- Outer Dinkelbach parameter update rule for the auxiliary RIS on-off problem. -/
noncomputable def algo2DinkelbachUpdate (net : RISNetwork 1 L M N) (p₁ : ℝ) (x : Fin L → ℝ)
    (y : ℝ) : ℝ := onOffAuxEE net p₁ x y
theorem algo2DinkelbachUpdate_def : @algo2DinkelbachUpdate L M N =
    fun net p₁ x y ↦ onOffAuxEE net p₁ x y := by rfl
@[simp, grind =] theorem algo2DinkelbachUpdate_apply (net : RISNetwork 1 L M N) (p₁ : ℝ)
    (x : Fin L → ℝ) (y : ℝ) : algo2DinkelbachUpdate net p₁ x y = onOffAuxEE net p₁ x y := by rfl
/-- Outer Dinkelbach monotonicity and convergence to the global maximum of `onOffAuxEE`. -/
theorem algo2_dinkelbach_monotone_and_tendsto (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    {p₁ : ℝ} {qSeq : ℕ → (Fin L → ℝ) × ℝ} {lamSeq : ℕ → ℝ}
    (hP : ∀ x, BinaryOnOff x → 0 < singleUserPower net p₁ x) (hPR : 0 ≤ net.P_R)
    (hq : ∀ n, FeasibleOnOffAux net θ p₁ (qSeq n).1 (qSeq n).2)
    (hmax : ∀ n, IsMaxOn (onOffDinkelbachObj net p₁ (lamSeq n))
      {q | FeasibleOnOffAux net θ p₁ q.1 q.2} (qSeq n))
    (hupd : ∀ n, lamSeq (n + 1) = algo2DinkelbachUpdate net p₁ (qSeq n).1 (qSeq n).2)
    {q₀ qStar : (Fin L → ℝ) × ℝ} (hq₀ : FeasibleOnOffAux net θ p₁ q₀.1 q₀.2)
    (hlam₀ : lamSeq 0 ≤ onOffAuxEE net p₁ q₀.1 q₀.2)
    (hqStar : FeasibleOnOffAux net θ p₁ qStar.1 qStar.2)
    (hmaxStar : IsMaxOn (fun q : (Fin L → ℝ) × ℝ ↦ onOffAuxEE net p₁ q.1 q.2)
      {q | FeasibleOnOffAux net θ p₁ q.1 q.2} qStar) :
    Monotone lamSeq ∧
      Filter.Tendsto lamSeq Filter.atTop (nhds (onOffAuxEE net p₁ qStar.1 qStar.2)) := by
  let f : (Fin L → ℝ) × ℝ → ℝ := fun q ↦ onOffAuxRate net p₁ q.2
  let g : (Fin L → ℝ) × ℝ → ℝ := fun q ↦ singleUserPower net p₁ q.1
  let S : Set ((Fin L → ℝ) × ℝ) := {q | FeasibleOnOffAux net θ p₁ q.1 q.2}
  have hg : ∀ q ∈ S, 0 < g q := fun q hqS ↦ hP q.1 ((feasibleOnOffAux_iff _ _ _ _ _).mp hqS).2.2
  have hfrac : (fun q : (Fin L → ℝ) × ℝ ↦ onOffAuxEE net p₁ q.1 q.2) =
      PaperLib.Optimization.Dinkelbach.fractionalRatio f g := by
        ext q; simp [f, g, PaperLib.Optimization.Dinkelbach.fractionalRatio_apply]
  have hfrac_app := congrFun hfrac
  have hupd' : ∀ n,
      lamSeq (n + 1) = PaperLib.Optimization.Dinkelbach.fractionalRatio f g (qSeq n) :=
    fun n ↦ by
      rw [hupd n, algo2DinkelbachUpdate_apply, hfrac_app (qSeq n)]
  have hmax' : ∀ n,
      IsMaxOn (PaperLib.Optimization.Dinkelbach.dinkelbachGap f g (lamSeq n)) S (qSeq n) :=
    fun n ↦ by
      rw [show PaperLib.Optimization.Dinkelbach.dinkelbachGap f g (lamSeq n) =
          onOffDinkelbachObj net p₁ (lamSeq n) by
        ext q; simp [f, g]]; exact hmax n
  have hlam₀' : lamSeq 0 ≤ PaperLib.Optimization.Dinkelbach.fractionalRatio f g q₀ := by
    rwa [← hfrac_app q₀]
  have hmaxStar' : IsMaxOn (PaperLib.Optimization.Dinkelbach.fractionalRatio f g) S qStar := by
    rwa [← hfrac]
  have hM : ∀ q ∈ S, g q ≤ net.μ * p₁ + net.P_user 0 + net.P_B + ∑ l, (N l : ℝ) * net.P_R := by
    rintro ⟨x, y⟩ hxy; have hx_bin := ((feasibleOnOffAux_iff net θ p₁ x y).mp hxy).2.2
    simp only [g, singleUserPower_apply, risPowerConsumption_apply]
    have hsum : (∑ l, x l * (N l : ℝ) * net.P_R) ≤ ∑ l, (N l : ℝ) * net.P_R :=
      sum_le_sum fun l _ ↦ by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hx_bin.le_one l) (Nat.cast_nonneg _)) hPR
    linarith
  rw [hfrac_app qStar]
  exact ⟨PaperLib.Optimization.Dinkelbach.dinkelbachIter_monotone hq hg hupd' hmax' hq₀ hlam₀',
    PaperLib.Optimization.Dinkelbach.dinkelbachIter_tendsto
      hq hg hupd' hmax' hqStar hmaxStar' hq₀ hlam₀' hM⟩
/-- Block-coordinate alternating optimization sequence over $(\boldsymbol{\theta}, p_1, x)$. -/
def IsAlgo3Sequence (net : RISNetwork 1 L M N) (θSeq : ℕ → ∀ l, Fin (N l) → ℝ)
    (pSeq : ℕ → ℝ) (xSeq : ℕ → Fin L → ℝ) : Prop :=
  FeasibleSingleUser net (θSeq 0) (pSeq 0) (xSeq 0) ∧ ∀ n : ℕ, PhaseInRange (θSeq (n + 1)) ∧
    singleUserChannelGain net (θSeq n) (xSeq n) ≤
      singleUserChannelGain net (θSeq (n + 1)) (xSeq n) ∧
    FeasibleJointPhasePower net (xSeq n) (θSeq (n + 1)) (pSeq (n + 1)) ∧
    singleUserEE net (θSeq (n + 1)) (pSeq n) (xSeq n) ≤
      singleUserEE net (θSeq (n + 1)) (pSeq (n + 1)) (xSeq n) ∧
    FeasibleOnOff net (θSeq (n + 1)) (pSeq (n + 1)) (xSeq (n + 1)) ∧
    singleUserEE net (θSeq (n + 1)) (pSeq (n + 1)) (xSeq n) ≤
      singleUserEE net (θSeq (n + 1)) (pSeq (n + 1)) (xSeq (n + 1))
theorem IsAlgo3Sequence_def : @IsAlgo3Sequence L M N = fun net θSeq pSeq xSeq ↦
    FeasibleSingleUser net (θSeq 0) (pSeq 0) (xSeq 0) ∧ ∀ n : ℕ, PhaseInRange (θSeq (n + 1)) ∧
      singleUserChannelGain net (θSeq n) (xSeq n) ≤
        singleUserChannelGain net (θSeq (n + 1)) (xSeq n) ∧
      FeasibleJointPhasePower net (xSeq n) (θSeq (n + 1)) (pSeq (n + 1)) ∧
      singleUserEE net (θSeq (n + 1)) (pSeq n) (xSeq n) ≤
        singleUserEE net (θSeq (n + 1)) (pSeq (n + 1)) (xSeq n) ∧
      FeasibleOnOff net (θSeq (n + 1)) (pSeq (n + 1)) (xSeq (n + 1)) ∧
      singleUserEE net (θSeq (n + 1)) (pSeq (n + 1)) (xSeq n) ≤
        singleUserEE net (θSeq (n + 1)) (pSeq (n + 1)) (xSeq (n + 1)) := by rfl
@[simp, grind =] theorem isAlgo3Sequence_iff (net : RISNetwork 1 L M N)
    (θSeq : ℕ → ∀ l, Fin (N l) → ℝ) (pSeq : ℕ → ℝ) (xSeq : ℕ → Fin L → ℝ) :
    IsAlgo3Sequence net θSeq pSeq xSeq ↔
      FeasibleSingleUser net (θSeq 0) (pSeq 0) (xSeq 0) ∧ ∀ n : ℕ, PhaseInRange (θSeq (n + 1)) ∧
        singleUserChannelGain net (θSeq n) (xSeq n) ≤
          singleUserChannelGain net (θSeq (n + 1)) (xSeq n) ∧
        FeasibleJointPhasePower net (xSeq n) (θSeq (n + 1)) (pSeq (n + 1)) ∧
        singleUserEE net (θSeq (n + 1)) (pSeq n) (xSeq n) ≤
          singleUserEE net (θSeq (n + 1)) (pSeq (n + 1)) (xSeq n) ∧
        FeasibleOnOff net (θSeq (n + 1)) (pSeq (n + 1)) (xSeq (n + 1)) ∧
        singleUserEE net (θSeq (n + 1)) (pSeq (n + 1)) (xSeq n) ≤
          singleUserEE net (θSeq (n + 1)) (pSeq (n + 1)) (xSeq (n + 1)) := by rfl
private theorem norm_effectiveChannel_le_bound (net : RISNetwork 1 L M N)
    (θ : ∀ l, Fin (N l) → ℝ) {x : Fin L → ℝ} (hx : BinaryOnOff x) :
    ‖effectiveChannel net θ x 0‖ ≤ ‖net.g 0‖ + ∑ l, ∑ m, ∑ i, ‖net.G l i m‖ * ‖net.h 0 l i‖ := by
  rw [effectiveChannel_def]
  have hsum_le : (∑ l, ‖(x l : ℂ) • cascadedRISChannel net θ 0 l‖) ≤
      ∑ l, ∑ m, ∑ i, ‖net.G l i m‖ * ‖net.h 0 l i‖ := sum_le_sum fun l _ ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hx.nonneg l)]
    have hvec_le : ‖cascadedRISChannel net θ 0 l‖ ≤ ∑ m, ∑ i, ‖net.G l i m‖ * ‖net.h 0 l i‖ := by
      rw [show cascadedRISChannel net θ 0 l =
        ∑ m, cascadedRISChannel net θ 0 l m • EuclideanSpace.single m 1 by
          ext m'; simp [Pi.single_apply]]
      refine (norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ ?_)
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, cascadedRISChannel_apply,
        conjTranspose_risPhaseMatrix]
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul, norm_star, norm_mul,
        show -Complex.I * (θ l i : ℂ) = (-(θ l i) : ℝ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (mul_le_mul (hx.le_one l) hvec_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  linarith [norm_add_le (net.g 0) (∑ l, (x l : ℂ) • cascadedRISChannel net θ 0 l),
    norm_sum_le univ fun l : Fin L ↦ (x l : ℂ) • cascadedRISChannel net θ 0 l]
/-- Feasibility, monotonicity, and convergence of single-user alternating optimization. -/
theorem algo3_feasible_monotone_and_tendsto (net : RISNetwork 1 L M N)
    {θSeq : ℕ → ∀ l, Fin (N l) → ℝ} {pSeq : ℕ → ℝ} {xSeq : ℕ → Fin L → ℝ}
    (hB : 0 ≤ net.B) (hμ : 0 ≤ net.μ) (hP₀ : 0 < net.P_user 0 + net.P_B) (hPR : 0 ≤ net.P_R)
    (halgo : IsAlgo3Sequence net θSeq pSeq xSeq) :
    (∀ n, FeasibleSingleUser net (θSeq n) (pSeq n) (xSeq n)) ∧
      Monotone (fun n ↦ singleUserEE net (θSeq n) (pSeq n) (xSeq n)) ∧
      ∃ eeLim : ℝ, Filter.Tendsto
        (fun n ↦ singleUserEE net (θSeq n) (pSeq n) (xSeq n)) Filter.atTop (nhds eeLim) := by
  obtain ⟨h0, hstep⟩ := (isAlgo3Sequence_iff net θSeq pSeq xSeq).mp halgo
  have hfeas : ∀ n, FeasibleSingleUser net (θSeq n) (pSeq n) (xSeq n) := Nat.rec h0 fun k _ ↦ by
    obtain ⟨hθ, _, hjp, _, hon, _⟩ := hstep k
    exact (feasibleSingleUser_iff _ _ _ _).mpr ⟨((feasibleOnOff_iff _ _ _ _).mp hon).1,
      ((feasibleJointPhasePower_iff _ _ _ _).mp hjp).2.1, hθ,
      ((feasibleOnOff_iff _ _ _ _).mp hon).2⟩
  have hpow_ge : ∀ p₁ x, 0 ≤ p₁ → BinaryOnOff x →
      net.P_user 0 + net.P_B ≤ singleUserPower net p₁ x := fun p₁ x hp₁ hx ↦ by
    rw [singleUserPower_apply, risPowerConsumption_apply]
    linarith [mul_nonneg hμ hp₁, sum_nonneg fun l (_ : l ∈ univ) ↦
      mul_nonneg (mul_nonneg (hx.nonneg l) (Nat.cast_nonneg (N l))) hPR]
  have hrate_mono : ∀ {p₁ p₂ g₁ g₂ : ℝ}, 0 ≤ p₁ → p₁ ≤ p₂ → 0 ≤ g₁ → g₁ ≤ g₂ →
      net.B * Real.logb 2 (1 + p₁ * g₁ / net.σ ^ 2) ≤
        net.B * Real.logb 2 (1 + p₂ * g₂ / net.σ ^ 2) := fun hp₁ hp₁₂ hg₁ hg₁₂ ↦ by
    have := div_le_div_of_nonneg_right (mul_le_mul hp₁₂ hg₁₂ hg₁ (hp₁.trans hp₁₂)) (sq_nonneg net.σ)
    exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by linarith [div_nonneg (mul_nonneg hp₁ hg₁) (sq_nonneg net.σ)]) (by linarith)) hB
  have hmono : Monotone (fun n ↦ singleUserEE net (θSeq n) (pSeq n) (xSeq n)) :=
    monotone_nat_of_le_succ fun n ↦ by
      obtain ⟨_, hgain, _, hee_p, _, hee_x⟩ := hstep n
      obtain ⟨_, ⟨hp0, _⟩, _, hx_bin⟩ := (feasibleSingleUser_iff _ _ _ _).mp (hfeas n)
      refine (le_trans ?_ hee_p).trans hee_x
      rw [singleUserEE_apply, singleUserEE_apply, singleUserRate_apply, singleUserRate_apply]
      exact div_le_div_of_nonneg_right
        (hrate_mono hp0 le_rfl (singleUserChannelGain_nonneg net (θSeq n) (xSeq n)) hgain)
        (hP₀.trans_le (hpow_ge _ _ hp0 hx_bin)).le
  let C := ‖net.g 0‖ + ∑ l, ∑ m, ∑ i, ‖net.G l i m‖ * ‖net.h 0 l i‖
  have hbdd : BddAbove (Set.range fun n ↦ singleUserEE net (θSeq n) (pSeq n) (xSeq n)) := by
    refine ⟨net.B * Real.logb 2 (1 + net.P_max * C ^ 2 / net.σ ^ 2) / (net.P_user 0 + net.P_B), ?_⟩
    rintro _ ⟨n, rfl⟩; dsimp only
    obtain ⟨_, ⟨hp0, hpmax⟩, _, hx_bin⟩ := (feasibleSingleUser_iff _ _ _ _).mp (hfeas n)
    have hP_ge := hpow_ge _ _ hp0 hx_bin
    have hch_le : singleUserChannelGain net (θSeq n) (xSeq n) ≤ C ^ 2 := by
      rw [singleUserChannelGain_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_effectiveChannel_le_bound net _ hx_bin) 2
    have hrate_le : singleUserRate net (θSeq n) (pSeq n) (xSeq n) ≤
        net.B * Real.logb 2 (1 + net.P_max * C ^ 2 / net.σ ^ 2) := by
      rw [singleUserRate_apply]
      exact hrate_mono hp0 hpmax (singleUserChannelGain_nonneg net (θSeq n) (xSeq n)) hch_le
    have hrate_nn : 0 ≤ net.B * Real.logb 2 (1 + net.P_max * C ^ 2 / net.σ ^ 2) :=
      mul_nonneg hB (Real.logb_nonneg (by norm_num) (by
        linarith [div_nonneg (mul_nonneg (hp0.trans hpmax) (sq_nonneg C)) (sq_nonneg net.σ)]))
    rw [singleUserEE_apply]
    exact (div_le_div_of_nonneg_right hrate_le (hP₀.trans_le hP_ge).le).trans
      (div_le_div_of_nonneg_left hrate_nn hP₀ hP_ge)
  exact ⟨hfeas, hmono, _, tendsto_atTop_ciSup hmono hbdd⟩
/-- Concrete phase-shift block update running `kSteps` of `scaPhaseSeq` and recovering angles. -/
noncomputable def algo3PhaseUpdate (net : RISNetwork 1 L M N) (x : Fin L → ℝ)
    (θ : ∀ l, Fin (N l) → ℝ) (kSteps : ℕ) : ∀ l, Fin (N l) → ℝ :=
  phaseAnglesFromConjVec
    (scaPhaseSeq (net.g 0) (stackedCascadedMatrix net x) (stackedConjPhaseVec θ) kSteps)
theorem algo3PhaseUpdate_def : @algo3PhaseUpdate L M N = fun net x θ kSteps ↦ phaseAnglesFromConjVec
    (scaPhaseSeq (net.g 0) (stackedCascadedMatrix net x) (stackedConjPhaseVec θ) kSteps) := by rfl
@[simp, grind =] theorem algo3PhaseUpdate_apply (net : RISNetwork 1 L M N) (x : Fin L → ℝ)
    (θ : ∀ l, Fin (N l) → ℝ) (kSteps : ℕ) (l : Fin L) (n : Fin (N l)) :
    algo3PhaseUpdate net x θ kSteps l n = phaseAnglesFromConjVec
      (scaPhaseSeq (net.g 0) (stackedCascadedMatrix net x) (stackedConjPhaseVec θ) kSteps) l n := by
  rfl
/-- `algo3PhaseUpdate` yields angles in $[0, 2\pi]$ and improves `singleUserChannelGain`. -/
theorem phaseInRange_and_gain_le_algo3PhaseUpdate (net : RISNetwork 1 L M N) (x : Fin L → ℝ)
    (θ : ∀ l, Fin (N l) → ℝ) (kSteps : ℕ) :
    PhaseInRange (algo3PhaseUpdate net x θ kSteps) ∧ singleUserChannelGain net θ x ≤
      singleUserChannelGain net (algo3PhaseUpdate net x θ kSteps) x := by
  have hv₀ := unitModulusVec_stackedConjPhaseVec θ
  have hvk := unitModulusVec_scaPhaseSeq (net.g 0) (stackedCascadedMatrix net x) hv₀ kSteps
  refine ⟨phaseInRange_phaseAnglesFromConjVec _, ?_⟩
  rw [singleUserChannelGain_eq_phaseChannelGain, singleUserChannelGain_eq_phaseChannelGain]
  change _ ≤ phaseChannelGain _ _ (stackedConjPhaseVec (phaseAnglesFromConjVec _))
  rw [stackedConjPhaseVec_phaseAnglesFromConjVec hvk]
  simpa only [scaPhaseSeq_zero] using (lemma2_sca_monotonicity_and_kkt (net.g 0)
    (stackedCascadedMatrix net x) hv₀).1 (Nat.zero_le kSteps)
/-- Concrete transmit-power update using clamped `stationaryPower` at positive channel gain. -/
noncomputable def algo3PowerUpdate (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (pPrev : ℝ) : ℝ :=
  if 0 < normalizedGain net θ x then clampIcc (minPower net.B (net.R_req 0)
    (normalizedGain net θ x)) net.P_max (stationaryPower (normalizedGain net θ x) net.μ
      (staticPower net x)) else pPrev
theorem algo3PowerUpdate_def : @algo3PowerUpdate L M N = fun net θ x pPrev ↦
    if 0 < normalizedGain net θ x then clampIcc (minPower net.B (net.R_req 0)
      (normalizedGain net θ x)) net.P_max (stationaryPower (normalizedGain net θ x) net.μ
        (staticPower net x)) else pPrev := by rfl
@[simp, grind =] theorem algo3PowerUpdate_apply (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (pPrev : ℝ) : algo3PowerUpdate net θ x pPrev =
      if 0 < normalizedGain net θ x then clampIcc (minPower net.B (net.R_req 0)
        (normalizedGain net θ x)) net.P_max (stationaryPower (normalizedGain net θ x) net.μ
          (staticPower net x)) else pPrev := by rfl
/-- Finite set of all feasible binary RIS activation vectors at fixed `(θ, p)`. -/
noncomputable def feasibleOnOffFinset (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    (p : ℝ) : Finset (Fin L → ℝ) :=
  @Finset.filter _ (FeasibleOnOff net θ p) (Classical.decPred _) (@Finset.image _ _
    (Classical.decEq _) (fun b : Fin L → Bool ↦ fun l ↦ if b l then (1 : ℝ) else 0) univ)
theorem feasibleOnOffFinset_def : @feasibleOnOffFinset L M N = fun net θ p ↦
    @Finset.filter _ (FeasibleOnOff net θ p) (Classical.decPred _) (@Finset.image _ _
      (Classical.decEq _) (fun b : Fin L → Bool ↦ fun l ↦ if b l then (1 : ℝ) else 0)
        univ) := by rfl
@[simp, grind =] theorem mem_feasibleOnOffFinset (net : RISNetwork 1 L M N)
    (θ : ∀ l, Fin (N l) → ℝ) (p : ℝ) (x : Fin L → ℝ) :
    x ∈ feasibleOnOffFinset net θ p ↔ FeasibleOnOff net θ p x := by
  classical
  simp only [feasibleOnOffFinset, mem_filter, mem_image, mem_univ, true_and]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun hf ↦ ⟨⟨fun l ↦ decide (x l = 1), ?_⟩, hf⟩⟩
  ext l; rcases (binaryOnOff_iff x).mp ((feasibleOnOff_iff _ _ _ _).mp hf).2 l with h | h <;>
    simp [h]
/-- Concrete RIS on-off update maximizing `singleUserEE` over `feasibleOnOffFinset`. -/
noncomputable def algo3OnOffUpdate (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    (p : ℝ) (xPrev : Fin L → ℝ) : Fin L → ℝ :=
  if h : (feasibleOnOffFinset net θ p).Nonempty then
    (exists_max_image (feasibleOnOffFinset net θ p) (singleUserEE net θ p) h).choose else xPrev
theorem algo3OnOffUpdate_def : @algo3OnOffUpdate L M N = fun net θ p xPrev ↦
    if h : (feasibleOnOffFinset net θ p).Nonempty then
      (exists_max_image (feasibleOnOffFinset net θ p) (singleUserEE net θ p) h).choose
    else xPrev := by rfl
@[simp, grind =] theorem algo3OnOffUpdate_apply (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    (p : ℝ) (xPrev : Fin L → ℝ) : algo3OnOffUpdate net θ p xPrev =
      if h : (feasibleOnOffFinset net θ p).Nonempty then
        (exists_max_image (feasibleOnOffFinset net θ p) (singleUserEE net θ p) h).choose
      else xPrev := by rfl
/-- For feasible `xPrev`, `algo3OnOffUpdate` maximizes `singleUserEE` on `FeasibleOnOff`. -/
theorem isMaxOn_algo3OnOffUpdate (net : RISNetwork 1 L M N) (θ : ∀ l, Fin (N l) → ℝ)
    (p : ℝ) {xPrev : Fin L → ℝ} (hPrev : FeasibleOnOff net θ p xPrev) :
    FeasibleOnOff net θ p (algo3OnOffUpdate net θ p xPrev) ∧
      IsMaxOn (singleUserEE net θ p) {x | FeasibleOnOff net θ p x}
        (algo3OnOffUpdate net θ p xPrev) := by
  have hne : (feasibleOnOffFinset net θ p).Nonempty :=
    ⟨xPrev, (mem_feasibleOnOffFinset net θ p xPrev).mpr hPrev⟩
  obtain ⟨hmem, hmax⟩ :=
    (exists_max_image (feasibleOnOffFinset net θ p) (singleUserEE net θ p) hne).choose_spec
  simp only [algo3OnOffUpdate_apply, hne, ↓reduceDIte]
  exact ⟨(mem_feasibleOnOffFinset net θ p _).mp hmem,
    fun x hx ↦ hmax x ((mem_feasibleOnOffFinset net θ p x).mpr hx)⟩
/-- Concrete single-user alternating iterate sequence `(θ^{(n)}, p_1^{(n)}, x^{(n)})`. -/
noncomputable def algo3ConcreteIter (net : RISNetwork 1 L M N) (kSteps : ℕ → ℕ)
    (θ₀ : ∀ l, Fin (N l) → ℝ) (p₀ : ℝ) (x₀ : Fin L → ℝ) :
    ℕ → (∀ l, Fin (N l) → ℝ) × ℝ × (Fin L → ℝ)
  | 0 => (θ₀, p₀, x₀)
  | n + 1 =>
    let cur := algo3ConcreteIter net kSteps θ₀ p₀ x₀ n
    let θ' := algo3PhaseUpdate net cur.2.2 cur.1 (kSteps n)
    (θ', algo3PowerUpdate net θ' cur.2.2 cur.2.1,
      algo3OnOffUpdate net θ' (algo3PowerUpdate net θ' cur.2.2 cur.2.1) cur.2.2)
theorem algo3ConcreteIter_def (net : RISNetwork 1 L M N) (kSteps : ℕ → ℕ)
    (θ₀ : ∀ l, Fin (N l) → ℝ) (p₀ : ℝ) (x₀ : Fin L → ℝ) :
    algo3ConcreteIter net kSteps θ₀ p₀ x₀ = Nat.rec (θ₀, p₀, x₀) fun n cur ↦
      let θ' := algo3PhaseUpdate net cur.2.2 cur.1 (kSteps n)
      (θ', algo3PowerUpdate net θ' cur.2.2 cur.2.1,
        algo3OnOffUpdate net θ' (algo3PowerUpdate net θ' cur.2.2 cur.2.1) cur.2.2) :=
  funext fun n ↦ Nat.rec rfl (fun _ ih ↦ by simp [algo3ConcreteIter, ih]) n
@[simp, grind =] theorem algo3ConcreteIter_zero (net : RISNetwork 1 L M N) (kSteps : ℕ → ℕ)
    (θ₀ : ∀ l, Fin (N l) → ℝ) (p₀ : ℝ) (x₀ : Fin L → ℝ) :
    algo3ConcreteIter net kSteps θ₀ p₀ x₀ 0 = (θ₀, p₀, x₀) := by rfl
@[simp, grind =] theorem algo3ConcreteIter_succ (net : RISNetwork 1 L M N) (kSteps : ℕ → ℕ)
    (θ₀ : ∀ l, Fin (N l) → ℝ) (p₀ : ℝ) (x₀ : Fin L → ℝ) (n : ℕ) :
    algo3ConcreteIter net kSteps θ₀ p₀ x₀ (n + 1) =
      let cur := algo3ConcreteIter net kSteps θ₀ p₀ x₀ n
      let θ' := algo3PhaseUpdate net cur.2.2 cur.1 (kSteps n)
      (θ', algo3PowerUpdate net θ' cur.2.2 cur.2.1,
        algo3OnOffUpdate net θ' (algo3PowerUpdate net θ' cur.2.2 cur.2.1) cur.2.2) := by rfl
/-- Feasibility, `IsAlgo3Sequence`, monotonicity, and convergence of `algo3ConcreteIter`. -/
theorem algo3_concrete_isAlgo3Sequence_and_tendsto (net : RISNetwork 1 L M N) (kSteps : ℕ → ℕ)
    {θ₀ : ∀ l, Fin (N l) → ℝ} {p₀ : ℝ} {x₀ : Fin L → ℝ}
    (hB : 0 < net.B) (hσ : 0 < net.σ) (hν : 0 < net.ν) (hP₀ : 0 < net.P_user 0 + net.P_B)
    (hPR : 0 ≤ net.P_R) (hR : 0 ≤ net.R_req 0) (hfeas₀ : FeasibleSingleUser net θ₀ p₀ x₀) :
    let iter := algo3ConcreteIter net kSteps θ₀ p₀ x₀
    IsAlgo3Sequence net (fun n ↦ (iter n).1) (fun n ↦ (iter n).2.1) (fun n ↦ (iter n).2.2) ∧
      (∀ n, FeasibleSingleUser net (iter n).1 (iter n).2.1 (iter n).2.2) ∧
      Monotone (fun n ↦ singleUserEE net (iter n).1 (iter n).2.1 (iter n).2.2) ∧
      ∃ eeLim : ℝ, Filter.Tendsto
        (fun n ↦ singleUserEE net (iter n).1 (iter n).2.1 (iter n).2.2)
        Filter.atTop (nhds eeLim) := by
  intro iter
  have hstep : ∀ {θ p x} (k : ℕ), FeasibleSingleUser net θ p x →
      let θ' := algo3PhaseUpdate net x θ k; let p' := algo3PowerUpdate net θ' x p
      let x' := algo3OnOffUpdate net θ' p' x
      (PhaseInRange θ' ∧ singleUserChannelGain net θ x ≤ singleUserChannelGain net θ' x ∧
        FeasibleJointPhasePower net x θ' p' ∧ singleUserEE net θ' p x ≤ singleUserEE net θ' p' x ∧
        FeasibleOnOff net θ' p' x' ∧ singleUserEE net θ' p' x ≤ singleUserEE net θ' p' x') ∧
      FeasibleSingleUser net θ' p' x' := by
    intro θ p x k hf θ' p' x'
    obtain ⟨hrate_n, hp_n, _, hx_n⟩ := (feasibleSingleUser_iff _ _ _ _).mp hf
    obtain ⟨hθ', hgain⟩ := phaseInRange_and_gain_le_algo3PhaseUpdate net x θ k
    have hσ2 : 0 < net.σ ^ 2 := sq_pos_of_pos hσ
    have hdiv : p * singleUserChannelGain net θ x / net.σ ^ 2 ≤
        p * singleUserChannelGain net θ' x / net.σ ^ 2 :=
      (div_le_div_iff_of_pos_right hσ2).mpr (mul_le_mul_of_nonneg_left hgain hp_n.1)
    have hjp_prev : FeasibleJointPhasePower net x θ' p := by
      refine (feasibleJointPhasePower_iff _ _ _ _).mpr ⟨hrate_n.trans ?_, hp_n, hθ'⟩
      rw [singleUserRate_apply, singleUserRate_apply]
      exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num)
        (by linarith [div_nonneg (mul_nonneg hp_n.1 (singleUserChannelGain_nonneg net θ x)) hσ2.le])
        (by linarith)) hB.le
    have hp_step : FeasibleJointPhasePower net x θ' p' ∧
        singleUserEE net θ' p x ≤ singleUserEE net θ' p' x := by
      dsimp only [p']; rw [algo3PowerUpdate_apply]; split_ifs with hg
      · have hm := ((feasibleJointPhasePower_iff_mem_Icc net x θ' p hB hR hg).mp hjp_prev).1
        obtain ⟨hjp', hmax_p, _⟩ := theorem1_singleUserEE_optimal net x θ' hB hν
          (staticPower_pos net x hP₀ hPR hx_n.nonneg) hR hg hθ' (hm.1.trans hm.2)
        exact ⟨hjp', hmax_p hjp_prev⟩
      · exact ⟨hjp_prev, le_rfl⟩
    have hon_prev : FeasibleOnOff net θ' p' x :=
      (feasibleOnOff_iff _ _ _ _).mpr ⟨((feasibleJointPhasePower_iff _ _ _ _).mp hp_step.1).1, hx_n⟩
    obtain ⟨hon', hmax_x⟩ := isMaxOn_algo3OnOffUpdate net θ' p' hon_prev
    exact ⟨⟨hθ', hgain, hp_step.1, hp_step.2, hon', hmax_x hon_prev⟩,
      (feasibleSingleUser_iff _ _ _ _).mpr ⟨((feasibleOnOff_iff _ _ _ _).mp hon').1,
        ((feasibleJointPhasePower_iff _ _ _ _).mp hp_step.1).2.1, hθ',
        ((feasibleOnOff_iff _ _ _ _).mp hon').2⟩⟩
  have hfeas_all : ∀ n, FeasibleSingleUser net (iter n).1 (iter n).2.1 (iter n).2.2 :=
    Nat.rec (by simpa [iter] using hfeas₀) fun n ih ↦ by
      simpa only [iter, algo3ConcreteIter_succ] using (hstep (kSteps n) ih).2
  have halgo : IsAlgo3Sequence net (fun n ↦ (iter n).1) (fun n ↦ (iter n).2.1)
      (fun n ↦ (iter n).2.2) := (isAlgo3Sequence_iff _ _ _ _).mpr ⟨hfeas_all 0, fun n ↦ by
    simpa only [iter, algo3ConcreteIter_succ] using (hstep (kSteps n) (hfeas_all n)).1⟩
  have hμ : 0 ≤ net.μ := by rw [RISNetwork.μ_apply]; exact inv_nonneg.mpr hν.le
  obtain ⟨_, hmono, hconv⟩ := algo3_feasible_monotone_and_tendsto net hB.le hμ hP₀ hPR halgo
  exact ⟨halgo, hfeas_all, hmono, hconv⟩
private noncomputable def saddleWitnessNet : RISNetwork 1 2 2 (fun _ ↦ 1) where
  g _ := 0; G _ := Matrix.of fun _ _ ↦ 1; h _ _ := EuclideanSpace.single 0 1
  B := 1; σ := 1; ν := 1; P_B := 1; P_user _ := 1; P_R := 1; R_req _ := 1; P_max := 2
/-- Non-degenerate `L = 2, M = 2` primal-dual saddle witness with nonzero switch coefficients. -/
theorem exists_saddle_witness_L2_M2 :
    ∃ (net : RISNetwork 1 2 2 (fun _ ↦ 1)) (θ : Fin 2 → Fin 1 → ℝ) (p₁ lam α : ℝ)
      (κ₁ κ₂ κ₃ : RISPair 2 → ℝ),
      let xStar := dualPrimalX net θ lam α κ₁ κ₂ κ₃; let yStar := dualPrimalY net p₁ α
      let zStar := dualPrimalZ net θ α κ₁ κ₂ κ₃
      0 < net.B ∧ 0 < net.σ ∧ 0 < net.R_req 0 ∧ 0 < p₁ ∧ 0 < lam ∧ 0 < α ∧
        (∀ l, switchCoeffC net θ lam α κ₁ κ₂ κ₃ l ≠ 0) ∧
        (∀ q, pairSwitchCoeff net θ α κ₁ κ₂ κ₃ q ≠ 0) ∧
        FeasibleLinearizedOnOff net θ p₁ xStar yStar zStar ∧
        OnOffComplementarySlackness net θ xStar yStar zStar α κ₁ κ₂ κ₃ ∧
        IsMaxOn (fun w : (Fin 2 → ℝ) × ℝ × (RISPair 2 → ℝ) ↦
            onOffDinkelbachObj net p₁ lam (w.1, w.2.1))
          {w | FeasibleLinearizedOnOff net θ p₁ w.1 w.2.1 w.2.2} (xStar, yStar, zStar) := by
  let θ₀ : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0; let α₀ : ℝ := 1 / (9 * Real.log 2)
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_gt : 1 / 9 < α₀ := by
    simp only [α₀]; rw [lt_div_iff₀ (by positivity)]
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  have hα_pos : 0 < α₀ := by linarith
  have hcasc : ∀ l m : Fin 2, cascadedRISChannel saddleWitnessNet θ₀ 0 l m = 1 := fun l m ↦ by
    simp [cascadedRISChannel_apply, saddleWitnessNet, θ₀, risPhaseMatrix_apply,
      Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct]
  have hinner2 : ∀ u v : EuclideanSpace ℂ (Fin 2), Complex.re (@inner ℂ _ _ u v) =
      Complex.re (star (u 0) * v 0 + star (u 1) * v 1) := fun u v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [Complex.mul_re]; ring
  have hg0 : saddleWitnessNet.g 0 = 0 := rfl
  have hDl : ∀ l : Fin 2, quadCoeffDl saddleWitnessNet θ₀ l = 2 := fun l ↦ by
    rw [quadCoeffDl_apply, hg0, inner_zero_left, Complex.zero_re, mul_zero, add_zero,
      norm_sq_eq_re_inner, hinner2, hcasc, hcasc]; norm_num
  have hDlm : ∀ q : RISPair 2, quadCoeffDlm saddleWitnessNet θ₀ q = 4 := fun q ↦ by
    rw [quadCoeffDlm_apply, hinner2, hcasc, hcasc, hcasc, hcasc]; norm_num
  have hC_pos : ∀ l : Fin 2, 0 < switchCoeffC saddleWitnessNet θ₀ (1 / 10) α₀ 0 0 0 l := fun l ↦ by
    rw [switchCoeffC_apply, hDl l]; simp [saddleWitnessNet]; linarith
  have hP_pos : ∀ q : RISPair 2, 0 < pairSwitchCoeff saddleWitnessNet θ₀ α₀ 0 0 0 q := fun q ↦ by
    rw [pairSwitchCoeff_apply, hDlm q]; simp; linarith
  have hx1 : dualPrimalX saddleWitnessNet θ₀ (1 / 10) α₀ 0 0 0 = fun _ ↦ 1 := by
    ext l; rw [dualPrimalX_apply, ite_eq_left_iff.mpr fun h ↦ absurd (hC_pos l) h]
  have hz1 : dualPrimalZ saddleWitnessNet θ₀ α₀ 0 0 0 = fun _ ↦ 1 := by
    ext q; rw [dualPrimalZ_apply, ite_eq_left_iff.mpr fun h ↦ absurd (hP_pos q) h]
  have hy8 : dualPrimalY saddleWitnessNet 1 α₀ = 8 := by
    rw [dualPrimalY_apply, minChannelGainAux_apply]; simp only [saddleWitnessNet, α₀]
    rw [show (1 : ℝ) / (Real.log 2 * (1 / (9 * Real.log 2))) - 1 ^ 2 / 1 = 8 by
      field_simp [hln2_pos.ne']; ring]; norm_num
  have hlin8 : linearizedChannelGain saddleWitnessNet θ₀ (fun _ ↦ 1) (fun _ ↦ 1) = 8 := by
    rw [linearizedChannelGain_apply, quadCoeffD0_apply, Fin.sum_univ_two, hDl, hDl, hg0]
    have huniv2 : (univ : Finset (RISPair 2)) = {⟨(1, 0), by decide⟩} := by
      ext ⟨⟨l, m⟩, hlm⟩; revert hlm; fin_cases l <;> fin_cases m <;> decide
    rw [huniv2, sum_singleton, hDlm]; norm_num
  have hfeas : FeasibleLinearizedOnOff saddleWitnessNet θ₀ 1
      (dualPrimalX saddleWitnessNet θ₀ (1 / 10) α₀ 0 0 0) (dualPrimalY saddleWitnessNet 1 α₀)
      (dualPrimalZ saddleWitnessNet θ₀ α₀ 0 0 0) := by
    rw [hx1, hy8, hz1, feasibleLinearizedOnOff_iff, isMcCormickPair_iff, binaryOnOff_iff, hlin8,
      minChannelGainAux_apply]
    exact ⟨le_rfl, fun _ ↦ by norm_num, by simp [saddleWitnessNet]; norm_num, fun _ ↦ Or.inr rfl⟩
  have hcs : OnOffComplementarySlackness saddleWitnessNet θ₀
      (dualPrimalX saddleWitnessNet θ₀ (1 / 10) α₀ 0 0 0) (dualPrimalY saddleWitnessNet 1 α₀)
      (dualPrimalZ saddleWitnessNet θ₀ α₀ 0 0 0) α₀ 0 0 0 := by
    rw [hx1, hy8, hz1, onOffComplementarySlackness_iff, hlin8]; simp
  obtain ⟨_, hmax_int, _, _⟩ := theorem2_integer_optimal_of_complementarySlackness saddleWitnessNet
    θ₀ (1 / 10) (by simp [saddleWitnessNet]) (by simp [saddleWitnessNet]) zero_lt_one hα_pos
    (fun _ ↦ ⟨le_rfl, le_rfl, le_rfl⟩) hfeas hcs
  exact ⟨saddleWitnessNet, θ₀, 1, 1 / 10, α₀, 0, 0, 0,
    by simp [saddleWitnessNet], by simp [saddleWitnessNet], by simp [saddleWitnessNet], zero_lt_one,
    by norm_num, hα_pos, fun l ↦ (hC_pos l).ne', fun q ↦ (hP_pos q).ne', hfeas, hcs, hmax_int⟩

end Papers.arxiv_2005_00269
end
