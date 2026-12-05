module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. A. Khan, Z. A. Malik, A. A. Nasir, M.
   Masood, "Relay Selection & Power Allocation for Maximizing Sum-Throughput of a Buffered Relay
   Network", arXiv:2011.12918 (v1), https://arxiv.org/abs/2011.12918v1, DOI:
   https://doi.org/10.1109/LCOMM.2020.2981882. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Set.Basic

/-!
# Buffered Half-Duplex Relay Network System Model and Feasibility Reformulation

Formalizes the two-hop decode-and-forward (DF) buffered half-duplex relay network model,
SINR/SNR and base-2 throughput expressions, constrained sum-throughput maximization problem,
and equivalent closed-interval power bounds from Sections II and III of Khan, Malik, Nasir,
and Masood (`arXiv:2011.12918v1`).

## Main declarations

- `Papers.arxiv_2011_12918.RelayNetwork`: physical channel gains, power limits, buffer sizes,
  and QoS rate thresholds for an `n`-relay buffered network with reciprocal inter-relay links.
- `Papers.arxiv_2011_12918.IsNonDegenerate`: strict positivity and channel non-vanishing
  conditions ensuring well-defined SNRs, rates, and finite box-constraint denominators.
- `Papers.arxiv_2011_12918.sinrSR`, `Papers.arxiv_2011_12918.snrRD`: S-R receiving-relay
  SINR $\gamma_{ij}$ and R-D destination SNR $\gamma_j$.
- `Papers.arxiv_2011_12918.rateSR`, `Papers.arxiv_2011_12918.rateRD`,
  `Papers.arxiv_2011_12918.sumThroughput`: instantaneous hop rates and sum-throughput
  $\uptau_{i,j}(P_j)$.
- `Papers.arxiv_2011_12918.IsFeasiblePower`: the five QoS, transmit-power, and buffer-state
  constraints of the sum-throughput maximization problem.
- `Papers.arxiv_2011_12918.powerMin`, `Papers.arxiv_2011_12918.powerMax`,
  `Papers.arxiv_2011_12918.feasibleRange`, `Papers.arxiv_2011_12918.feasiblePairs`:
  closed-form lower and upper relay power bounds $P_j^{\min}$, $P_{i,j}^{\max}$, feasible
  interval $\mathfrak{R}$, and feasible relay-pair set $\mathfrak{F}_R$.
- `Papers.arxiv_2011_12918.isFeasiblePower_iff_mem_feasibleRange`,
  `Papers.arxiv_2011_12918.mem_feasiblePairs_iff_exists_isFeasiblePower`: exact equivalence
  between the nonlinear rate/SINR/buffer constraints and the closed interval
  $[P_j^{\min}, P_{i,j}^{\max}]$ (with $i \neq j$ and $Q_i < Q_{\max}$), and between pair
  membership in $\mathfrak{F}_R$ and existence of a feasible transmit power.

## Source correspondence

- `document.tex`, Section II (,
  lines 138–170) and Section III (, ,
  lines 172–199).

## Formalization Notes

- None in this module; Section III (`document.tex:186, 190-198`) leaves the boundary cases
  $Q_i = Q_{\max}$ (where $2^{Q_{\max}/t - Q_i/t} - 1 = 0$ makes the receiving-buffer headroom
  constraint infeasible) and $P_j^{\min} = P_{i,j}^{\max}$ implicit; `feasibleRange` and
  `feasiblePairs` handle both boundary cases cleanly so
  `isFeasiblePower_iff_mem_feasibleRange` and `mem_feasiblePairs_iff_exists_isFeasiblePower`
  hold unconditionally under `IsNonDegenerate`.
-/

public section

namespace Papers.arxiv_2011_12918

/-- A two-hop buffered half-duplex relay network with `n` relays, reciprocal inter-relay
channels, source/relay power budgets, buffer states, and minimum rate requirements. -/
@[ext]
structure RelayNetwork (n : ℕ) where
  /-- Source-to-relay channel gains $g_k$. -/
  g : Fin n → ℂ
  /-- Relay-to-destination channel gains $h_k$. -/
  h : Fin n → ℂ
  /-- Inter-relay interference channel gains $e_{ij}$. -/
  e : Fin n → Fin n → ℂ
  /-- Source transmit power $P_s$. -/
  Ps : ℝ
  /-- Maximum relay transmit power $P_{\max}$. -/
  Pmax : ℝ
  /-- Noise power $N_0$ at each receiving node. -/
  N0 : ℝ
  /-- Transmission time-slot duration $t$. -/
  t : ℝ
  /-- Maximum buffer capacity $Q_{\max}$ at each relay. -/
  Qmax : ℝ
  /-- Current number of bits $Q_k$ stored in relay $k$'s buffer. -/
  Q : Fin n → ℝ
  /-- Minimum required rate $R_1$ on the source-to-relay hop. -/
  R1 : ℝ
  /-- Minimum required rate $R_2$ on the relay-to-destination hop. -/
  R2 : ℝ
  /-- Channel reciprocity for inter-relay links ($e_{ij} = e_{ji}$). -/
  reciprocal : ∀ i j, e i j = e j i

/-- Physical positivity and non-degeneracy conditions for an `n`-relay network: strictly
positive powers, slot duration, buffer capacity, rate thresholds, non-vanishing direct and
off-diagonal inter-relay channels, and valid buffer occupancies $0 \le Q_k \le Q_{\max}$. -/
def IsNonDegenerate {n : ℕ} (net : RelayNetwork n) : Prop :=
  0 < net.Ps ∧ 0 < net.Pmax ∧ 0 < net.N0 ∧ 0 < net.t ∧ 0 < net.Qmax ∧
  0 < net.R1 ∧ 0 < net.R2 ∧
  (∀ i, net.g i ≠ 0) ∧ (∀ j, net.h j ≠ 0) ∧ (∀ i j, i ≠ j → net.e i j ≠ 0) ∧
  (∀ i, 0 ≤ net.Q i ∧ net.Q i ≤ net.Qmax)

@[simp]
theorem isNonDegenerate_iff {n : ℕ} (net : RelayNetwork n) :
    IsNonDegenerate net ↔
      0 < net.Ps ∧ 0 < net.Pmax ∧ 0 < net.N0 ∧ 0 < net.t ∧ 0 < net.Qmax ∧
      0 < net.R1 ∧ 0 < net.R2 ∧
      (∀ i, net.g i ≠ 0) ∧ (∀ j, net.h j ≠ 0) ∧ (∀ i j, i ≠ j → net.e i j ≠ 0) ∧
      (∀ i, 0 ≤ net.Q i ∧ net.Q i ≤ net.Qmax) :=
  Iff.rfl

/-- Minimum S-R SINR threshold $\phi_1 = 2^{R_1} - 1$. -/
noncomputable def phi1 {n : ℕ} (net : RelayNetwork n) : ℝ :=
  (2 : ℝ) ^ net.R1 - 1

theorem phi1_def {n : ℕ} (net : RelayNetwork n) :
    phi1 net = (2 : ℝ) ^ net.R1 - 1 := by
  unfold phi1; rfl

/-- Minimum R-D SNR threshold $\phi_2 = 2^{R_2} - 1$. -/
noncomputable def phi2 {n : ℕ} (net : RelayNetwork n) : ℝ :=
  (2 : ℝ) ^ net.R2 - 1

theorem phi2_def {n : ℕ} (net : RelayNetwork n) :
    phi2 net = (2 : ℝ) ^ net.R2 - 1 := by
  unfold phi2; rfl

/-- Receiving-relay SINR $\gamma_{ij}(P_j) = \frac{P_s |g_i|^2}{N_0 + P_j |e_{ij}|^2}$ when
relay `i` receives from the source and relay `j` transmits at power `Pj`. -/
noncomputable def sinrSR {n : ℕ} (net : RelayNetwork n) (i j : Fin n) (Pj : ℝ) : ℝ :=
  net.Ps * Complex.normSq (net.g i) / (net.N0 + Pj * Complex.normSq (net.e i j))

theorem sinrSR_def {n : ℕ} (net : RelayNetwork n) (i j : Fin n) (Pj : ℝ) :
    sinrSR net i j Pj =
      net.Ps * Complex.normSq (net.g i) / (net.N0 + Pj * Complex.normSq (net.e i j)) := by
  unfold sinrSR; rfl

/-- Destination SNR $\gamma_j(P_j) = \frac{P_j |h_j|^2}{N_0}$ when relay `j` transmits at
power `Pj`. -/
noncomputable def snrRD {n : ℕ} (net : RelayNetwork n) (j : Fin n) (Pj : ℝ) : ℝ :=
  Pj * Complex.normSq (net.h j) / net.N0

theorem snrRD_def {n : ℕ} (net : RelayNetwork n) (j : Fin n) (Pj : ℝ) :
    snrRD net j Pj = Pj * Complex.normSq (net.h j) / net.N0 := by
  unfold snrRD; rfl

/-- Instantaneous source-to-relay rate
$\mathcal{R}_{ij}^{SR}(P_j) = \log_2(1 + \gamma_{ij}(P_j))$. -/
noncomputable def rateSR {n : ℕ} (net : RelayNetwork n) (i j : Fin n) (Pj : ℝ) : ℝ :=
  Real.logb 2 (1 + sinrSR net i j Pj)

theorem rateSR_def {n : ℕ} (net : RelayNetwork n) (i j : Fin n) (Pj : ℝ) :
    rateSR net i j Pj = Real.logb 2 (1 + sinrSR net i j Pj) := by
  unfold rateSR; rfl

/-- Instantaneous relay-to-destination rate
$\mathcal{R}_j^{RD}(P_j) = \log_2(1 + \gamma_j(P_j))$. -/
noncomputable def rateRD {n : ℕ} (net : RelayNetwork n) (j : Fin n) (Pj : ℝ) : ℝ :=
  Real.logb 2 (1 + snrRD net j Pj)

theorem rateRD_def {n : ℕ} (net : RelayNetwork n) (j : Fin n) (Pj : ℝ) :
    rateRD net j Pj = Real.logb 2 (1 + snrRD net j Pj) := by
  unfold rateRD; rfl

/-- Instantaneous network sum-throughput
$\uptau_{i,j}(P_j) = \mathcal{R}_{ij}^{SR}(P_j) + \mathcal{R}_j^{RD}(P_j)$. -/
noncomputable def sumThroughput {n : ℕ} (net : RelayNetwork n) (i j : Fin n) (Pj : ℝ) : ℝ :=
  rateSR net i j Pj + rateRD net j Pj

theorem sumThroughput_def {n : ℕ} (net : RelayNetwork n) (i j : Fin n) (Pj : ℝ) :
    sumThroughput net i j Pj = rateSR net i j Pj + rateRD net j Pj := by
  unfold sumThroughput; rfl

/-- Feasibility predicate for relay pair `(i, j)` and relay transmit power `Pj` in the
sum-throughput maximization problem (Eq. (1)): distinct relays `i ≠ j`, R-D QoS SNR threshold,
S-R QoS SINR threshold, maximum relay power bound, transmitting-buffer availability, and
receiving-buffer capacity availability. -/
def IsFeasiblePower {n : ℕ} (net : RelayNetwork n) (i j : Fin n) (Pj : ℝ) : Prop :=
  i ≠ j ∧
  phi2 net ≤ snrRD net j Pj ∧
  phi1 net ≤ sinrSR net i j Pj ∧
  Pj ≤ net.Pmax ∧
  rateRD net j Pj * net.t ≤ net.Q j ∧
  net.Q i + rateSR net i j Pj * net.t ≤ net.Qmax

@[simp]
theorem isFeasiblePower_iff {n : ℕ} (net : RelayNetwork n) (i j : Fin n) (Pj : ℝ) :
    IsFeasiblePower net i j Pj ↔
      i ≠ j ∧
      phi2 net ≤ snrRD net j Pj ∧
      phi1 net ≤ sinrSR net i j Pj ∧
      Pj ≤ net.Pmax ∧
      rateRD net j Pj * net.t ≤ net.Q j ∧
      net.Q i + rateSR net i j Pj * net.t ≤ net.Qmax :=
  Iff.rfl

/-- Lower transmit power bound
$P_j^{\min} = \max\left\{\frac{\phi_2 N_0}{|h_j|^2},
\frac{P_s |g_i|^2}{(2^{(Q_{\max}/t - Q_i/t)} - 1)|e_{ij}|^2} - \frac{N_0}{|e_{ij}|^2}\right\}$. -/
noncomputable def powerMin {n : ℕ} (net : RelayNetwork n) (i j : Fin n) : ℝ :=
  max (phi2 net * net.N0 / Complex.normSq (net.h j))
    (net.Ps * Complex.normSq (net.g i) /
        (((2 : ℝ) ^ (net.Qmax / net.t - net.Q i / net.t) - 1) * Complex.normSq (net.e i j)) -
      net.N0 / Complex.normSq (net.e i j))

theorem powerMin_def {n : ℕ} (net : RelayNetwork n) (i j : Fin n) :
    powerMin net i j =
      max (phi2 net * net.N0 / Complex.normSq (net.h j))
        (net.Ps * Complex.normSq (net.g i) /
            (((2 : ℝ) ^ (net.Qmax / net.t - net.Q i / net.t) - 1) * Complex.normSq (net.e i j)) -
          net.N0 / Complex.normSq (net.e i j)) := by
  unfold powerMin; rfl

/-- Upper transmit power bound
$P_{i,j}^{\max} = \min\left\{P_{\max},
\frac{P_s |g_i|^2 - \phi_1 N_0}{\phi_1 |e_{ij}|^2},
\frac{N_0 (2^{Q_j/t} - 1)}{|h_j|^2}\right\}$. -/
noncomputable def powerMax {n : ℕ} (net : RelayNetwork n) (i j : Fin n) : ℝ :=
  min net.Pmax
    (min ((net.Ps * Complex.normSq (net.g i) - phi1 net * net.N0) /
          (phi1 net * Complex.normSq (net.e i j)))
      (net.N0 * ((2 : ℝ) ^ (net.Q j / net.t) - 1) / Complex.normSq (net.h j)))

theorem powerMax_def {n : ℕ} (net : RelayNetwork n) (i j : Fin n) :
    powerMax net i j =
      min net.Pmax
        (min ((net.Ps * Complex.normSq (net.g i) - phi1 net * net.N0) /
              (phi1 net * Complex.normSq (net.e i j)))
          (net.N0 * ((2 : ℝ) ^ (net.Q j / net.t) - 1) / Complex.normSq (net.h j))) := by
  unfold powerMax; rfl

/-- Feasible relay transmit power interval $\mathfrak{R}_{i,j}$: $[P_j^{\min}, P_{i,j}^{\max}]$
when $i \neq j$ and the receiving relay has buffer headroom $Q_i < Q_{\max}$, and $\emptyset$
otherwise. -/
noncomputable def feasibleRange {n : ℕ} (net : RelayNetwork n) (i j : Fin n) : Set ℝ :=
  if i ≠ j ∧ net.Q i < net.Qmax then Set.Icc (powerMin net i j) (powerMax net i j) else ∅

@[simp]
theorem mem_feasibleRange_iff {n : ℕ} (net : RelayNetwork n) (i j : Fin n) (Pj : ℝ) :
    Pj ∈ feasibleRange net i j ↔
      i ≠ j ∧ net.Q i < net.Qmax ∧ powerMin net i j ≤ Pj ∧ Pj ≤ powerMax net i j := by
  simp [feasibleRange, and_assoc]

/-- Set of feasible relay pairs $\mathfrak{F}_R$ consisting of distinct pairs `(i, j)` with
receiving-buffer headroom $Q_i < Q_{\max}$ and nonempty power interval
$P_j^{\min} \le P_{i,j}^{\max}$. -/
noncomputable def feasiblePairs {n : ℕ} (net : RelayNetwork n) : Finset (Fin n × Fin n) := by
  classical
  exact (Finset.univ ×ˢ Finset.univ).filter fun p ↦
    p.1 ≠ p.2 ∧ net.Q p.1 < net.Qmax ∧ powerMin net p.1 p.2 ≤ powerMax net p.1 p.2

@[simp]
theorem mem_feasiblePairs_iff {n : ℕ} (net : RelayNetwork n) (p : Fin n × Fin n) :
    p ∈ feasiblePairs net ↔
      p.1 ≠ p.2 ∧ net.Q p.1 < net.Qmax ∧ powerMin net p.1 p.2 ≤ powerMax net p.1 p.2 := by
  classical
  simp [feasiblePairs]

/-- Strictly interior feasible relay pairs $\mathfrak{F}_R^{<}$ satisfying $i \neq j$,
$Q_i < Q_{\max}$, and $P_j^{\min} < P_{i,j}^{\max}$. -/
noncomputable def strictFeasiblePairs {n : ℕ} (net : RelayNetwork n) : Finset (Fin n × Fin n) := by
  classical
  exact (Finset.univ ×ˢ Finset.univ).filter fun p ↦
    p.1 ≠ p.2 ∧ net.Q p.1 < net.Qmax ∧ powerMin net p.1 p.2 < powerMax net p.1 p.2

@[simp]
theorem mem_strictFeasiblePairs_iff {n : ℕ} (net : RelayNetwork n) (p : Fin n × Fin n) :
    p ∈ strictFeasiblePairs net ↔
      p.1 ≠ p.2 ∧ net.Q p.1 < net.Qmax ∧ powerMin net p.1 p.2 < powerMax net p.1 p.2 := by
  classical
  simp [strictFeasiblePairs]

theorem strictFeasiblePairs_subset_feasiblePairs {n : ℕ} (net : RelayNetwork n) :
    strictFeasiblePairs net ⊆ feasiblePairs net := by
  intro p hp
  rw [mem_strictFeasiblePairs_iff] at hp
  rw [mem_feasiblePairs_iff]
  exact ⟨hp.1, hp.2.1, le_of_lt hp.2.2⟩

theorem feasibleRange_eq_empty_of_gt {n : ℕ} (net : RelayNetwork n) (i j : Fin n)
    (hgt : powerMax net i j < powerMin net i j) :
    feasibleRange net i j = ∅ := by
  ext Pj
  simp only [mem_feasibleRange_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ _ hmin hmax
  linarith

theorem phi1_pos {n : ℕ} {net : RelayNetwork n} (hR1 : 0 < net.R1) : 0 < phi1 net := by
  rw [phi1_def, sub_pos]
  exact Real.one_lt_rpow (by norm_num) hR1

theorem phi2_pos {n : ℕ} {net : RelayNetwork n} (hR2 : 0 < net.R2) : 0 < phi2 net := by
  rw [phi2_def, sub_pos]
  exact Real.one_lt_rpow (by norm_num) hR2

theorem powerMin_nonneg {n : ℕ} {net : RelayNetwork n} {i j : Fin n} (hN0 : 0 < net.N0)
    (hR2 : 0 < net.R2) :
    0 ≤ powerMin net i j := by
  rw [powerMin_def]
  refine le_max_of_le_left ?_
  exact div_nonneg (mul_nonneg (le_of_lt (phi2_pos hR2)) (le_of_lt hN0))
    (Complex.normSq_nonneg _)

private lemma logb_two_one_add_le_iff {x y : ℝ} (hx : 0 ≤ x) :
    Real.logb 2 (1 + x) ≤ y ↔ x ≤ (2 : ℝ) ^ y - 1 := by
  have h1x : 0 < 1 + x := by linarith
  have hb : (1 : ℝ) < 2 := by norm_num
  rw [Real.logb_le_iff_le_rpow hb h1x]
  constructor <;> intro h <;> linarith

/-- Under non-degeneracy, any power satisfying the R-D QoS constraint `phi2 ≤ snrRD` is
strictly positive. -/
theorem pos_of_phi2_le_snrRD {n : ℕ} {net : RelayNetwork n} (hnd : IsNonDegenerate net)
    {j : Fin n} {Pj : ℝ} (hc1 : phi2 net ≤ snrRD net j Pj) : 0 < Pj := by
  rcases hnd with ⟨_, _, hN0, _, _, _, hR2, _, hh, _, _⟩
  have hphi2 : 0 < phi2 net := phi2_pos hR2
  have hhj : 0 < Complex.normSq (net.h j) := Complex.normSq_pos.mpr (hh j)
  rw [snrRD_def, le_div_iff₀ hN0] at hc1
  by_contra hle
  push Not at hle
  have hmul : Pj * Complex.normSq (net.h j) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hhj)
  linarith [mul_pos hphi2 hN0]

/-- When the receiving relay's buffer is full ($Q_i \ge Q_{\max}$), no relay power satisfies Eq. (1)
under non-degeneracy. -/
theorem not_isFeasiblePower_of_buffer_full {n : ℕ} {net : RelayNetwork n}
    (hnd : IsNonDegenerate net) {i j : Fin n} (hQi : net.Qmax ≤ net.Q i) (Pj : ℝ) :
    ¬ IsFeasiblePower net i j Pj := by
  rintro ⟨_, hc1, _, _, _, hc5⟩
  have hPj : 0 < Pj := pos_of_phi2_le_snrRD hnd hc1
  rcases hnd with ⟨hPs, _, hN0, ht, _, _, _, hg, _, _, _⟩
  have hgi : 0 < Complex.normSq (net.g i) := Complex.normSq_pos.mpr (hg i)
  have hden : 0 < net.N0 + Pj * Complex.normSq (net.e i j) := by
    have : 0 ≤ Pj * Complex.normSq (net.e i j) :=
      mul_nonneg (le_of_lt hPj) (Complex.normSq_nonneg _)
    linarith
  have hsinr : 0 < sinrSR net i j Pj := by
    rw [sinrSR_def]; exact div_pos (mul_pos hPs hgi) hden
  have hrate : 0 < rateSR net i j Pj := by
    rw [rateSR_def]
    exact Real.logb_pos (by norm_num) (by linarith)
  have : 0 < rateSR net i j Pj * net.t := mul_pos hrate ht
  linarith

/-- When the transmitting relay's buffer is empty ($Q_j = 0$), no relay power satisfies both
the positive R-D rate requirement and buffer availability. -/
theorem not_isFeasiblePower_of_buffer_empty {n : ℕ} {net : RelayNetwork n}
    (hnd : IsNonDegenerate net) {i j : Fin n} (hQj : net.Q j = 0) (Pj : ℝ) :
    ¬ IsFeasiblePower net i j Pj := by
  rintro ⟨_, hc1, _, _, hc4, _⟩
  rcases hnd with ⟨_, _, _, ht, _, _, hR2, _, _, _, _⟩
  have hphi2 : 0 < phi2 net := phi2_pos hR2
  have hrate : 0 < rateRD net j Pj := by
    rw [rateRD_def]
    exact Real.logb_pos (by norm_num) (by linarith)
  have : 0 < rateRD net j Pj * net.t := mul_pos hrate ht
  linarith

/-- Exact equivalence between the five nonlinear SINR, SNR, power, and buffer constraints of
Eq. (1) and membership in `feasibleRange net i j` (Eq. (2)). -/
theorem isFeasiblePower_iff_mem_feasibleRange {n : ℕ} {net : RelayNetwork n}
    (hnd : IsNonDegenerate net) (i j : Fin n) (Pj : ℝ) :
    IsFeasiblePower net i j Pj ↔ Pj ∈ feasibleRange net i j := by
  by_cases hij : i = j
  · subst hij
    simp only [isFeasiblePower_iff, ne_eq, not_true_eq_false, false_and,
      mem_feasibleRange_iff]
  by_cases hQi : net.Q i < net.Qmax
  · rcases hnd with ⟨hPs, _, hN0, ht, _, hR1, hR2, hg, hh, he, _⟩
    have hgi : 0 < Complex.normSq (net.g i) := Complex.normSq_pos.mpr (hg i)
    have hhj : 0 < Complex.normSq (net.h j) := Complex.normSq_pos.mpr (hh j)
    have heij : 0 < Complex.normSq (net.e i j) := Complex.normSq_pos.mpr (he i j hij)
    have hphi1 : 0 < phi1 net := phi1_pos hR1
    have hphi2 : 0 < phi2 net := phi2_pos hR2
    have h_c1 : phi2 net ≤ snrRD net j Pj ↔
        phi2 net * net.N0 / Complex.normSq (net.h j) ≤ Pj := by
      rw [snrRD_def, le_div_iff₀ hN0, div_le_iff₀ hhj]
    have h_c2 (hPj : 0 ≤ Pj) : phi1 net ≤ sinrSR net i j Pj ↔
        Pj ≤ (net.Ps * Complex.normSq (net.g i) - phi1 net * net.N0) /
          (phi1 net * Complex.normSq (net.e i j)) := by
      have hden : 0 < net.N0 + Pj * Complex.normSq (net.e i j) := by positivity
      rw [sinrSR_def, le_div_iff₀ hden, le_div_iff₀ (mul_pos hphi1 heij)]
      constructor <;> intro h <;> nlinarith
    have h_c4 (hPj : 0 ≤ Pj) : rateRD net j Pj * net.t ≤ net.Q j ↔
        Pj ≤ net.N0 * ((2 : ℝ) ^ (net.Q j / net.t) - 1) / Complex.normSq (net.h j) := by
      have hsnr_nn : 0 ≤ snrRD net j Pj := by
        rw [snrRD_def]; exact div_nonneg (mul_nonneg hPj (le_of_lt hhj)) (le_of_lt hN0)
      rw [rateRD_def, ← le_div_iff₀ ht, logb_two_one_add_le_iff hsnr_nn, snrRD_def,
        div_le_iff₀ hN0, le_div_iff₀ hhj]
      constructor <;> intro h <;> nlinarith
    have h_c5 (hPj : 0 ≤ Pj) : net.Q i + rateSR net i j Pj * net.t ≤ net.Qmax ↔
        net.Ps * Complex.normSq (net.g i) /
            (((2 : ℝ) ^ (net.Qmax / net.t - net.Q i / net.t) - 1) * Complex.normSq (net.e i j)) -
          net.N0 / Complex.normSq (net.e i j) ≤ Pj := by
      have hden : 0 < net.N0 + Pj * Complex.normSq (net.e i j) := by positivity
      have hsinr_nn : 0 ≤ sinrSR net i j Pj := by
        rw [sinrSR_def]
        exact div_nonneg (mul_nonneg (le_of_lt hPs) (le_of_lt hgi)) (le_of_lt hden)
      have hexp_pos : 0 < net.Qmax / net.t - net.Q i / net.t := by
        rw [← sub_div]; exact div_pos (sub_pos.mpr hQi) ht
      have hpow_pos : 0 < (2 : ℝ) ^ (net.Qmax / net.t - net.Q i / net.t) - 1 := by
        rw [sub_pos]; exact Real.one_lt_rpow (by norm_num) hexp_pos
      rw [← le_sub_iff_add_le', ← le_div_iff₀ ht, sub_div, rateSR_def,
        logb_two_one_add_le_iff hsinr_nn, sinrSR_def, div_le_iff₀ hden, sub_le_iff_le_add,
        div_le_iff₀ (mul_pos hpow_pos heij)]
      have hclear : (Pj + net.N0 / Complex.normSq (net.e i j)) *
          (((2 : ℝ) ^ (net.Qmax / net.t - net.Q i / net.t) - 1) * Complex.normSq (net.e i j)) =
          (net.N0 + Pj * Complex.normSq (net.e i j)) *
          ((2 : ℝ) ^ (net.Qmax / net.t - net.Q i / net.t) - 1) := by
        field_simp [ne_of_gt heij]
        ring
      rw [hclear, mul_comm ((2 : ℝ) ^ (net.Qmax / net.t - net.Q i / net.t) - 1)]
    rw [isFeasiblePower_iff, mem_feasibleRange_iff, powerMin_def, powerMax_def]
    simp only [max_le_iff, le_min_iff]
    constructor
    · rintro ⟨_, hc1, hc2, hc3, hc4, hc5⟩
      have h1 : phi2 net * net.N0 / Complex.normSq (net.h j) ≤ Pj := h_c1.mp hc1
      have hPj : 0 ≤ Pj :=
        le_trans (div_nonneg (mul_nonneg (le_of_lt hphi2) (le_of_lt hN0)) (le_of_lt hhj)) h1
      exact ⟨hij, hQi, ⟨h1, (h_c5 hPj).mp hc5⟩, hc3, (h_c2 hPj).mp hc2, (h_c4 hPj).mp hc4⟩
    · rintro ⟨_, _, ⟨h1, h5⟩, h3, h2, h4⟩
      have hPj : 0 ≤ Pj :=
        le_trans (div_nonneg (mul_nonneg (le_of_lt hphi2) (le_of_lt hN0)) (le_of_lt hhj)) h1
      exact ⟨hij, h_c1.mpr h1, (h_c2 hPj).mpr h2, h3, (h_c4 hPj).mpr h4, (h_c5 hPj).mpr h5⟩
  · have hge : net.Qmax ≤ net.Q i := not_lt.mp hQi
    constructor
    · intro hfeas
      exact False.elim (not_isFeasiblePower_of_buffer_full hnd hge Pj hfeas)
    · intro hmem
      rw [mem_feasibleRange_iff] at hmem
      exact False.elim (hQi hmem.2.1)

/-- Exact characterization of $\mathfrak{F}_R$: under non-degeneracy, a relay pair `(i, j)`
belongs to `feasiblePairs net` if and only if there exists a feasible transmit power `Pj`
satisfying Eq. (1). -/
theorem mem_feasiblePairs_iff_exists_isFeasiblePower {n : ℕ} {net : RelayNetwork n}
    (hnd : IsNonDegenerate net) (p : Fin n × Fin n) :
    p ∈ feasiblePairs net ↔ ∃ Pj : ℝ, IsFeasiblePower net p.1 p.2 Pj := by
  rw [mem_feasiblePairs_iff]
  constructor
  · rintro ⟨hij, hQi, hbounds⟩
    refine ⟨powerMin net p.1 p.2, (isFeasiblePower_iff_mem_feasibleRange hnd p.1 p.2 _).mpr ?_⟩
    rw [mem_feasibleRange_iff]
    exact ⟨hij, hQi, le_rfl, hbounds⟩
  · rintro ⟨Pj, hfeas⟩
    have hmem := (isFeasiblePower_iff_mem_feasibleRange hnd p.1 p.2 Pj).mp hfeas
    rw [mem_feasibleRange_iff] at hmem
    exact ⟨hmem.1, hmem.2.1, le_trans hmem.2.2.1 hmem.2.2.2⟩

end Papers.arxiv_2011_12918
