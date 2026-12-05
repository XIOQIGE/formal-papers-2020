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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2011_12918.BoundaryOptimality

/-!
# JPASS and RSS Relay Selection Schemes, Optimality, and Complexity

Formalizes the Joint Relay Power Allocation and Selection Scheme (JPASS), the Ratio Selection
Scheme (RSS), conventional half-duplex (HD) fallback mode, Table 1 arithmetic operation counts,
channel reciprocity coupling, the imperfect-CSI variance identity, and non-vacuity benchmark
networks from Sections III and IV of Khan, Malik, Nasir, and Masood (`arXiv:2011.12918v1`).

## Main declarations

- `Papers.arxiv_2011_12918.pairEndpointThroughput`,
  `Papers.arxiv_2011_12918.pairBestPower`: optimal boundary power and throughput for a
  given relay pair `(i, j)`.
- `Papers.arxiv_2011_12918.jpassFullDuplexPair`,
  `Papers.arxiv_2011_12918.jpassFullDuplexThroughput`,
  `Papers.arxiv_2011_12918.jpassFullDuplex_optimal`: JPASS selection when
  $\mathfrak{F}_R \neq \emptyset$, unconditional feasibility of the JPASS solution, and global
  optimality over all feasible triples `(i, j, Pj)`.
- `Papers.arxiv_2011_12918.hdModeThroughput`,
  `Papers.arxiv_2011_12918.hdModeThroughput_ge_sr`,
  `Papers.arxiv_2011_12918.hdModeThroughput_ge_rd`,
  `Papers.arxiv_2011_12918.hdModeThroughput_achievable`: conventional HD fallback mode when
  $\mathfrak{F}_R = \emptyset$, single-hop optimality, and concrete HD attainment.
- `Papers.arxiv_2011_12918.jpassThroughput`,
  `Papers.arxiv_2011_12918.jpassThroughput_optimal`,
  `Papers.arxiv_2011_12918.jpassThroughput_eq_hdMode_of_no_feasible`: end-to-end JPASS
  throughput across both full-duplex-mimicking and HD fallback regimes.
- `Papers.arxiv_2011_12918.rssRatio`, `Papers.arxiv_2011_12918.rssPair`,
  `Papers.arxiv_2011_12918.rssFeasiblePair`, `Papers.arxiv_2011_12918.rssThroughput`,
  `Papers.arxiv_2011_12918.rssFeasibleThroughputCombined`,
  `Papers.arxiv_2011_12918.rss_le_jpass_of_mem_feasiblePairs`,
  `Papers.arxiv_2011_12918.rssFeasible_feasible_and_le_jpass`: RSS heuristic selection,
  suboptimality bound against JPASS, buffer-feasible variant, and full-mode combined throughput.
- `Papers.arxiv_2011_12918.jpassFlops`, `Papers.arxiv_2011_12918.rssFlops`,
  `Papers.arxiv_2011_12918.rssFlops_lt_jpassFlops`,
  `Papers.arxiv_2011_12918.rssComparisons_lt_jpassComparisons`: Table 1 FLOP and comparison
  counts showing strict complexity reduction for every $n \ge 2$.
- `Papers.arxiv_2011_12918.normSq_add_integral_eq`: imperfect-CSI variance identity
  $\sigma_h^2 = \sigma_{\hat{h}}^2 + \sigma_\eta^2$ for uncorrelated estimation error.
- `Papers.arxiv_2011_12918.benchmarkNetwork_isNonDegenerate`,
  `Papers.arxiv_2011_12918.benchmarkNetwork_feasiblePairs_nonempty`: concrete 3-relay
  witness establishing joint satisfiability of all network assumptions.

## Source correspondence

- `document.tex`, Section III-A (lines 302–356), Section III-B
  (lines 361–383), Complexity Analysis Table 1 (lines 419–436), Remark (lines 449–455), and
  Section IV imperfect CSI model (lines 524–526).

## Formalization Notes

- Section III-A, Step 2 (`document.tex:314-317`) writes strict inequalities
  $Q_i + \mathcal{R}_{ij}^{SR}(0)t < Q_{\max}$, $P_j < P_{\max}$, and
  $\mathcal{R}_j^{RD}(P_j)t < Q_j$ for the conventional HD fallback `arg max`; as proved in
  `not_exists_max_rateRD_strict`, strict inequalities leave the R-D supremum unattained on
  $[0, P_j^{\mathrm{HD},\max})$ whenever a strictly feasible $P_j$ exists, so
  `hdSrCandidateSet` and `hdMaxPower` formalize the closed constraints `≤`.
- Section III-B (`document.tex:368`) writes $\frac{g_i h_j}{e_{ij}}$ for complex channel
  gains; `rssRatio` uses channel magnitudes $\frac{|g_i||h_j|}{|e_{ij}|}$.
- Section III-B (`document.tex:375`) defines RSS when $\mathfrak{F}_R \neq \emptyset$ via the
  unconstrained argmax $(\hat{i}, \hat{j}) = \arg\max_{i \neq j} \frac{|g_i||h_j|}{|e_{ij}|}$
  over all distinct pairs rather than over $\mathfrak{F}_R$. Because this ratio ignores buffer
  occupancies $Q_i, Q_j$, $(\hat{i}, \hat{j})$ can fall outside $\mathfrak{F}_R$ even when
  $\mathfrak{F}_R \neq \emptyset$, as witnessed by
  `exists_rssPair_infeasible_when_feasiblePairs_nonempty`.
-/

public section

namespace Papers.arxiv_2011_12918

/-- Maximum sum-throughput of relay pair `p = (i, j)` over its two boundary powers
$\{P_j^{\min}, P_{i,j}^{\max}\}$. -/
noncomputable def pairEndpointThroughput {n : ℕ} (net : RelayNetwork n)
    (p : Fin n × Fin n) : ℝ :=
  max (sumThroughput net p.1 p.2 (powerMin net p.1 p.2))
    (sumThroughput net p.1 p.2 (powerMax net p.1 p.2))

theorem pairEndpointThroughput_def {n : ℕ} (net : RelayNetwork n) (p : Fin n × Fin n) :
    pairEndpointThroughput net p =
      max (sumThroughput net p.1 p.2 (powerMin net p.1 p.2))
        (sumThroughput net p.1 p.2 (powerMax net p.1 p.2)) := by
  unfold pairEndpointThroughput; rfl

/-- Boundary power achieving `pairEndpointThroughput net p`. -/
noncomputable def pairBestPower {n : ℕ} (net : RelayNetwork n) (p : Fin n × Fin n) : ℝ := by
  classical
  exact if sumThroughput net p.1 p.2 (powerMax net p.1 p.2) ≤
      sumThroughput net p.1 p.2 (powerMin net p.1 p.2) then
    powerMin net p.1 p.2
  else
    powerMax net p.1 p.2

theorem sumThroughput_pairBestPower {n : ℕ} (net : RelayNetwork n) (p : Fin n × Fin n) :
    sumThroughput net p.1 p.2 (pairBestPower net p) = pairEndpointThroughput net p := by
  classical
  rw [pairBestPower, pairEndpointThroughput_def]
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (le_of_lt (not_le.mp h))).symm

theorem pairBestPower_mem_feasibleRange {n : ℕ} {net : RelayNetwork n}
    {p : Fin n × Fin n} (hp : p ∈ feasiblePairs net) :
    pairBestPower net p ∈ feasibleRange net p.1 p.2 := by
  classical
  rcases (mem_feasiblePairs_iff net p).mp hp with ⟨hij, hQi, hle⟩
  rw [pairBestPower, mem_feasibleRange_iff]
  split_ifs
  · exact ⟨hij, hQi, le_rfl, hle⟩
  · exact ⟨hij, hQi, hle, le_rfl⟩

/-- For any feasible pair `p ∈ feasiblePairs net`, the boundary power `pairBestPower net p`
unconditionally satisfies all constraints of Eq. (1). -/
theorem isFeasiblePower_pairBestPower {n : ℕ} {net : RelayNetwork n}
    (hnd : IsNonDegenerate net) {p : Fin n × Fin n} (hp : p ∈ feasiblePairs net) :
    IsFeasiblePower net p.1 p.2 (pairBestPower net p) :=
  (isFeasiblePower_iff_mem_feasibleRange hnd p.1 p.2 _).mpr
    (pairBestPower_mem_feasibleRange hp)

/-- Relay pair selected by JPASS when $\mathfrak{F}_R \neq \emptyset$ (Section III-A, Step 3). -/
noncomputable def jpassFullDuplexPair {n : ℕ} (net : RelayNetwork n)
    (hne : (feasiblePairs net).Nonempty) : Fin n × Fin n :=
  (Finset.exists_max_image (feasiblePairs net) (pairEndpointThroughput net) hne).choose

theorem jpassFullDuplexPair_mem {n : ℕ} (net : RelayNetwork n)
    (hne : (feasiblePairs net).Nonempty) :
    jpassFullDuplexPair net hne ∈ feasiblePairs net :=
  (Finset.exists_max_image (feasiblePairs net) (pairEndpointThroughput net) hne).choose_spec.1

theorem pairEndpointThroughput_le_jpassFullDuplex {n : ℕ} (net : RelayNetwork n)
    (hne : (feasiblePairs net).Nonempty) {p : Fin n × Fin n}
    (hp : p ∈ feasiblePairs net) :
    pairEndpointThroughput net p ≤
      pairEndpointThroughput net (jpassFullDuplexPair net hne) :=
  (Finset.exists_max_image (feasiblePairs net) (pairEndpointThroughput net) hne).choose_spec.2 p hp

/-- Relay transmit power selected by JPASS when $\mathfrak{F}_R \neq \emptyset$. -/
noncomputable def jpassFullDuplexPower {n : ℕ} (net : RelayNetwork n)
    (hne : (feasiblePairs net).Nonempty) : ℝ :=
  pairBestPower net (jpassFullDuplexPair net hne)

/-- Sum-throughput achieved by JPASS when $\mathfrak{F}_R \neq \emptyset$. -/
noncomputable def jpassFullDuplexThroughput {n : ℕ} (net : RelayNetwork n)
    (hne : (feasiblePairs net).Nonempty) : ℝ :=
  sumThroughput net (jpassFullDuplexPair net hne).1 (jpassFullDuplexPair net hne).2
    (jpassFullDuplexPower net hne)

theorem jpassFullDuplexThroughput_eq {n : ℕ} (net : RelayNetwork n)
    (hne : (feasiblePairs net).Nonempty) :
    jpassFullDuplexThroughput net hne =
      pairEndpointThroughput net (jpassFullDuplexPair net hne) :=
  sumThroughput_pairBestPower net (jpassFullDuplexPair net hne)

theorem isFeasiblePower_jpassFullDuplex {n : ℕ} {net : RelayNetwork n}
    (hnd : IsNonDegenerate net) (hne : (feasiblePairs net).Nonempty) :
    IsFeasiblePower net (jpassFullDuplexPair net hne).1 (jpassFullDuplexPair net hne).2
      (jpassFullDuplexPower net hne) :=
  isFeasiblePower_pairBestPower hnd (jpassFullDuplexPair_mem net hne)

/-- Global optimality of JPASS (`document.tex:290-296, 350-353`): for every feasible relay
pair `(i, j)` and every feasible transmit power `Pj`, $\mathfrak{F}_R$ is nonempty, the JPASS
selected pair and power satisfy `IsFeasiblePower`, and
$\uptau_{i,j}(P_j) \le \uptau_{\mathrm{JPASS}}$. -/
theorem jpassFullDuplex_optimal {n : ℕ} {net : RelayNetwork n}
    (hnd : IsNonDegenerate net) {i j : Fin n} {Pj : ℝ} (hfeas : IsFeasiblePower net i j Pj) :
    ∃ hne : (feasiblePairs net).Nonempty,
      IsFeasiblePower net (jpassFullDuplexPair net hne).1 (jpassFullDuplexPair net hne).2
        (jpassFullDuplexPower net hne) ∧
      sumThroughput net i j Pj ≤ jpassFullDuplexThroughput net hne := by
  have hpair := isFeasiblePower_sumThroughput_le_endpoint_max hnd hfeas
  have hne : (feasiblePairs net).Nonempty := ⟨(i, j), hpair.1⟩
  refine ⟨hne, isFeasiblePower_jpassFullDuplex hnd hne, ?_⟩
  rw [jpassFullDuplexThroughput_eq]
  have hle : sumThroughput net i j Pj ≤ pairEndpointThroughput net (i, j) := by
    rw [pairEndpointThroughput_def]; exact hpair.2
  exact le_trans hle (pairEndpointThroughput_le_jpassFullDuplex net hne hpair.1)

/-- Candidate receiving relays in conventional half-duplex (HD) fallback mode
(Section III-A, Step 2, `document.tex:314-317`): relays `i` satisfying
$Q_i + \mathcal{R}_i^{SR}(0) t \le Q_{\max}$ (using closed `≤` bounds). -/
noncomputable def hdSrCandidateSet {n : ℕ} (net : RelayNetwork n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ net.Q i + rateSR net i i 0 * net.t ≤ net.Qmax

@[simp]
theorem mem_hdSrCandidateSet_iff {n : ℕ} (net : RelayNetwork n) (i : Fin n) :
    i ∈ hdSrCandidateSet net ↔ net.Q i + rateSR net i i 0 * net.t ≤ net.Qmax := by
  classical
  simp [hdSrCandidateSet]

/-- Maximum buffer- and power-feasible R-D transmit power for relay `j` in conventional HD
fallback mode: $\min\{P_{\max}, N_0 (2^{Q_j / t} - 1) / |h_j|^2\}$. -/
noncomputable def hdMaxPower {n : ℕ} (net : RelayNetwork n) (j : Fin n) : ℝ :=
  min net.Pmax (net.N0 * ((2 : ℝ) ^ (net.Q j / net.t) - 1) / Complex.normSq (net.h j))

theorem hdMaxPower_def {n : ℕ} (net : RelayNetwork n) (j : Fin n) :
    hdMaxPower net j =
      min net.Pmax (net.N0 * ((2 : ℝ) ^ (net.Q j / net.t) - 1) / Complex.normSq (net.h j)) := by
  unfold hdMaxPower; rfl

/-- In JPASS Step 2 (`document.tex:315-316`), imposing strict inequalities $P_j < P_{\max}$ and
$\mathcal{R}_j^{RD}(P_j)t < Q_j$ yields an open upper-bounded interval $[0, P_j^{\mathrm{HD},\max})$
on which $\mathcal{R}_j^{RD}$ is strictly increasing (and hence never attains a maximum: any
feasible $P_j$ forces $0 < P_j^{\mathrm{HD},\max}$ and is strictly beaten by
$(P_j + P_j^{\mathrm{HD},\max}) / 2$). -/
theorem not_exists_max_rateRD_strict {n : ℕ} {net : RelayNetwork n}
    (hN0 : 0 < net.N0) (ht : 0 < net.t) {j : Fin n} (hh : net.h j ≠ 0) :
    ¬ ∃ Pj : ℝ, 0 ≤ Pj ∧ Pj < net.Pmax ∧ rateRD net j Pj * net.t < net.Q j ∧
      ∀ P' : ℝ, 0 ≤ P' → P' < net.Pmax → rateRD net j P' * net.t < net.Q j →
        rateRD net j P' ≤ rateRD net j Pj := by
  rintro ⟨Pj, hPj0, hPj_max, hPj_buf, hopt⟩
  have hhj : 0 < Complex.normSq (net.h j) := Complex.normSq_pos.mpr hh
  have hPj_lt_buf : Pj < net.N0 * ((2 : ℝ) ^ (net.Q j / net.t) - 1) / Complex.normSq (net.h j) := by
    have hsnr_nn : 0 ≤ snrRD net j Pj := by
      rw [snrRD_def]; exact div_nonneg (mul_nonneg hPj0 (le_of_lt hhj)) (le_of_lt hN0)
    have h1snr : 0 < 1 + snrRD net j Pj := by linarith
    rw [rateRD_def, ← lt_div_iff₀ ht,
      Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) h1snr, snrRD_def,
      add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ hN0] at hPj_buf
    rw [lt_div_iff₀ hhj]
    linarith
  have hPj_lt_hd : Pj < hdMaxPower net j := by
    rw [hdMaxPower_def]; exact lt_min hPj_max hPj_lt_buf
  set P' := (Pj + hdMaxPower net j) / 2
  have hPj_lt_P' : Pj < P' := by simp only [P']; linarith
  have hP'_lt_hd : P' < hdMaxPower net j := by simp only [P']; linarith
  have hP'0 : 0 ≤ P' := le_trans hPj0 (le_of_lt hPj_lt_P')
  have hP'_max : P' < net.Pmax := lt_of_lt_of_le hP'_lt_hd (min_le_left _ _)
  have hP'_buf_lt : P' < net.N0 * ((2 : ℝ) ^ (net.Q j / net.t) - 1) / Complex.normSq (net.h j) :=
    lt_of_lt_of_le hP'_lt_hd (min_le_right _ _)
  have hP'_buf : rateRD net j P' * net.t < net.Q j := by
    have hsnr_nn : 0 ≤ snrRD net j P' := by
      rw [snrRD_def]; exact div_nonneg (mul_nonneg hP'0 (le_of_lt hhj)) (le_of_lt hN0)
    have h1snr : 0 < 1 + snrRD net j P' := by linarith
    rw [lt_div_iff₀ hhj] at hP'_buf_lt
    rw [rateRD_def, ← lt_div_iff₀ ht,
      Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) h1snr, snrRD_def,
      add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ hN0]
    linarith
  have hle := hopt P' hP'0 hP'_max hP'_buf
  have hlt : rateRD net j Pj < rateRD net j P' := by
    have h1snr : 0 < 1 + snrRD net j Pj := by
      rw [snrRD_def]
      have : 0 ≤ Pj * Complex.normSq (net.h j) / net.N0 :=
        div_nonneg (mul_nonneg hPj0 (le_of_lt hhj)) (le_of_lt hN0)
      linarith
    rw [rateRD_def, rateRD_def]
    refine Real.logb_lt_logb (by norm_num) h1snr ?_
    rw [snrRD_def, snrRD_def]
    gcongr
  linarith

/-- Candidate transmitting relays in conventional HD fallback mode: relays `j` with
$0 \le P_j^{\mathrm{HD},\max}$. -/
noncomputable def hdRdCandidateSet {n : ℕ} (net : RelayNetwork n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ 0 ≤ hdMaxPower net j

@[simp]
theorem mem_hdRdCandidateSet_iff {n : ℕ} (net : RelayNetwork n) (j : Fin n) :
    j ∈ hdRdCandidateSet net ↔ 0 ≤ hdMaxPower net j := by
  classical
  simp [hdRdCandidateSet]

/-- Best S-R single-hop throughput in conventional HD fallback mode (`0` if no relay has
sufficient buffer space). -/
noncomputable def hdBestSrThroughput {n : ℕ} (net : RelayNetwork n) : ℝ := by
  classical
  exact if h : (hdSrCandidateSet net).Nonempty then
    rateSR net
      (Finset.exists_max_image (hdSrCandidateSet net) (fun i ↦ rateSR net i i 0) h).choose
      (Finset.exists_max_image (hdSrCandidateSet net) (fun i ↦ rateSR net i i 0) h).choose 0
  else 0

/-- Best R-D single-hop throughput in conventional HD fallback mode (`0` if no relay has
non-negative buffer/power budget). -/
noncomputable def hdBestRdThroughput {n : ℕ} (net : RelayNetwork n) : ℝ := by
  classical
  exact if h : (hdRdCandidateSet net).Nonempty then
    rateRD net
      (Finset.exists_max_image (hdRdCandidateSet net)
        (fun j ↦ rateRD net j (hdMaxPower net j)) h).choose
      (hdMaxPower net
        (Finset.exists_max_image (hdRdCandidateSet net)
          (fun j ↦ rateRD net j (hdMaxPower net j)) h).choose)
  else 0

/-- Throughput achieved in conventional half-duplex fallback mode (Section III-A, Step 2):
$\max\{\max_{\hat{i}} \mathcal{R}_{\hat{i}}^{SR}(0),
\max_{\hat{j}} \mathcal{R}_{\hat{j}}^{RD}(P_{\hat{j}})\}$. -/
noncomputable def hdModeThroughput {n : ℕ} (net : RelayNetwork n) : ℝ :=
  max (hdBestSrThroughput net) (hdBestRdThroughput net)

theorem hdModeThroughput_ge_sr {n : ℕ} (net : RelayNetwork n) {i j : Fin n}
    (hi : net.Q i + rateSR net i j 0 * net.t ≤ net.Qmax) :
    rateSR net i j 0 ≤ hdModeThroughput net := by
  classical
  have hsr_eq : rateSR net i j 0 = rateSR net i i 0 := by
    simp [rateSR_def, sinrSR_def]
  rw [hsr_eq] at hi ⊢
  have hmem : i ∈ hdSrCandidateSet net := (mem_hdSrCandidateSet_iff net i).mpr hi
  have hne : (hdSrCandidateSet net).Nonempty := ⟨i, hmem⟩
  have hbest : rateSR net i i 0 ≤ hdBestSrThroughput net := by
    rw [hdBestSrThroughput, dite_eq_left hne]
    exact (Finset.exists_max_image (hdSrCandidateSet net)
      (fun k ↦ rateSR net k k 0) hne).choose_spec.2 i hmem
  exact le_trans hbest (le_max_left _ _)

theorem hdModeThroughput_ge_rd {n : ℕ} {net : RelayNetwork n}
    (hN0 : 0 < net.N0) (ht : 0 < net.t) {j : Fin n} (hh : net.h j ≠ 0)
    {Pj : ℝ} (hPj0 : 0 ≤ Pj) (hPj_max : Pj ≤ net.Pmax)
    (hbuf : rateRD net j Pj * net.t ≤ net.Q j) :
    rateRD net j Pj ≤ hdModeThroughput net := by
  classical
  have hhj : 0 < Complex.normSq (net.h j) := Complex.normSq_pos.mpr hh
  have hsnr_nn : 0 ≤ snrRD net j Pj := by
    rw [snrRD_def]; exact div_nonneg (mul_nonneg hPj0 (le_of_lt hhj)) (le_of_lt hN0)
  have h1snr : 0 < 1 + snrRD net j Pj := by linarith
  have hPj_buf : Pj ≤ net.N0 * ((2 : ℝ) ^ (net.Q j / net.t) - 1) / Complex.normSq (net.h j) := by
    rw [rateRD_def, ← le_div_iff₀ ht,
      Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) h1snr, snrRD_def,
      add_comm, ← le_sub_iff_add_le, div_le_iff₀ hN0] at hbuf
    rw [le_div_iff₀ hhj]
    nlinarith
  have hPj_le_hd : Pj ≤ hdMaxPower net j := by
    rw [hdMaxPower_def]; exact le_min hPj_max hPj_buf
  have hmem : j ∈ hdRdCandidateSet net :=
    (mem_hdRdCandidateSet_iff net j).mpr (le_trans hPj0 hPj_le_hd)
  have hne : (hdRdCandidateSet net).Nonempty := ⟨j, hmem⟩
  have hmono : rateRD net j Pj ≤ rateRD net j (hdMaxPower net j) := by
    rw [rateRD_def, rateRD_def]
    refine Real.logb_le_logb_of_le (by norm_num) h1snr ?_
    rw [snrRD_def, snrRD_def]
    gcongr
  have hbest : rateRD net j (hdMaxPower net j) ≤ hdBestRdThroughput net := by
    rw [hdBestRdThroughput, dite_eq_left hne]
    exact (Finset.exists_max_image (hdRdCandidateSet net)
      (fun k ↦ rateRD net k (hdMaxPower net k)) hne).choose_spec.2 j hmem
  exact le_trans (le_trans hmono hbest) (le_max_right _ _)

/-- Achievability of `hdModeThroughput` (Section III-A, Step 2): under non-degeneracy and
$n \ge 1$, `hdModeThroughput net` is nonnegative and is attained by either a buffer-feasible S-R
single-hop rate $\mathcal{R}_{\hat{i}}^{SR}(0)$ or a power- and buffer-feasible R-D single-hop
rate $\mathcal{R}_{\hat{j}}^{RD}(P_{\hat{j}})$. -/
theorem hdModeThroughput_achievable {n : ℕ} {net : RelayNetwork n}
    (hn : 0 < n) (hnd : IsNonDegenerate net) :
    (∃ i : Fin n, net.Q i + rateSR net i i 0 * net.t ≤ net.Qmax ∧
        hdModeThroughput net = rateSR net i i 0) ∨
      (∃ j : Fin n, ∃ Pj : ℝ, 0 ≤ Pj ∧ Pj ≤ net.Pmax ∧ rateRD net j Pj * net.t ≤ net.Q j ∧
        hdModeThroughput net = rateRD net j Pj) := by
  classical
  rcases (isNonDegenerate_iff net).mp hnd with
    ⟨_, hPmax, hN0, ht, _, _, _, _, hh, _, hQ⟩
  have hrd_ne : (hdRdCandidateSet net).Nonempty := by
    refine ⟨⟨0, hn⟩, ?_⟩
    rw [mem_hdRdCandidateSet_iff, hdMaxPower_def]
    refine le_min (le_of_lt hPmax) ?_
    have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (net.Q ⟨0, hn⟩ / net.t) - 1 := by
      rw [sub_nonneg]
      exact Real.one_le_rpow (by norm_num) (div_nonneg (hQ ⟨0, hn⟩).1 (le_of_lt ht))
    exact div_nonneg (mul_nonneg (le_of_lt hN0) hpow) (Complex.normSq_nonneg _)
  have hrd_wit : ∃ j : Fin n, ∃ Pj : ℝ,
      0 ≤ Pj ∧ Pj ≤ net.Pmax ∧ rateRD net j Pj * net.t ≤ net.Q j ∧
      hdBestRdThroughput net = rateRD net j Pj := by
    let j := (Finset.exists_max_image (hdRdCandidateSet net)
      (fun k ↦ rateRD net k (hdMaxPower net k)) hrd_ne).choose
    have hj_mem : j ∈ hdRdCandidateSet net :=
      (Finset.exists_max_image (hdRdCandidateSet net)
        (fun k ↦ rateRD net k (hdMaxPower net k)) hrd_ne).choose_spec.1
    have hj_nn : 0 ≤ hdMaxPower net j := (mem_hdRdCandidateSet_iff net j).mp hj_mem
    have hj_max : hdMaxPower net j ≤ net.Pmax := by
      rw [hdMaxPower_def]; exact min_le_left _ _
    have hj_buf : rateRD net j (hdMaxPower net j) * net.t ≤ net.Q j := by
      have hhj : 0 < Complex.normSq (net.h j) := Complex.normSq_pos.mpr (hh j)
      have hhd_le : hdMaxPower net j ≤
          net.N0 * ((2 : ℝ) ^ (net.Q j / net.t) - 1) / Complex.normSq (net.h j) := by
        rw [hdMaxPower_def]; exact min_le_right _ _
      have hsnr_nn : 0 ≤ snrRD net j (hdMaxPower net j) := by
        rw [snrRD_def]; exact div_nonneg (mul_nonneg hj_nn (le_of_lt hhj)) (le_of_lt hN0)
      rw [rateRD_def, ← le_div_iff₀ ht,
        logb_two_one_add_le_iff_aux hsnr_nn]
      rw [snrRD_def, div_le_iff₀ hN0]
      rw [le_div_iff₀ hhj] at hhd_le
      linarith
    refine ⟨j, hdMaxPower net j, hj_nn, hj_max, hj_buf, ?_⟩
    rw [hdBestRdThroughput, dite_eq_left hrd_ne]
  rcases le_total (hdBestSrThroughput net) (hdBestRdThroughput net) with hsr_le_rd | hrd_le_sr
  · rcases hrd_wit with ⟨j, Pj, h0, hmax, hbuf, heq⟩
    right
    refine ⟨j, Pj, h0, hmax, hbuf, ?_⟩
    rw [hdModeThroughput, max_eq_right hsr_le_rd, heq]
  · by_cases hsr_ne : (hdSrCandidateSet net).Nonempty
    · let i := (Finset.exists_max_image (hdSrCandidateSet net)
        (fun k ↦ rateSR net k k 0) hsr_ne).choose
      have hi_mem : i ∈ hdSrCandidateSet net :=
        (Finset.exists_max_image (hdSrCandidateSet net)
          (fun k ↦ rateSR net k k 0) hsr_ne).choose_spec.1
      left
      refine ⟨i, (mem_hdSrCandidateSet_iff net i).mp hi_mem, ?_⟩
      rw [hdModeThroughput, max_eq_left hrd_le_sr, hdBestSrThroughput, dite_eq_left hsr_ne]
    · rcases hrd_wit with ⟨j, Pj, h0, hmax, hbuf, heq⟩
      have hsr_zero : hdBestSrThroughput net = 0 := by
        rw [hdBestSrThroughput, dite_eq_right hsr_ne]
      have hrd_nn : 0 ≤ hdBestRdThroughput net := by
        rw [heq, rateRD_def]
        have hhj : 0 ≤ Complex.normSq (net.h j) := Complex.normSq_nonneg _
        have hsnr_nn : 0 ≤ snrRD net j Pj := by
          rw [snrRD_def]; exact div_nonneg (mul_nonneg h0 hhj) (le_of_lt hN0)
        exact Real.logb_nonneg (by norm_num) (by linarith)
      have hboth_zero : hdBestSrThroughput net = hdBestRdThroughput net := by linarith
      right
      refine ⟨j, Pj, h0, hmax, hbuf, ?_⟩
      rw [hdModeThroughput, max_eq_right (le_of_eq hboth_zero), heq]
where
  logb_two_one_add_le_iff_aux {x y : ℝ} (_hx : 0 ≤ x) :
      Real.logb 2 (1 + x) ≤ y ↔ x ≤ (2 : ℝ) ^ y - 1 := by
    have h1x : 0 < 1 + x := by linarith
    rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) h1x]
    constructor <;> intro h <;> linarith

/-- Overall throughput achieved by JPASS across both full-duplex-mimicking mode
($\mathfrak{F}_R \neq \emptyset$) and conventional HD fallback mode
($\mathfrak{F}_R = \emptyset$). -/
noncomputable def jpassThroughput {n : ℕ} (net : RelayNetwork n) : ℝ := by
  classical
  exact if hne : (feasiblePairs net).Nonempty then
    jpassFullDuplexThroughput net hne
  else
    hdModeThroughput net

/-- End-to-end JPASS optimality across both operating modes: if any triple `(i, j, Pj)` satisfies
Eq. (1), then `jpassThroughput net` operates in full-duplex mode, is achieved by a feasible
pair/power, and dominates `sumThroughput net i j Pj`. -/
theorem jpassThroughput_optimal {n : ℕ} {net : RelayNetwork n}
    (hnd : IsNonDegenerate net) {i j : Fin n} {Pj : ℝ} (hfeas : IsFeasiblePower net i j Pj) :
    (∃ hne : (feasiblePairs net).Nonempty,
        jpassThroughput net = jpassFullDuplexThroughput net hne ∧
        IsFeasiblePower net (jpassFullDuplexPair net hne).1 (jpassFullDuplexPair net hne).2
          (jpassFullDuplexPower net hne)) ∧
      sumThroughput net i j Pj ≤ jpassThroughput net := by
  classical
  rcases jpassFullDuplex_optimal hnd hfeas with ⟨hne, hfeas_jpass, hle⟩
  have hmode : jpassThroughput net = jpassFullDuplexThroughput net hne := by
    rw [jpassThroughput, dite_eq_left hne]
  exact ⟨⟨hne, hmode, hfeas_jpass⟩, hmode ▸ hle⟩

/-- When no triple `(i, j, Pj)` satisfies Eq. (1), `jpassThroughput` switches to conventional
HD fallback mode (`hdModeThroughput net`). -/
theorem jpassThroughput_eq_hdMode_of_no_feasible {n : ℕ} {net : RelayNetwork n}
    (hnd : IsNonDegenerate net) (hnone : ∀ i j : Fin n, ∀ Pj : ℝ, ¬ IsFeasiblePower net i j Pj) :
    jpassThroughput net = hdModeThroughput net := by
  classical
  have hempty : ¬ (feasiblePairs net).Nonempty := by
    rintro ⟨p, hp⟩
    rcases (mem_feasiblePairs_iff_exists_isFeasiblePower hnd p).mp hp with ⟨Pj, hfeas⟩
    exact hnone p.1 p.2 Pj hfeas
  rw [jpassThroughput, dite_eq_right hempty]

/-- Heuristic link-quality ratio $\frac{|g_i| |h_j|}{|e_{ij}|}$ used by the Ratio Selection
Scheme (RSS, Eq. (5), `document.tex:368`). -/
noncomputable def rssRatio {n : ℕ} (net : RelayNetwork n) (i j : Fin n) : ℝ :=
  ‖net.g i‖ * ‖net.h j‖ / ‖net.e i j‖

theorem rssRatio_def {n : ℕ} (net : RelayNetwork n) (i j : Fin n) :
    rssRatio net i j = ‖net.g i‖ * ‖net.h j‖ / ‖net.e i j‖ := by
  unfold rssRatio; rfl

theorem rssRatio_pos {n : ℕ} {net : RelayNetwork n} (hnd : IsNonDegenerate net)
    {i j : Fin n} (hij : i ≠ j) : 0 < rssRatio net i j := by
  rcases (isNonDegenerate_iff net).mp hnd with ⟨_, _, _, _, _, _, _, hg, hh, he, _⟩
  rw [rssRatio_def]
  exact div_pos (mul_pos (norm_pos_iff.mpr (hg i)) (norm_pos_iff.mpr (hh j)))
    (norm_pos_iff.mpr (he i j hij))

/-- All ordered pairs `(i, j)` of distinct relays ($i \neq j$). -/
def distinctPairs (n : ℕ) : Finset (Fin n × Fin n) := by
  classical
  exact (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2

@[simp]
theorem mem_distinctPairs_iff {n : ℕ} (p : Fin n × Fin n) :
    p ∈ distinctPairs n ↔ p.1 ≠ p.2 := by
  classical
  simp [distinctPairs]

theorem distinctPairs_nonempty {n : ℕ} (hn : 2 ≤ n) : (distinctPairs n).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  rw [mem_distinctPairs_iff]
  simp [Fin.ext_iff]

/-- Unconstrained RSS relay-pair choice
$(\hat{i}, \hat{j}) = \arg\max_{i \neq j} \frac{|g_i||h_j|}{|e_{ij}|}$
(Section III-B, Eq. (5) and Step 3, `document.tex:368, 375`). -/
noncomputable def rssPair {n : ℕ} (net : RelayNetwork n) (hn : 2 ≤ n) : Fin n × Fin n :=
  (Finset.exists_max_image (distinctPairs n) (fun p ↦ rssRatio net p.1 p.2)
    (distinctPairs_nonempty hn)).choose

theorem rssPair_distinct {n : ℕ} (net : RelayNetwork n) (hn : 2 ≤ n) :
    (rssPair net hn).1 ≠ (rssPair net hn).2 :=
  ((mem_distinctPairs_iff _).mp
    (Finset.exists_max_image (distinctPairs n) (fun p ↦ rssRatio net p.1 p.2)
      (distinctPairs_nonempty hn)).choose_spec.1)

theorem rssRatio_le_rssPair {n : ℕ} {net : RelayNetwork n} (hnd : IsNonDegenerate net)
    (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    0 < rssRatio net i j ∧
      rssRatio net i j ≤ rssRatio net (rssPair net hn).1 (rssPair net hn).2 :=
  ⟨rssRatio_pos hnd hij,
    (Finset.exists_max_image (distinctPairs n) (fun p ↦ rssRatio net p.1 p.2)
      (distinctPairs_nonempty hn)).choose_spec.2 (i, j) ((mem_distinctPairs_iff (i, j)).mpr hij)⟩

/-- Sum-throughput achieved by unconstrained RSS in full-duplex mode (evaluating only the two
boundary powers of `rssPair net hn`, Section III-B, Step 4). -/
noncomputable def rssFullDuplexThroughput {n : ℕ} (net : RelayNetwork n) (hn : 2 ≤ n) : ℝ :=
  pairEndpointThroughput net (rssPair net hn)

/-- Overall throughput achieved by unconstrained RSS (Section III-B, Steps 1–4): uses
`rssFullDuplexThroughput net hn` when $\mathfrak{F}_R \neq \emptyset$ and falls back to
conventional HD mode (`hdModeThroughput net`) when $\mathfrak{F}_R = \emptyset$. -/
noncomputable def rssThroughput {n : ℕ} (net : RelayNetwork n) (hn : 2 ≤ n) : ℝ := by
  classical
  exact if (feasiblePairs net).Nonempty then
    rssFullDuplexThroughput net hn
  else
    hdModeThroughput net

/-- Whenever the RSS-selected pair `(iHat, jHat)` belongs to $\mathfrak{F}_R$, RSS produces a
feasible power and achieves throughput at most `jpassThroughput`. -/
theorem rss_le_jpass_of_mem_feasiblePairs {n : ℕ} {net : RelayNetwork n}
    (hnd : IsNonDegenerate net) (hn : 2 ≤ n) (hmem : rssPair net hn ∈ feasiblePairs net) :
    IsFeasiblePower net (rssPair net hn).1 (rssPair net hn).2
        (pairBestPower net (rssPair net hn)) ∧
      rssThroughput net hn ≤ jpassThroughput net := by
  classical
  have hne : (feasiblePairs net).Nonempty := ⟨rssPair net hn, hmem⟩
  refine ⟨isFeasiblePower_pairBestPower hnd hmem, ?_⟩
  rw [rssThroughput, ite_eq_left hne, rssFullDuplexThroughput,
    jpassThroughput, dite_eq_left hne, jpassFullDuplexThroughput_eq]
  exact pairEndpointThroughput_le_jpassFullDuplex net hne hmem

theorem rssThroughput_eq_hdMode_of_no_feasible {n : ℕ} {net : RelayNetwork n}
    (hnd : IsNonDegenerate net) (hn : 2 ≤ n)
    (hnone : ∀ i j : Fin n, ∀ Pj : ℝ, ¬ IsFeasiblePower net i j Pj) :
    rssThroughput net hn = hdModeThroughput net := by
  classical
  have hempty : ¬ (feasiblePairs net).Nonempty := by
    rintro ⟨p, hp⟩
    rcases (mem_feasiblePairs_iff_exists_isFeasiblePower hnd p).mp hp with ⟨Pj, hfeas⟩
    exact hnone p.1 p.2 Pj hfeas
  rw [rssThroughput, ite_eq_right hempty]

/-- Buffer-feasible RSS selection over $\mathfrak{F}_R$:
$(\hat{i}, \hat{j}) = \arg\max_{(i, j) \in \mathfrak{F}_R} \frac{|g_i||h_j|}{|e_{ij}|}$. -/
noncomputable def rssFeasiblePair {n : ℕ} (net : RelayNetwork n)
    (hne : (feasiblePairs net).Nonempty) : Fin n × Fin n :=
  (Finset.exists_max_image (feasiblePairs net) (fun p ↦ rssRatio net p.1 p.2) hne).choose

theorem rssFeasiblePair_mem {n : ℕ} (net : RelayNetwork n)
    (hne : (feasiblePairs net).Nonempty) :
    rssFeasiblePair net hne ∈ feasiblePairs net :=
  (Finset.exists_max_image (feasiblePairs net) (fun p ↦ rssRatio net p.1 p.2) hne).choose_spec.1

theorem rssRatio_le_rssFeasiblePair {n : ℕ} (net : RelayNetwork n)
    (hne : (feasiblePairs net).Nonempty) {p : Fin n × Fin n} (hp : p ∈ feasiblePairs net) :
    rssRatio net p.1 p.2 ≤
      rssRatio net (rssFeasiblePair net hne).1 (rssFeasiblePair net hne).2 :=
  (Finset.exists_max_image (feasiblePairs net) (fun q ↦ rssRatio net q.1 q.2) hne).choose_spec.2
    p hp

/-- Throughput achieved by buffer-feasible RSS over $\mathfrak{F}_R$. -/
noncomputable def rssFeasibleThroughput {n : ℕ} (net : RelayNetwork n)
    (hne : (feasiblePairs net).Nonempty) : ℝ :=
  pairEndpointThroughput net (rssFeasiblePair net hne)

/-- Overall throughput of buffer-feasible RSS across both full-duplex ($\mathfrak{F}_R \neq
\emptyset$) and HD fallback ($\mathfrak{F}_R = \emptyset$) modes. -/
noncomputable def rssFeasibleThroughputCombined {n : ℕ} (net : RelayNetwork n) : ℝ := by
  classical
  exact if hne : (feasiblePairs net).Nonempty then
    rssFeasibleThroughput net hne
  else
    hdModeThroughput net

/-- Buffer-feasible RSS unconditionally produces a feasible solution to Eq. (1) whenever
$\mathfrak{F}_R \neq \emptyset$ and satisfies
$\uptau_{\mathrm{RSS-feas}} \le \uptau_{\mathrm{JPASS}}$. -/
theorem rssFeasible_feasible_and_le_jpass {n : ℕ} {net : RelayNetwork n}
    (hnd : IsNonDegenerate net) (hne : (feasiblePairs net).Nonempty) :
    IsFeasiblePower net (rssFeasiblePair net hne).1 (rssFeasiblePair net hne).2
        (pairBestPower net (rssFeasiblePair net hne)) ∧
      rssFeasibleThroughput net hne ≤ jpassFullDuplexThroughput net hne := by
  have hmem := rssFeasiblePair_mem net hne
  refine ⟨isFeasiblePower_pairBestPower hnd hmem, ?_⟩
  rw [rssFeasibleThroughput, jpassFullDuplexThroughput_eq]
  exact pairEndpointThroughput_le_jpassFullDuplex net hne hmem

theorem rssFeasibleThroughputCombined_le_jpassThroughput {n : ℕ} {net : RelayNetwork n} :
    rssFeasibleThroughputCombined net ≤ jpassThroughput net := by
  classical
  by_cases hne : (feasiblePairs net).Nonempty
  · rw [rssFeasibleThroughputCombined, dite_eq_left hne, jpassThroughput, dite_eq_left hne,
      rssFeasibleThroughput, jpassFullDuplexThroughput_eq]
    exact pairEndpointThroughput_le_jpassFullDuplex net hne (rssFeasiblePair_mem net hne)
  · rw [rssFeasibleThroughputCombined, dite_eq_right hne, jpassThroughput, dite_eq_right hne]

/-- Counterexample showing that when $\mathfrak{F}_R \neq \emptyset$, the unconstrained RSS
selection $(\hat{i}, \hat{j}) = \arg\max_{i \neq j} \frac{|g_i||h_j|}{|e_{ij}|}$ in
Section III-B, Step 3 (`document.tex:375`) can select a pair outside $\mathfrak{F}_R$ whose
transmitting relay has an empty buffer ($Q_{\hat{j}} = 0$). -/
theorem exists_rssPair_infeasible_when_feasiblePairs_nonempty :
    ∃ (net : RelayNetwork 3),
      IsNonDegenerate net ∧
      (feasiblePairs net).Nonempty ∧
      rssPair net (by omega) ∉ feasiblePairs net := by
  let net : RelayNetwork 3 := {
    g := ![2, 1, 1]
    h := ![1, 1, 3]
    e := fun i j ↦ if i = j then 1 else (1 / 2 : ℂ)
    Ps := 10
    Pmax := 10
    N0 := 1
    t := 1
    Qmax := 10
    Q := ![5, 5, 0]
    R1 := 1
    R2 := 1
    reciprocal := by
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · simp [hij, Ne.symm hij]
  }
  have hnd : IsNonDegenerate net := by
    rw [isNonDegenerate_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num [net]
    · intro j; fin_cases j <;> norm_num [net]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [net]
    · intro i; fin_cases i <;> norm_num [net]
  have h01 : ((0 : Fin 3), (1 : Fin 3)) ∈ feasiblePairs net := by
    rw [mem_feasiblePairs_iff]
    refine ⟨by decide, by norm_num [net], ?_⟩
    rw [powerMin_def, powerMax_def, phi1_def, phi2_def]
    norm_num [net, Complex.normSq]
  have hrss_not_mem : rssPair net (by omega) ∉ feasiblePairs net := by
    intro hmem
    have hle := (rssRatio_le_rssPair hnd (by omega) (show (0 : Fin 3) ≠ 2 by decide)).2
    have h02_val : rssRatio net 0 2 = 12 := by
      rw [rssRatio_def]; norm_num [net]
    rw [h02_val] at hle
    rcases hp_eq : rssPair net (by omega) with ⟨a, b⟩
    rw [hp_eq] at hmem hle
    have hb_ne2 : b ≠ 2 := by
      intro hb2; subst hb2
      have hfeas := ((mem_feasiblePairs_iff net (a, 2)).mp hmem).2.2
      rw [powerMin_def, powerMax_def, phi1_def, phi2_def] at hfeas
      norm_num [net, Complex.normSq] at hfeas
    fin_cases a <;> fin_cases b <;> simp_all [rssRatio_def, net] <;> norm_num at hle
  exact ⟨net, hnd, ⟨(0, 1), h01⟩, hrss_not_mem⟩

/-- Number of floating-point operations (FLOPs) required by JPASS for `n` relays
(Section III, Table 1, `document.tex:430`): $52 n(n - 1) + 2$. -/
def jpassFlops (n : ℕ) : ℕ :=
  52 * n * (n - 1) + 2

/-- Number of comparisons required by JPASS for `n` relays
(Section III, Table 1, `document.tex:430`): $8 n(n - 1)$. -/
def jpassComparisons (n : ℕ) : ℕ :=
  8 * n * (n - 1)

/-- Number of floating-point operations (FLOPs) required by RSS for `n` relays
(Section III, Table 1, `document.tex:432`): $27 n(n - 1) + 30$. -/
def rssFlops (n : ℕ) : ℕ :=
  27 * n * (n - 1) + 30

/-- Number of comparisons required by RSS for `n` relays
(Section III, Table 1, `document.tex:432`): $7 n(n - 1) + 1$. -/
def rssComparisons (n : ℕ) : ℕ :=
  7 * n * (n - 1) + 1

/-- For every network with $n \ge 2$ relays, RSS requires strictly fewer FLOPs than JPASS
(Section III, Table 1). -/
theorem rssFlops_lt_jpassFlops {n : ℕ} (hn : 2 ≤ n) :
    rssFlops n < jpassFlops n := by
  unfold rssFlops jpassFlops
  have hprod : 2 ≤ n * (n - 1) := by
    have : 1 ≤ n - 1 := by omega
    nlinarith
  nlinarith

/-- For every network with $n \ge 2$ relays, RSS requires strictly fewer comparisons than JPASS
(Section III, Table 1). -/
theorem rssComparisons_lt_jpassComparisons {n : ℕ} (hn : 2 ≤ n) :
    rssComparisons n < jpassComparisons n := by
  unfold rssComparisons jpassComparisons
  have hprod : 2 ≤ n * (n - 1) := by
    have : 1 ≤ n - 1 := by omega
    nlinarith
  nlinarith

/-- Reciprocity symmetry of normalized inter-relay interference gains
$\alpha_2(i, j) = \alpha_2(j, i)$ (Section III Remark, `document.tex:449-455`). -/
theorem alpha2_symm {n : ℕ} (net : RelayNetwork n) (i j : Fin n) :
    alpha2 net i j = alpha2 net j i := by
  rw [alpha2_def, alpha2_def, net.reciprocal i j]

/-- Variance additivity under uncorrelated zero-mean channel estimation error
($\sigma_h^2 = \sigma_{\hat{h}}^2 + \sigma_\eta^2$, Section IV, `document.tex:524-526`):
for square-integrable complex random variables $\hat{h}, \eta$ with
$\mathbb{E}[\mathrm{Re}(\hat{h}\,\overline{\eta})] = 0$,
$\mathbb{E}[|\hat{h} + \eta|^2] = \mathbb{E}[|\hat{h}|^2] + \mathbb{E}[|\eta|^2]$. -/
theorem normSq_add_integral_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (hHat η : Ω → ℂ)
    (hh_int : MeasureTheory.Integrable (fun ω ↦ Complex.normSq (hHat ω)) μ)
    (hη_int : MeasureTheory.Integrable (fun ω ↦ Complex.normSq (η ω)) μ)
    (hcross_int : MeasureTheory.Integrable (fun ω ↦ 2 * (hHat ω * star (η ω)).re) μ)
    (huncorr : ∫ ω, (hHat ω * star (η ω)).re ∂μ = 0) :
    ∫ ω, Complex.normSq (hHat ω + η ω) ∂μ =
      (∫ ω, Complex.normSq (hHat ω) ∂μ) + (∫ ω, Complex.normSq (η ω) ∂μ) := by
  have hpoint : ∀ ω, Complex.normSq (hHat ω + η ω) =
      Complex.normSq (hHat ω) + Complex.normSq (η ω) + 2 * (hHat ω * star (η ω)).re := by
    intro ω
    rw [Complex.normSq_add, Complex.star_def]
  have h1 := MeasureTheory.integral_add (hh_int.add hη_int) hcross_int
  have h2 := MeasureTheory.integral_add hh_int hη_int
  dsimp only [Pi.add_apply] at h1 h2
  simp_rw [hpoint]
  rw [h1, h2, MeasureTheory.integral_const_mul, huncorr]
  ring

/-- Concrete 3-relay benchmark network witnessing joint satisfiability of all non-degeneracy
and full-duplex feasibility conditions. -/
noncomputable def benchmarkNetwork : RelayNetwork 3 where
  g := ![2, 1, 1]
  h := ![1, 2, 1]
  e := fun i j ↦ if i = j then 1 else (1 / 2 : ℂ)
  Ps := 10
  Pmax := 10
  N0 := 1
  t := 1
  Qmax := 10
  Q := ![5, 5, 5]
  R1 := 1
  R2 := 1
  reciprocal := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij]

theorem benchmarkNetwork_isNonDegenerate : IsNonDegenerate benchmarkNetwork := by
  rw [isNonDegenerate_iff]
  unfold benchmarkNetwork
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro j; fin_cases j <;> norm_num
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i <;> norm_num

theorem benchmarkNetwork_feasiblePairs_nonempty :
    (feasiblePairs benchmarkNetwork).Nonempty := by
  refine ⟨(0, 1), ?_⟩
  rw [mem_feasiblePairs_iff]
  refine ⟨by decide, by unfold benchmarkNetwork; norm_num, ?_⟩
  rw [powerMin_def, powerMax_def, phi1_def, phi2_def]
  unfold benchmarkNetwork
  norm_num [Complex.normSq]

end Papers.arxiv_2011_12918
