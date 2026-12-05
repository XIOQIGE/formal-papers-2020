module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salwa Faour, Fabian Kuhn, "Approximate
   Bipartite Vertex Cover in the CONGEST Model", arXiv:2011.10014,
   https://arxiv.org/abs/2011.10014. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10014.ClusteringDetDefs
public import Papers.arxiv_2011_10014.ClusteringDetProto
public import Papers.arxiv_2011_10014.ClusteringDetStep
public import Papers.arxiv_2011_10014.ClusteringGivenCore
public import Papers.arxiv_2011_10014.ClusteringGivenDet
public import Papers.arxiv_2011_10014.DiameterApprox
public import Papers.arxiv_2011_10014.MaximalMatchingDet
public import Papers.arxiv_2011_10014.Model
public import Papers.arxiv_2011_10014.RandomizedMVC

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1.3: Deterministic `(1 + ε)`-Approximate Bipartite Vertex Cover in `CONGEST`

Composes the three deterministic `O(log n)`-bit `CONGEST` subroutines of Faour–Kuhn
(`arXiv:2011.10014`):
1. Deterministic maximal matching on `G` (`detMaximalMatchingProtocol`, Section 3.2),
2. Deterministic `(1 - ε / 4)`-dense, `3`-hop separated, `(O(log n), O(log³ n / ε))`-routable
   clustering with respect to the `{0, 1}` matching edge weights (`clusteringDetProtocol`,
   Lemma 4.3), and
3. Deterministic `(1 + 2(ε/4) + ε/2)`-approximate MVC given the clustering
   (`approxMVCGivenClusteringDetProtocol`, Lemma 4.1)

to prove **Theorem 1.3 (`thm:deterministic`)**: a deterministic `poly(log n / ε)`-round
`O(log n)`-bit `CONGEST` protocol computing a `(1 + ε)`-approximate minimum vertex cover on any
bipartite `n`-node graph `G` for every `ε ∈ (0, 1]`.

## Main definitions

* `Papers.arxiv_2011_10014.detMVCMainProtocol`: 3-stage deterministic `CONGEST` protocol.
* `Papers.arxiv_2011_10014.detMVCMainRounds`: exact round count of `detMVCMainProtocol`.

## Main results

* `Papers.arxiv_2011_10014.detMVCMainRounds_le`: explicit `O((c_id + 4)^5 · log⁷ n / ε³)` round
  upper bound.
* `Papers.arxiv_2011_10014.thm_deterministic`: **Theorem 1.3 (`thm:deterministic`)**.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph SimpleGraph

/-! ### Stage-to-Stage Local Input Bridges -/

private theorem topLocalSubgraphInput_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) :
    (fun u ↦ LocalSubgraphInput.mk (uid u) true (fun p ↦ decide (p < G.degree u))) =
      mkLocalSubgraphInput N uid (⊤ : G.Subgraph) := by
  funext u
  apply LocalSubgraphInput.ext
  · rw [mkLocalSubgraphInput_uid]
  · rw [mkLocalSubgraphInput_inV']; simp
  · funext p
    rw [mkLocalSubgraphInput_edgeInE']
    by_cases hp : p < G.degree u
    · rw [dite_eq_left hp]
      have hadj : (⊤ : G.Subgraph).Adj u ((N.port u).symm ⟨p, hp⟩).1 :=
        ((N.port u).symm ⟨p, hp⟩).2
      simp [hp, hadj]
    · rw [dite_eq_right hp]; simp [hp]

private theorem weightedInput_of_maximalPort_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (uid : V → ℕ) (mport : V → Option ℕ)
    (hmax : IsMaximalPortMatching N (⊤ : G.Subgraph) mport) :
    (fun u ↦ WeightedClusterInput.mk (uid u) (fun p ↦ decide (mport u = some p))) =
      mkWeightedClusterInput N uid (matchingEdgeWeight (matchingOfMaximalPort N mport hmax)) := by
  classical
  let M := matchingOfMaximalPort N mport hmax
  obtain ⟨hM_max, hgi⟩ := matchingOfMaximalPort_spec N uid
    (fun _ ↦ LocalClusteringOutput.mk none (fun _ ↦ [])) mport hmax
  funext u
  apply WeightedClusterInput.ext
  · rw [mkWeightedClusterInput_uid]
  · funext p
    rw [mkWeightedClusterInput_edgeWeight]
    have hmp_u : (mkGivenClusteringInput N uid M
        (fun _ ↦ LocalClusteringOutput.mk none (fun _ ↦ [])) u).matchedPort = mport u :=
      congrArg GivenClusteringInput.matchedPort (congrFun hgi u)
    by_cases hp : p < G.degree u
    · rw [dite_eq_left hp]
      let p_fin : Fin (G.degree u) := ⟨p, hp⟩
      have hadj_iff : M.Adj u ((N.port u).symm p_fin).1 ↔ mport u = some p := by
        rw [mkGivenClusteringInput_matchedPort] at hmp_u
        constructor
        · intro hadj
          have hex : ∃ q : Fin (G.degree u), M.Adj u ((N.port u).symm q).1 := ⟨p_fin, hadj⟩
          rw [dite_eq_left hex] at hmp_u
          have hch := Classical.choose_spec hex
          obtain ⟨w, _, huniq⟩ := hM_max.1 (M.edge_vert hadj)
          have heq_v : ((N.port u).symm (Classical.choose hex)).1 = ((N.port u).symm p_fin).1 :=
            (huniq _ hch).trans (huniq _ hadj).symm
          have heq_q : Classical.choose hex = p_fin :=
            (N.port u).symm.injective (Subtype.ext heq_v)
          rw [← hmp_u, heq_q]
        · intro hmp
          by_cases hex : ∃ q : Fin (G.degree u), M.Adj u ((N.port u).symm q).1
          · rw [dite_eq_left hex] at hmp_u
            have hval : (Classical.choose hex).val = p := Option.some.inj (hmp_u.trans hmp)
            have hq : Classical.choose hex = p_fin := Fin.ext hval
            rw [← hq]; exact Classical.choose_spec hex
          · rw [dite_eq_right hex] at hmp_u
            rw [← hmp_u] at hmp; cases hmp
      have hw_iff : matchingEdgeWeight M s(u, ((N.port u).symm ⟨p, hp⟩).1) = 1 ↔
          mport u = some p := by
        rw [matchingEdgeWeight_eq_ite]
        by_cases hmem : s(u, ((N.port u).symm ⟨p, hp⟩).1) ∈ M.edgeSet
        · rw [ite_eq_left hmem]
          exact ⟨fun _ ↦ hadj_iff.1 (SimpleGraph.Subgraph.mem_edgeSet.1 hmem), fun _ ↦ rfl⟩
        · rw [ite_eq_right hmem]
          have hne : (0 : ℝ) ≠ 1 := zero_ne_one
          have hnot : mport u ≠ some p := fun h ↦
            hmem (SimpleGraph.Subgraph.mem_edgeSet.2 (hadj_iff.2 h))
          exact ⟨fun h ↦ (hne h).elim, fun h ↦ (hnot h).elim⟩
      by_cases hmp : mport u = some p
      · simp only [hmp, decide_true, Bool.true_eq, decide_eq_true_eq]
        exact hw_iff.2 hmp
      · simp only [hmp, decide_false, Bool.false_eq, decide_eq_false_iff_not]
        exact fun h ↦ hmp (hw_iff.1 h)
    · rw [dite_eq_right hp]
      have hnot : mport u ≠ some p := fun h ↦ hp (hmax.1 u p h).1
      simp [hnot]

/-! ### 3-Stage Deterministic Protocol Composition & Round Bound -/

/-- Full 3-stage deterministic `O(log n)`-bit `CONGEST` protocol for **Theorem 1.3**:
1. Compute a maximal matching `M` of `G` via `detMaximalMatchingProtocol`,
2. Compute a `(1 - ε / 4)`-dense, `3`-hop separated, `(c, d)`-routable clustering w.r.t. `M`
   via `clusteringDetProtocol`,
3. Compute a `(1 + ε)`-approximate MVC given `M` and the clustering via
   `approxMVCGivenClusteringDetProtocol`. -/
noncomputable def detMVCMainProtocol (n c_id : ℕ) (ε : ℝ) :=
  let P1 := portComapInput (fun uid : ℕ ↦ (uid, uid))
    (portCarry (portComapInputWithDeg
      (fun d uid ↦ LocalSubgraphInput.mk uid true (fun p ↦ decide (p < d)))
      (detMaximalMatchingProtocol n c_id)))
  let P2 := portComapInput (fun x : ℕ × Option ℕ ↦ (x, x))
    (portCarry (portComapInput
      (fun x : ℕ × Option ℕ ↦ WeightedClusterInput.mk x.1 (fun p ↦ decide (x.2 = some p)))
      (clusteringDetProtocol n c_id (ε / 4))))
  let c_rg := clusteringDetCongestion n c_id
  let d_rg := clusteringDetHeight n c_id (ε / 4)
  let P3 := portComapInput
    (fun x : (ℕ × Option ℕ) × LocalClusteringOutput ↦ GivenClusteringInput.mk x.1.1 x.1.2 x.2)
    (approxMVCGivenClusteringDetProtocol n c_id c_rg d_rg (ε / 2))
  let T1 := detMaximalMatchingRounds n c_id
  let T2 := clusteringDetRounds n c_id (ε / 4)
  portSeq (portSeq P1 T1 P2) (T1 + T2) P3

/-- Exact round count of `detMVCMainProtocol n c_id ε`. -/
noncomputable def detMVCMainRounds (n c_id : ℕ) (ε : ℝ) : ℕ :=
  detMaximalMatchingRounds n c_id +
    clusteringDetRounds n c_id (ε / 4) +
    approxMVCGivenClusteringDetRounds n c_id
      (clusteringDetCongestion n c_id) (clusteringDetHeight n c_id (ε / 4)) (ε / 2)

/-- Explicit `O((c_id + 4)^5 · log⁷ n / ε³)` round-complexity upper bound for
`detMVCMainRounds`. -/
theorem detMVCMainRounds_le (n c_id : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (detMVCMainRounds n c_id ε : ℝ) ≤
      33000000 * ((c_id + 4 : ℕ) : ℝ) ^ 5 * (Nat.clog 2 (n + 2) : ℝ) ^ 7 / ε ^ 3 := by
  set L := Nat.clog 2 (n + 2)
  set C := c_id + 4
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    have hp : n + 2 ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h] at hp; omega
  have hL_R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hC_R : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (by omega : 1 ≤ C)
  have hc1_le_C : ((c_id + 1 : ℕ) : ℝ) ≤ (C : ℝ) := by exact_mod_cast (by omega : c_id + 1 ≤ C)
  have hε4_pos : 0 < ε / 4 := by linarith
  have hε4_le : ε / 4 ≤ 1 := by linarith
  have hε2_pos : 0 < ε / 2 := by linarith
  have hε2_le : ε / 2 ≤ 1 := by linarith
  have hε3_pos : 0 < ε ^ 3 := pow_pos hε0 3
  have hε3_le1 : ε ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hε0) hε1
  have hε2_le1 : ε ^ 2 ≤ 1 := pow_le_one₀ (le_of_lt hε0) hε1
  have h1_le_inv3 : (1 : ℝ) ≤ 1 / ε ^ 3 := by rw [le_div_iff₀ hε3_pos]; linarith
  have hinv1_le_inv3 : 1 / ε ≤ 1 / ε ^ 3 := by
    rw [div_le_div_iff₀ hε0 hε3_pos]; nlinarith
  have hinv2_le_inv3 : 1 / ε ^ 2 ≤ 1 / ε ^ 3 := by
    rw [div_le_div_iff₀ (pow_pos hε0 2) hε3_pos]; nlinarith
  -- Monotonicity of powers of `C ≥ 1` and `L ≥ 1`.
  have hC1_5 : (C : ℝ) ≤ (C : ℝ) ^ 5 := by
    calc (C : ℝ) = (C : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (C : ℝ) ^ 5 := pow_le_pow_right₀ hC_R (by decide)
  have hC2_5 : (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 5 := pow_le_pow_right₀ hC_R (by decide)
  have hC3_5 : (C : ℝ) ^ 3 ≤ (C : ℝ) ^ 5 := pow_le_pow_right₀ hC_R (by decide)
  have hL4_7 : (L : ℝ) ^ 4 ≤ (L : ℝ) ^ 7 := pow_le_pow_right₀ hL_R (by decide)
  have hL5_7 : (L : ℝ) ^ 5 ≤ (L : ℝ) ^ 7 := pow_le_pow_right₀ hL_R (by decide)
  set P_dom : ℝ := (C : ℝ) ^ 5 * (L : ℝ) ^ 7 / ε ^ 3
  have hP_nn : 0 ≤ P_dom := by positivity
  -- Stage 1 bound: `T1 ≤ 14000 * P_dom`.
  have hT1 : (detMaximalMatchingRounds n c_id : ℝ) ≤ 14000 * P_dom := by
    have h1 : (detMaximalMatchingRounds n c_id : ℝ) ≤ 14000 * (C : ℝ) * (L : ℝ) ^ 4 := by
      exact_mod_cast detMaximalMatchingRounds_le n c_id
    have h2 : (C : ℝ) * (L : ℝ) ^ 4 ≤ P_dom := by
      have hm1 : (C : ℝ) * (L : ℝ) ^ 4 ≤ (C : ℝ) ^ 5 * (L : ℝ) ^ 7 :=
        mul_le_mul hC1_5 hL4_7 (by positivity) (by positivity)
      have hm2 : (C : ℝ) ^ 5 * (L : ℝ) ^ 7 ≤ (C : ℝ) ^ 5 * (L : ℝ) ^ 7 * (1 / ε ^ 3) :=
        le_mul_of_one_le_right (by positivity) h1_le_inv3
      have heq : (C : ℝ) ^ 5 * (L : ℝ) ^ 7 * (1 / ε ^ 3) = P_dom := by dsimp only [P_dom]; ring
      linarith
    linarith
  -- Stage 2 bounds: `c_rg`, `d_rg`, and `T2 ≤ 20320 * P_dom`.
  obtain ⟨hc_bd, hd_bd, hT2_raw⟩ := clusteringDet_bounds n c_id hε4_pos hε4_le
  set c_rg := clusteringDetCongestion n c_id
  set d_rg := clusteringDetHeight n c_id (ε / 4)
  have hc_le : (c_rg : ℝ) ≤ 2 * (C : ℝ) * (L : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hc1_le_C (by positivity : (0 : ℝ) ≤ (L : ℝ))
    linarith
  have hd_le : (d_rg : ℝ) ≤ 80 * (C : ℝ) ^ 2 * (L : ℝ) ^ 3 / ε := by
    have hp : ((c_id + 1 : ℕ) : ℝ) ^ 2 ≤ (C : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hc1_le_C 2
    have hm : 20 * ((c_id + 1 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 3 / (ε / 4) ≤
        20 * (C : ℝ) ^ 2 * (L : ℝ) ^ 3 / (ε / 4) := by
      rw [div_le_div_iff_of_pos_right hε4_pos]
      have hL3 : (0 : ℝ) ≤ (L : ℝ) ^ 3 := by positivity
      nlinarith
    have heq : 20 * (C : ℝ) ^ 2 * (L : ℝ) ^ 3 / (ε / 4) =
        80 * (C : ℝ) ^ 2 * (L : ℝ) ^ 3 / ε := by ring
    linarith
  have hT2 : (clusteringDetRounds n c_id (ε / 4) : ℝ) ≤ 20320 * P_dom := by
    have hp : ((c_id + 1 : ℕ) : ℝ) ^ 5 ≤ (C : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hc1_le_C 5
    have hm : 1270 * ((c_id + 1 : ℕ) : ℝ) ^ 5 * (L : ℝ) ^ 7 / (ε / 4) ^ 2 ≤
        1270 * (C : ℝ) ^ 5 * (L : ℝ) ^ 7 / (ε / 4) ^ 2 := by
      rw [div_le_div_iff_of_pos_right (pow_pos hε4_pos 2)]
      have hL7 : (0 : ℝ) ≤ (L : ℝ) ^ 7 := by positivity
      nlinarith
    have heq1 : 1270 * (C : ℝ) ^ 5 * (L : ℝ) ^ 7 / (ε / 4) ^ 2 =
        20320 * ((C : ℝ) ^ 5 * (L : ℝ) ^ 7) * (1 / ε ^ 2) := by ring
    have hm2 : 20320 * ((C : ℝ) ^ 5 * (L : ℝ) ^ 7) * (1 / ε ^ 2) ≤
        20320 * ((C : ℝ) ^ 5 * (L : ℝ) ^ 7) * (1 / ε ^ 3) :=
      mul_le_mul_of_nonneg_left hinv2_le_inv3 (by positivity)
    have heq2 : 20320 * ((C : ℝ) ^ 5 * (L : ℝ) ^ 7) * (1 / ε ^ 3) = 20320 * P_dom := by
      dsimp only [P_dom]; ring
    linarith
  -- Stage 3 bound: `T3 ≤ 32006784 * P_dom`.
  have hc_pos : 0 < c_rg := clusteringDetCongestion_pos n c_id
  have hd_pos : 0 < d_rg := clusteringDetHeight_pos n c_id (ε / 4)
  have hT3_raw := approxMVCGivenClusteringDetRounds_le n c_id c_rg d_rg hc_pos hd_pos hε2_pos hε2_le
  have hT3 : (approxMVCGivenClusteringDetRounds n c_id c_rg d_rg (ε / 2) : ℝ) ≤
      32006784 * P_dom := by
    have h1 : 40 * (d_rg : ℝ) ≤ 3200 * (C : ℝ) ^ 2 * (L : ℝ) ^ 3 / ε := by
      have hm := mul_le_mul_of_nonneg_left hd_le (by norm_num : (0 : ℝ) ≤ 40)
      have heq : 40 * (80 * (C : ℝ) ^ 2 * (L : ℝ) ^ 3 / ε) =
          3200 * (C : ℝ) ^ 2 * (L : ℝ) ^ 3 / ε := by ring
      linarith
    have h2 : 2000024 * (C : ℝ) * (L : ℝ) ^ 4 / (ε / 2) ^ 3 =
        16000192 * (C : ℝ) * (L : ℝ) ^ 4 / ε ^ 3 := by ring
    have hmul : (c_rg : ℝ) * (40 * (d_rg : ℝ) + 2000024 * (C : ℝ) * (L : ℝ) ^ 4 / (ε / 2) ^ 3) ≤
        (2 * (C : ℝ) * (L : ℝ)) * (3200 * (C : ℝ) ^ 2 * (L : ℝ) ^ 3 / ε +
          16000192 * (C : ℝ) * (L : ℝ) ^ 4 / ε ^ 3) :=
      mul_le_mul hc_le (by linarith) (by positivity) (by positivity)
    have hexp : (2 * (C : ℝ) * (L : ℝ)) * (3200 * (C : ℝ) ^ 2 * (L : ℝ) ^ 3 / ε +
          16000192 * (C : ℝ) * (L : ℝ) ^ 4 / ε ^ 3) =
        6400 * ((C : ℝ) ^ 3 * (L : ℝ) ^ 4) * (1 / ε) +
        32000384 * ((C : ℝ) ^ 2 * (L : ℝ) ^ 5) * (1 / ε ^ 3) := by ring
    have hpart1 : ((C : ℝ) ^ 3 * (L : ℝ) ^ 4) * (1 / ε) ≤ P_dom := by
      have hm := mul_le_mul
        (mul_le_mul hC3_5 hL4_7 (by positivity) (by positivity))
        hinv1_le_inv3 (by positivity) (by positivity)
      have heq : (C : ℝ) ^ 5 * (L : ℝ) ^ 7 * (1 / ε ^ 3) = P_dom := by dsimp only [P_dom]; ring
      linarith
    have hpart2 : ((C : ℝ) ^ 2 * (L : ℝ) ^ 5) * (1 / ε ^ 3) ≤ P_dom := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul hC2_5 hL5_7 (by positivity) (by positivity))
        (by positivity : (0 : ℝ) ≤ 1 / ε ^ 3)
      have heq : (C : ℝ) ^ 5 * (L : ℝ) ^ 7 * (1 / ε ^ 3) = P_dom := by dsimp only [P_dom]; ring
      linarith
    linarith
  have hsum_cast : (detMVCMainRounds n c_id ε : ℝ) =
      (detMaximalMatchingRounds n c_id : ℝ) +
      (clusteringDetRounds n c_id (ε / 4) : ℝ) +
      (approxMVCGivenClusteringDetRounds n c_id c_rg d_rg (ε / 2) : ℝ) := by
    dsimp only [detMVCMainRounds, c_rg, d_rg]; push_cast; ring
  have hgoal : 33000000 * ((c_id + 4 : ℕ) : ℝ) ^ 5 * (L : ℝ) ^ 7 / ε ^ 3 =
      33000000 * P_dom := by dsimp only [P_dom, C]; ring
  rw [hsum_cast, hgoal]
  linarith

/-! ### Correctness of `detMVCMainProtocol` and Theorem 1.3 (`thm:deterministic`) -/

private theorem detMVCMain_spec {n c_id : ℕ} {ε : ℝ} (hn : 0 < n) (hε0 : 0 < ε)
    {V : Type*} [Fintype V] (hcard : Fintype.card V = n)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (N : PortNumbering G)
    (uid : V → ℕ) (huid : ValidIDs c_id uid) :
    IsApproxMVC G (1 + ε)
      (Finset.univ.filter fun u ↦
        (detMVCMainProtocol n c_id ε).run N uid (detMVCMainRounds n c_id ε) u = true) := by
  classical
  set c_rg := clusteringDetCongestion n c_id
  set d_rg := clusteringDetHeight n c_id (ε / 4)
  set T1 := detMaximalMatchingRounds n c_id
  set T2 := clusteringDetRounds n c_id (ε / 4)
  set T3 := approxMVCGivenClusteringDetRounds n c_id c_rg d_rg (ε / 2)
  let P1 := portComapInput (fun id : ℕ ↦ (id, id))
    (portCarry (portComapInputWithDeg
      (fun d id ↦ LocalSubgraphInput.mk id true (fun p ↦ decide (p < d)))
      (detMaximalMatchingProtocol n c_id)))
  let P2 := portComapInput (fun x : ℕ × Option ℕ ↦ (x, x))
    (portCarry (portComapInput
      (fun x : ℕ × Option ℕ ↦ WeightedClusterInput.mk x.1 (fun p ↦ decide (x.2 = some p)))
      (clusteringDetProtocol n c_id (ε / 4))))
  let P3 := portComapInput
    (fun x : (ℕ × Option ℕ) × LocalClusteringOutput ↦ GivenClusteringInput.mk x.1.1 x.1.2 x.2)
    (approxMVCGivenClusteringDetProtocol n c_id c_rg d_rg (ε / 2))
  -- Stage 1 output: `(uid u, mport u)` where `mport` is a maximal port matching of `G`.
  let mport : V → Option ℕ :=
    (detMaximalMatchingProtocol n c_id).run N (mkLocalSubgraphInput N uid (⊤ : G.Subgraph)) T1
  have h1_out : P1.run N uid T1 = fun u ↦ (uid u, mport u) := by
    funext u
    dsimp only [P1, mport]
    rw [portComapInput_run, portCarry_run, portComapInputWithDeg_run]
    refine Prod.ext rfl ?_
    dsimp only [Function.comp_apply]
    rw [topLocalSubgraphInput_eq N uid]
  have hmax : IsMaximalPortMatching N (⊤ : G.Subgraph) mport :=
    detMaximalMatching_spec N (le_of_eq hcard) hbip huid.1
      (fun u ↦ by simpa only [← hcard] using huid.2 u) (⊤ : G.Subgraph)
  let M : G.Subgraph := matchingOfMaximalPort N mport hmax
  obtain ⟨hM_max, hgiven_eq⟩ := matchingOfMaximalPort_spec N uid
    (fun _ ↦ LocalClusteringOutput.mk none (fun _ ↦ [])) mport hmax
  -- Stage 2 output: `((uid u, mport u), clOut u)` realizing a `(1 - ε / 4)`-dense clustering.
  let clOut : V → LocalClusteringOutput :=
    (clusteringDetProtocol n c_id (ε / 4)).run N
      (mkWeightedClusterInput N uid (matchingEdgeWeight M)) T2
  have h2_out : P2.run N (fun u ↦ (uid u, mport u)) T2 =
      fun u ↦ ((uid u, mport u), clOut u) := by
    funext u
    dsimp only [P2, clOut]
    rw [portComapInput_run, portCarry_run, portComapInput_run]
    refine Prod.ext rfl ?_
    have hin : ((fun x : ℕ × Option ℕ ↦
        WeightedClusterInput.mk x.1 (fun p ↦ decide (x.2 = some p))) ∘
        fun v ↦ (((fun x : ℕ × Option ℕ ↦ (x, x)) ∘ fun w ↦ (uid w, mport w)) v).2) =
        mkWeightedClusterInput N uid (matchingEdgeWeight M) := by
      funext v
      exact congrFun (weightedInput_of_maximalPort_eq N uid mport hmax) v
    rw [hin]
  have hw01 : ∀ e ∈ G.edgeFinset, matchingEdgeWeight M e = 0 ∨ matchingEdgeWeight M e = 1 :=
    fun e _ ↦ matchingEdgeWeight_zero_or_one M e
  obtain ⟨RC, hdense, hsep, hcid_lt, hreal⟩ :=
    clusteringDetProtocol_spec N hcard hn (by linarith : (0 : ℝ) < ε / 4) huid hw01
  -- Stage 3 output: matches `approxMVCGivenClusteringDetProtocol` on `mkGivenClusteringInput`.
  have h12_out : (portSeq P1 T1 P2).run N uid (T1 + T2) =
      fun u ↦ ((uid u, mport u), clOut u) := by
    funext u; rw [portSeq_run, h1_out]; exact congrFun h2_out u
  have hfull : (detMVCMainProtocol n c_id ε).run N uid (detMVCMainRounds n c_id ε) =
      (approxMVCGivenClusteringDetProtocol n c_id c_rg d_rg (ε / 2)).run N
        (mkGivenClusteringInput N uid M clOut) T3 := by
    funext u
    dsimp only [detMVCMainProtocol, detMVCMainRounds]
    rw [portSeq_run, h12_out, portComapInput_run]
    have hgi := (matchingOfMaximalPort_spec N uid clOut mport hmax).2
    have hin : ((fun x : (ℕ × Option ℕ) × LocalClusteringOutput ↦
        GivenClusteringInput.mk x.1.1 x.1.2 x.2) ∘
        fun v ↦ ((uid v, mport v), clOut v)) =
        mkGivenClusteringInput N uid M clOut := by
      funext v
      exact (congrFun hgi v).symm
    rw [hin]
  have hspec := approxMVCGivenClusteringDet_spec N (by linarith : (0 : ℝ) ≤ ε / 4)
    (by linarith : (0 : ℝ) < ε / 2) hcard hbip huid hM_max RC hdense hsep hcid_lt clOut hreal
  have hratio : (1 : ℝ) + 2 * (ε / 4) + ε / 2 = 1 + ε := by ring
  rw [hratio] at hspec
  simpa only [hfull] using hspec

/-- **Theorem 1.3 (`thm:deterministic`)** (Faour–Kuhn 2020):
For every `ε ∈ (0, 1]`, there is a deterministic `O(log n)`-bit `CONGEST` algorithm that, for any
bipartite `n`-node graph `G`, computes a vertex cover of size at most `(1 + ε) · OPT` in
`poly(log n / ε)` rounds (explicitly `≤ 33000000 · (c_id + 4)^5 · clog₂(n + 2)^7 / ε^3`), where
`OPT` is the size of a minimum vertex cover of `G`. -/
theorem thm_deterministic (n c_id : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (B : ℕ) (S : Type) (P : CongestProtocol B ℕ S Bool) (T : ℕ),
      B ≤ (c_id + 4) * Nat.clog 2 (n + 2) ∧
      (T : ℝ) ≤ 33000000 * ((c_id + 4 : ℕ) : ℝ) ^ 5 * (Nat.clog 2 (n + 2) : ℝ) ^ 7 / ε ^ 3 ∧
      ∀ {V : Type*} [Fintype V] (_hcard : Fintype.card V = n)
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hbip : G.IsBipartite) (N : PortNumbering G)
        (uid : V → ℕ) (_huid : ValidIDs c_id uid),
        IsApproxMVC G (1 + ε)
          (Finset.univ.filter fun u ↦ P.run N uid T u = true) := by
  by_cases hn0 : n = 0
  · let P0 : CongestProtocol 0 ℕ Bool Bool :=
      { init := fun _ _ ↦ false
        send := fun _ _ _ _ ↦ ⟨0, by decide⟩
        recv := fun _ _ s _ ↦ s
        output := fun s ↦ s }
    refine ⟨0, Bool, P0, 0, Nat.zero_le _, by push_cast; positivity, ?_⟩
    intro V _ hcard G _ _ N uid _
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.1 (by omega)
    refine ⟨fun u ↦ hempty.elim u, ?_⟩
    have hc0 : (Finset.univ.filter fun u : V ↦ P0.run N uid 0 u = true).card = 0 :=
      Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun u _ ↦ hempty.elim u)
    rw [hc0]; push_cast; positivity
  · exact ⟨diameterApproxBandwidth n c_id, _, detMVCMainProtocol n c_id ε,
      detMVCMainRounds n c_id ε, le_rfl, detMVCMainRounds_le n c_id hε0 hε1,
      fun hcard G _ hbip N uid huid ↦
        detMVCMain_spec (Nat.pos_of_ne_zero hn0) hε0 hcard G hbip N uid huid⟩

end Papers.arxiv_2011_10014
