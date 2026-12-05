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

public import Papers.arxiv_2011_10014.DiameterApprox
public import Papers.arxiv_2011_10014.MaximalMatchingRand
public import Papers.arxiv_2011_10014.Model
public import Papers.arxiv_2011_10014.PushRelabelRand

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2011_10014.PushRelabel

/-!
# Theorem 3.1: Randomized Diameter-Linear Bipartite MVC Approximation

Wires the 1-bit randomized maximal-matching protocol (`randMaximalMatchingProtocol`) into
`pushRelabelRandProtocol` to establish **Theorem 3.1** (`approxMVC:rand`) of Faour–Kuhn
(`arXiv:2011.10014`).

## Main definitions

* `Papers.arxiv_2011_10014.approxMVCRandK`, `approxMVCRandProtocol`, `approxMVCRandRounds`:
  parameterization, protocol, and round complexity for Theorem 3.1.

## Main results

* `Papers.arxiv_2011_10014.approxMVC_rand`: **Theorem 3.1 (`approxMVC:rand`)**, computing a
  `(1 + ε)`-approximate minimum vertex cover of any subgraph `G'` of a diameter-`D` bipartite
  graph `G` in `O(D + (c + 6) log n / ε^3)` `CONGEST` rounds with failure probability at most
  `((n + 2 : ℝ≥0∞) ^ c)⁻¹` and probability-1 vertex-cover validity.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib Cslib.Distributed.LocalGraph SimpleGraph
open scoped ENNReal

/-- Parameter `k = max 2 (⌈2 / ε⌉ + 1) ≥ 2` giving `1 + 2 / (k - 1) ≤ 1 + ε` for `ε > 0`. -/
noncomputable abbrev approxMVCRandK (ε : ℝ) : ℕ :=
  max 2 (Nat.ceil (2 / ε) + 1)

/-- Randomized `CONGEST` protocol for Theorem 3.1 (`approxMVC:rand`), obtained by plugging
`randMaximalMatchingProtocol` (with exponent `c + 4`) into `pushRelabelRandProtocol`. -/
noncomputable def approxMVCRandProtocol (n c_id c D : ℕ) (ε : ℝ) :=
  let B := diameterApproxBandwidth n c_id
  let k := approxMVCRandK ε
  let T_mm := randMaximalMatchingRounds n (c + 4)
  let MM := RandPortProtocol.comapInput (fun p : LocalSubgraphInput × Bool ↦ p.1)
    (randMaximalMatchingProtocol n B (pr_bandwidth_pos n c_id))
  pushRelabelRandProtocol n c_id D k T_mm (le_max_left 2 _) MM

/-- Exact round count of `approxMVCRandProtocol`. -/
noncomputable abbrev approxMVCRandRounds (n c D : ℕ) (ε : ℝ) : ℕ :=
  let D' := min D n
  let k' := min (approxMVCRandK ε) (n + 2)
  let T_mm := randMaximalMatchingRounds n (c + 4)
  D' + (k' + k' ^ 3) * (1 + T_mm + 1) + ((D' + k' ^ 3) + D' + (D' + (k' - 1)) + D' + 1)

/-- Round-complexity upper bound for `approxMVCRandProtocol`. -/
theorem approxMVCRandRounds_le (n c D : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (approxMVCRandRounds n c D ε : ℝ) ≤ 5 * (D : ℝ) +
      9000 * ((c + 6 : ℕ) : ℝ) * (Nat.clog 2 (n + 2) : ℝ) / ε ^ 3 := by
  let k := approxMVCRandK ε
  let T_mm := randMaximalMatchingRounds n (c + 4)
  let T := approxMVCRandRounds n c D ε
  set D' := min D n
  set k' := min k (n + 2)
  set L := Nat.clog 2 (n + 2)
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    have hpow : n + 2 ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h] at hpow; omega
  have hD'_le : (D' : ℝ) ≤ (D : ℝ) := by exact_mod_cast min_le_left D n
  have hk_eq : k = Nat.ceil (2 / ε) + 1 := by
    have hpos : 1 ≤ Nat.ceil (2 / ε) := Nat.ceil_pos.2 (by positivity)
    exact Nat.max_eq_right (by omega)
  have hk_le : (k : ℝ) ≤ 4 / ε := by
    have hceil : (Nat.ceil (2 / ε) : ℝ) < 2 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (k : ℝ) = (Nat.ceil (2 / ε) : ℝ) + 1 := by rw [hk_eq]; push_cast; rfl
    have h2 : (2 : ℝ) ≤ 2 / ε := by rw [le_div_iff₀ hε0]; linarith
    have h4 : 2 / ε + 2 ≤ 4 / ε := by rw [show 4 / ε = 2 / ε + 2 / ε by ring]; linarith
    linarith
  have hk'_le : (k' : ℝ) ≤ 4 / ε :=
    ((Nat.cast_le (α := ℝ)).2 (min_le_left k (n + 2))).trans hk_le
  have hk'_nn : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
  have hε_pow : ε ^ 2 ≤ 1 := by nlinarith
  have hinv_le : 1 / ε ≤ 1 / ε ^ 3 := by
    rw [div_le_div_iff₀ hε0 (pow_pos hε0 3)]; nlinarith
  have hk'_cub : (k' : ℝ) ^ 3 ≤ 64 / ε ^ 3 := by
    calc (k' : ℝ) ^ 3 ≤ (4 / ε) ^ 3 := pow_le_pow_left₀ hk'_nn hk'_le 3
      _ = 64 / ε ^ 3 := by ring
  have hk'_le_cub : (k' : ℝ) ≤ 4 / ε ^ 3 := by
    calc (k' : ℝ) ≤ 4 / ε := hk'_le
      _ = 4 * (1 / ε) := by ring
      _ ≤ 4 * (1 / ε ^ 3) := by linarith
      _ = 4 / ε ^ 3 := by ring
  have hT_eq : (T : ℝ) ≤ 5 * (D' : ℝ) +
      ((k' : ℝ) + (k' : ℝ) ^ 3) * ((T_mm : ℝ) + 2) + (k' : ℝ) ^ 3 + (k' : ℝ) := by
    have hnat : T ≤ 5 * D' + (k' + k' ^ 3) * (T_mm + 2) + k' ^ 3 + k' := by
      change D' + (k' + k' ^ 3) * (1 + T_mm + 1) +
          ((D' + k' ^ 3) + D' + (D' + (k' - 1)) + D' + 1) ≤ _
      have h1 : 1 + T_mm + 1 = T_mm + 2 := by omega
      have hk'_pos : 1 ≤ k' := by
        have : 2 ≤ k := le_max_left 2 _
        dsimp only [k']; omega
      rw [h1]; omega
    exact_mod_cast hnat
  have hTmm_le : (T_mm : ℝ) + 2 ≤ 122 * ((c + 6 : ℕ) : ℝ) * (L : ℝ) := by
    have h1 : T_mm = 120 * (c + 6) * L := rfl
    have hCL : 1 ≤ (c + 6) * L := Nat.mul_pos (by omega) hL1
    have hadd : 120 * (c + 6) * L + 2 * ((c + 6) * L) = 122 * (c + 6) * L := by ring
    have h3 : T_mm + 2 ≤ 122 * (c + 6) * L := by omega
    exact_mod_cast h3
  have h1_le_CL : (1 : ℝ) ≤ ((c + 6 : ℕ) : ℝ) * (L : ℝ) := by
    have : 1 ≤ (c + 6) * L := Nat.mul_pos (by omega) hL1
    exact_mod_cast this
  calc (T : ℝ)
      ≤ 5 * (D' : ℝ) + ((k' : ℝ) + (k' : ℝ) ^ 3) * ((T_mm : ℝ) + 2) +
          (k' : ℝ) ^ 3 + (k' : ℝ) := hT_eq
    _ ≤ 5 * (D : ℝ) + (4 / ε ^ 3 + 64 / ε ^ 3) * (122 * ((c + 6 : ℕ) : ℝ) * (L : ℝ)) +
          64 / ε ^ 3 + 4 / ε ^ 3 := by
        have hmul : ((k' : ℝ) + (k' : ℝ) ^ 3) * ((T_mm : ℝ) + 2) ≤
            (4 / ε ^ 3 + 64 / ε ^ 3) * (122 * ((c + 6 : ℕ) : ℝ) * (L : ℝ)) :=
          mul_le_mul (by linarith) hTmm_le (by positivity) (by positivity)
        linarith
    _ = 5 * (D : ℝ) + 8296 * (((c + 6 : ℕ) : ℝ) * (L : ℝ) / ε ^ 3) + 68 * (1 / ε ^ 3) := by
        ring
    _ ≤ 5 * (D : ℝ) + 8296 * (((c + 6 : ℕ) : ℝ) * (L : ℝ) / ε ^ 3) +
          68 * (((c + 6 : ℕ) : ℝ) * (L : ℝ) / ε ^ 3) := by
        have : 1 / ε ^ 3 ≤ ((c + 6 : ℕ) : ℝ) * (L : ℝ) / ε ^ 3 := by
          rw [div_le_div_iff_of_pos_right (pow_pos hε0 3)]; exact h1_le_CL
        linarith
    _ ≤ 5 * (D : ℝ) + 9000 * ((c + 6 : ℕ) : ℝ) * (L : ℝ) / ε ^ 3 := by
        have hnn : 0 ≤ ((c + 6 : ℕ) : ℝ) * (L : ℝ) / ε ^ 3 := by positivity
        have hr : 9000 * ((c + 6 : ℕ) : ℝ) * (L : ℝ) / ε ^ 3 =
            9000 * (((c + 6 : ℕ) : ℝ) * (L : ℝ) / ε ^ 3) := by ring
        rw [hr]; linarith

/-- Specification of `approxMVCRandProtocol` on any connected bipartite graph with at most `n`
vertices and injective IDs below `(n + 2) ^ c_id` (used on cluster subgraphs in Lemma 4.1). -/
theorem approxMVC_rand_of_le {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {n c_id c D : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (hcard : Fintype.card V ≤ n) (hconn : G.Connected) (hdiam : G.diam ≤ D)
    (hbip : G.IsBipartite) {uid : V → ℕ} (huid_inj : Function.Injective uid)
    (huid_lt : ∀ u, uid u < (n + 2) ^ c_id) (G' : G.Subgraph) :
    let μ := ProbComp.eval
      ((approxMVCRandProtocol n c_id c D ε).run N (mkLocalSubgraphInput N uid G')
        (approxMVCRandRounds n c D ε))
    (∀ out ∈ μ.support,
      let C : Finset V := Finset.univ.filter fun u ↦ out u = true
      G'.spanningCoe.IsVertexCover (C : Set V) ∧ ∀ u ∈ C, u ∈ G'.verts) ∧
    μ.toOuterMeasure
      {out | ¬ IsApproxMVC G'.spanningCoe (1 + ε)
        (Finset.univ.filter fun u ↦ out u = true)} ≤
      ((n + 2 : ℝ≥0∞) ^ c)⁻¹ := by
  let B := diameterApproxBandwidth n c_id
  let k := approxMVCRandK ε
  let T_mm := randMaximalMatchingRounds n (c + 4)
  let MM := RandPortProtocol.comapInput (fun p : LocalSubgraphInput × Bool ↦ p.1)
    (randMaximalMatchingProtocol n B (pr_bandwidth_pos n c_id))
  have hMM : ∀ (H : G.Subgraph) (side : V → Bool), (∀ u v, H.Adj u v → side u ≠ side v) →
      (ProbComp.eval
        (MM.run N (fun u ↦ (mkLocalSubgraphInput N uid H u, side u)) T_mm)).toOuterMeasure
        {out | ¬ IsMaximalPortMatching N H out} ≤ ((n + 2 : ℝ≥0∞) ^ (c + 4))⁻¹ := by
    intro H _ _
    dsimp only [MM]
    rw [RandPortProtocol.comapInput_run]
    exact (randMaximalMatching_spec N (pr_bandwidth_pos n c_id) hcard uid H).2
  have hPR := pushRelabelRand_spec N (le_max_left 2 (Nat.ceil (2 / ε) + 1)) MM
    hcard hconn hdiam hbip huid_inj huid_lt hMM G'
  refine ⟨hPR.1, ?_⟩
  have hratio : 1 + 2 / ((k - 1 : ℕ) : ℝ) ≤ 1 + ε := by
    have hk_eq : k = Nat.ceil (2 / ε) + 1 := by
      have hpos : 1 ≤ Nat.ceil (2 / ε) := Nat.ceil_pos.2 (by positivity)
      exact Nat.max_eq_right (by omega)
    have hk1 : ((k - 1 : ℕ) : ℝ) = (Nat.ceil (2 / ε) : ℝ) := by
      rw [hk_eq]; simp
    rw [hk1]
    have hceil_ge : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil (2 / ε)
    have hceil_pos : (0 : ℝ) < (Nat.ceil (2 / ε) : ℝ) := lt_of_lt_of_le (by positivity) hceil_ge
    have hdiv : 2 / (Nat.ceil (2 / ε) : ℝ) ≤ ε := by
      rw [div_le_iff₀ hceil_pos]
      have := (div_le_iff₀ hε0).1 hceil_ge
      linarith
    linarith
  have hmono_event :
      {out : V → Bool | ¬ IsApproxMVC G'.spanningCoe (1 + ε)
        (Finset.univ.filter fun u ↦ out u = true)} ⊆
      {out : V → Bool | ¬ IsApproxMVC G'.spanningCoe (1 + 2 / ((k - 1 : ℕ) : ℝ))
        (Finset.univ.filter fun u ↦ out u = true)} := by
    intro out hout hsmall
    apply hout
    refine ⟨hsmall.1, hsmall.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
  have hk'_pow4 : min k (n + 2) + (min k (n + 2)) ^ 3 ≤ (n + 2) ^ 4 := by
    set m := min k (n + 2)
    have hm : m ≤ n + 2 := min_le_right k (n + 2)
    have h1 : m ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left hm 3
    have h2 : m ≤ (n + 2) ^ 3 := hm.trans (by
      calc n + 2 = (n + 2) ^ 1 := (pow_one _).symm
        _ ≤ (n + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide))
    have h3 : (n + 2) ^ 4 = (n + 2) * (n + 2) ^ 3 := by ring
    have h4 : 2 * (n + 2) ^ 3 ≤ (n + 2) * (n + 2) ^ 3 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  refine (MeasureTheory.OuterMeasure.mono _ hmono_event).trans (hPR.2.trans ?_)
  have h4_cast : ((min k (n + 2) + (min k (n + 2)) ^ 3 : ℕ) : ℝ≥0∞) ≤
      ((n + 2 : ℝ≥0∞) ^ 4) := by exact_mod_cast hk'_pow4
  calc ((min k (n + 2) + (min k (n + 2)) ^ 3 : ℕ) : ℝ≥0∞) * ((n + 2 : ℝ≥0∞) ^ (c + 4))⁻¹
      ≤ ((n + 2 : ℝ≥0∞) ^ 4) * ((n + 2 : ℝ≥0∞) ^ (c + 4))⁻¹ :=
        mul_le_mul_of_nonneg_right h4_cast zero_le
    _ = ((n + 2 : ℝ≥0∞) ^ 4) * (((n + 2 : ℝ≥0∞) ^ c)⁻¹ * ((n + 2 : ℝ≥0∞) ^ 4)⁻¹) := by
        rw [pow_add, ENNReal.mul_inv (Or.inl (pow_ne_zero c (by positivity)))
          (Or.inl (ENNReal.pow_ne_top
            (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.ofNat_ne_top⟩)))]
    _ = ((n + 2 : ℝ≥0∞) ^ c)⁻¹ * (((n + 2 : ℝ≥0∞) ^ 4) * ((n + 2 : ℝ≥0∞) ^ 4)⁻¹) := by ring
    _ = ((n + 2 : ℝ≥0∞) ^ c)⁻¹ := by
        rw [ENNReal.mul_inv_cancel (pow_ne_zero 4 (by positivity))
          (ENNReal.pow_ne_top
            (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.ofNat_ne_top⟩)),
          mul_one]

/-- **Theorem 3.1 (`approxMVC:rand`)** (Faour–Kuhn 2020):
Let `G = (V, E)` be a connected `n`-node bipartite graph of diameter at most `D`, and let
`G' = (V', E')` be any subgraph of `G`. For any `ε ∈ (0, 1]` and any confidence parameter `c : ℕ`,
there exists a randomized `O(log n)`-bit `CONGEST` protocol running in
`O(D + (c + 6) · log n / ε^3)` rounds (explicitly `≤ 5 * D + 9000 * (c + 6) * clog₂(n+2) / ε^3`)
that ALWAYS outputs a valid vertex cover of `G'` contained in `G'.verts` (probability-1 validity),
and achieves a `(1 + ε)`-approximate minimum vertex cover of `G'` with failure probability at most
`((n + 2) ^ c)⁻¹`. -/
theorem approxMVC_rand (n c_id c D : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (B : ℕ) (S R : Type) (_ : Finite R)
      (P : RandCongestProtocol B LocalSubgraphInput S R Bool) (T : ℕ),
      B ≤ (c_id + 4) * Nat.clog 2 (n + 2) ∧
      (T : ℝ) ≤ 5 * (D : ℝ) +
        9000 * ((c + 6 : ℕ) : ℝ) * (Nat.clog 2 (n + 2) : ℝ) / ε ^ 3 ∧
      ∀ {V : Type} [Fintype V] (_hcard : Fintype.card V = n)
        (G : SimpleGraph V) [G.LocallyFinite] (N : PortNumbering G)
        (_hconn : G.Connected) (_hdiam : G.diam ≤ D) (_hbip : G.IsBipartite)
        (uid : V → ℕ) (_huid : ValidIDs c_id uid) (G' : G.Subgraph),
        let μ := ProbComp.eval (P.run N (mkLocalSubgraphInput N uid G') T)
        (∀ out ∈ μ.support,
          let C : Finset V := Finset.univ.filter fun u ↦ out u = true
          G'.spanningCoe.IsVertexCover (C : Set V) ∧ ∀ u ∈ C, u ∈ G'.verts) ∧
        μ.toOuterMeasure
          {out | ¬ IsApproxMVC G'.spanningCoe (1 + ε)
            (Finset.univ.filter fun u ↦ out u = true)} ≤
          ((n + 2 : ℝ≥0∞) ^ c)⁻¹ :=
  ⟨diameterApproxBandwidth n c_id, _, _, inferInstance, approxMVCRandProtocol n c_id c D ε,
    approxMVCRandRounds n c D ε, le_rfl, approxMVCRandRounds_le n c D hε0 hε1,
    fun hcard _ _ N hconn hdiam hbip uid huid G' ↦
      approxMVC_rand_of_le N hε0 (le_of_eq hcard) hconn hdiam hbip huid.1
        (fun u ↦ by simpa only [← hcard] using huid.2 u) G'⟩

end Papers.arxiv_2011_10014
