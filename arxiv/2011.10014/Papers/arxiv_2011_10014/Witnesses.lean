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

public import Papers.arxiv_2011_10014.ApproxMVCRand
public import Papers.arxiv_2011_10014.ClusteringDetDefs
public import Papers.arxiv_2011_10014.ClusteringDetProto
public import Papers.arxiv_2011_10014.ClusteringGiven
public import Papers.arxiv_2011_10014.ClusteringGivenCore
public import Papers.arxiv_2011_10014.ClusteringGivenDet
public import Papers.arxiv_2011_10014.ClusteringRand
public import Papers.arxiv_2011_10014.DeterministicMVC
public import Papers.arxiv_2011_10014.DiameterApprox
public import Papers.arxiv_2011_10014.ExactMVC
public import Papers.arxiv_2011_10014.MaximalMatchingDet
public import Papers.arxiv_2011_10014.Model
public import Papers.arxiv_2011_10014.PathCounting
public import Papers.arxiv_2011_10014.PathCovering
public import Papers.arxiv_2011_10014.RandomizedMVC

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Concrete Non-Degenerate Joint Non-Vacuity Witnesses

Verifies joint satisfiability of all hypotheses and custom structures across all 12 compiled
claims of Salwa Faour and Fabian Kuhn, *Approximate Bipartite Vertex Cover in the CONGEST Model*
(`arXiv:2011.10014`), on genuine non-degenerate finite bipartite graphs:
* the 4-cycle `C_4` (`cycle4` on `Fin 4`, `4` vertices, `4` edges, `optMVC = 2`, diameter `2`)
  together with its proper `P_4` subgraph (`path4Sub`) and non-optimal `1/2`-approximate matching
  `{{1, 2}}` (exhibiting a length-3 augmenting path `0—1—2—3`), and
* the 6-vertex path `P_6` (`path6` on `Fin 6`, `6` vertices, `5` edges, `optMVC = 3`) equipped
  with its maximal matching `{{0, 1}, {2, 3}, {4, 5}}` and a genuine 2-cluster `3`-hop separated,
  `(1 - 1/3)`-dense, `(1, 1)`-routable clustering (`{0, 1}` and `{4, 5}`).

## Main definitions

* `Papers.arxiv_2011_10014.cycle4`: the 4-cycle `C_4` on `Fin 4`.
* `Papers.arxiv_2011_10014.path6`: the 6-vertex path `P_6` on `Fin 6`.
* `Papers.arxiv_2011_10014.path6RoutableClustering`: concrete 2-cluster `3`-hop separated
  `(1, 1)`-routable clustering on `P_6`.

## Main results

* `Papers.arxiv_2011_10014.cycle4_optMVC_eq_two`: `optMVC cycle4 = 2`.
* `Papers.arxiv_2011_10014.witness_thm_exact`, `witness_thm_randomized`,
  `witness_thm_deterministic`, `witness_lemma_diameter1`, `witness_approxMVC_rand`,
  `witness_approxMVC_det`, `witness_path_lemmas`, `witness_approxMVC_givenclustering`,
  `witness_clustering_lemmas`: unconditional joint non-vacuity instantiations of all 12 compiled
  claims.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib Cslib.Distributed.LocalGraph SimpleGraph
open scoped ENNReal

/-! ### Non-Degenerate Bipartite Graph 1: 4-Cycle `C_4` on `Fin 4` -/

/-- The 4-cycle `C_4` (`0—1—2—3—0`) on `Fin 4`: `4` vertices, `4` edges, bipartite, connected,
diameter `2`, `optMVC = 2`. -/
@[expose] def cycle4 : SimpleGraph (Fin 4) where
  Adj u v := (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun u h ↦ by omega⟩

instance instDecidableRelCycle4Adj : DecidableRel cycle4.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val))

private theorem cycle4_isBipartite : cycle4.IsBipartite := by
  refine ⟨{ toFun := fun u ↦ ⟨u.val % 2, Nat.mod_lt _ (by decide)⟩, map_rel' := ?_ }⟩
  intro u v huv heq
  have hv := congrArg Fin.val heq
  dsimp only at hv
  rcases huv with h | h <;> omega

private theorem cycle4_connected : cycle4.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : cycle4.Adj 0 1 := by decide
  have h12 : cycle4.Adj 1 2 := by decide
  have h23 : cycle4.Adj 2 3 := by decide
  have hr : ∀ w : Fin 4, cycle4.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  exact (hr u).symm.trans (hr v)

private theorem cycle4_diam_le : cycle4.diam ≤ 2 := by
  rw [SimpleGraph.diam]
  refine ENat.toNat_le_of_le_natCast (SimpleGraph.ediam_le_iff.2 fun u v ↦ ?_)
  have h01 : cycle4.Adj 0 1 := by decide
  have h12 : cycle4.Adj 1 2 := by decide
  have h23 : cycle4.Adj 2 3 := by decide
  have h30 : cycle4.Adj 3 0 := by decide
  fin_cases u <;> fin_cases v
  · simp
  · exact (edist_eq_one_iff_adj.2 h01).le.trans (by decide)
  · exact edist_le (Walk.cons h01 (Walk.cons h12 Walk.nil))
  · exact (edist_eq_one_iff_adj.2 h30.symm).le.trans (by decide)
  · exact (edist_eq_one_iff_adj.2 h01.symm).le.trans (by decide)
  · simp
  · exact (edist_eq_one_iff_adj.2 h12).le.trans (by decide)
  · exact edist_le (Walk.cons h12 (Walk.cons h23 Walk.nil))
  · exact edist_le (Walk.cons h12.symm (Walk.cons h01.symm Walk.nil))
  · exact (edist_eq_one_iff_adj.2 h12.symm).le.trans (by decide)
  · simp
  · exact (edist_eq_one_iff_adj.2 h23).le.trans (by decide)
  · exact (edist_eq_one_iff_adj.2 h30).le.trans (by decide)
  · exact edist_le (Walk.cons h23.symm (Walk.cons h12.symm Walk.nil))
  · exact (edist_eq_one_iff_adj.2 h23.symm).le.trans (by decide)
  · simp

/-- Canonical port numbering on `cycle4`. -/
noncomputable def cycle4PortNumbering : PortNumbering cycle4 where
  port u := Fintype.equivFinOfCardEq (SimpleGraph.card_neighborSet_eq_degree cycle4 u)

private theorem cycle4_validIDs : ValidIDs 1 (fun u : Fin 4 ↦ u.val) :=
  ⟨fun _ _ h ↦ Fin.ext h, fun u ↦ by
    have hu := u.isLt
    simp only [Fintype.card_fin]
    omega⟩

/-- Perfect matching `{{0, 1}, {2, 3}}` on `cycle4`. -/
def cycle4PerfectMatching : (⊤ : cycle4.Subgraph).spanningCoe.Subgraph where
  verts := Set.univ
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  adj_sub := by
    intro u v h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact show cycle4.Adj _ _ by decide
  edge_vert := fun _ ↦ trivial
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩

private theorem cycle4PerfectMatching_spec :
    cycle4PerfectMatching.IsMatching ∧
    HasNoShortAugmentingPath cycle4PerfectMatching 1 := by
  refine ⟨?_, ?_⟩
  · intro u _
    fin_cases u
    · exact ⟨1, Or.inl ⟨rfl, rfl⟩, fun w hw ↦ by fin_cases w <;> simp_all [cycle4PerfectMatching]⟩
    · exact ⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩), fun w hw ↦ by
        fin_cases w <;> simp_all [cycle4PerfectMatching]⟩
    · exact ⟨3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun w hw ↦ by
        fin_cases w <;> simp_all [cycle4PerfectMatching]⟩
    · exact ⟨2, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), fun w hw ↦ by
        fin_cases w <;> simp_all [cycle4PerfectMatching]⟩
  · intro u v p hp
    exact (hp.start_notMem trivial).elim

/-- The minimum vertex cover size of `C_4` is `2` (non-degenerate). -/
theorem cycle4_optMVC_eq_two : optMVC cycle4 = 2 := by
  have hle : optMVC cycle4 ≤ 2 := by
    have hvc : cycle4.IsVertexCover (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all [cycle4]
    exact (optMVC_le_card_of_isVertexCover hvc).trans (by decide)
  have hge : 2 ≤ optMVC cycle4 := by
    obtain ⟨C, hC, hCcard⟩ := exists_isVertexCover_card_eq_optMVC cycle4
    rw [← hCcard]
    have h01 : (0 : Fin 4) ∈ C ∨ (1 : Fin 4) ∈ C := hC (by decide : cycle4.Adj 0 1)
    have h23 : (2 : Fin 4) ∈ C ∨ (3 : Fin 4) ∈ C := hC (by decide : cycle4.Adj 2 3)
    rcases h01 with h0 | h1 <;> rcases h23 with h2 | h3
    · exact (by decide : ({0, 2} : Finset (Fin 4)).card = 2) ▸
        Finset.card_le_card (Finset.insert_subset h0 (Finset.singleton_subset_iff.2 h2))
    · exact (by decide : ({0, 3} : Finset (Fin 4)).card = 2) ▸
        Finset.card_le_card (Finset.insert_subset h0 (Finset.singleton_subset_iff.2 h3))
    · exact (by decide : ({1, 2} : Finset (Fin 4)).card = 2) ▸
        Finset.card_le_card (Finset.insert_subset h1 (Finset.singleton_subset_iff.2 h2))
    · exact (by decide : ({1, 3} : Finset (Fin 4)).card = 2) ▸
        Finset.card_le_card (Finset.insert_subset h1 (Finset.singleton_subset_iff.2 h3))
  omega

/-- Proper path subgraph `P_4 = 0—1—2—3` inside `C_4`. -/
def path4Sub : cycle4.Subgraph where
  verts := Set.univ
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  adj_sub := by
    intro u v h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide
  edge_vert := fun _ ↦ trivial
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp⟩

/-- Non-optimal `1/2`-approximate port matching `{{1, 2}}` on `path4Sub`. -/
noncomputable def path4MatchedPort (u : Fin 4) : Option ℕ :=
  if u = 1 then some (cycle4PortNumbering.port 1 ⟨2, by decide⟩).val
  else if u = 2 then some (cycle4PortNumbering.port 2 ⟨1, by decide⟩).val
  else none

private theorem port_symm_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {u v : V} (huv : G.Adj u v) :
    let p := N.port u ⟨v, huv⟩
    (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩).val =
      (N.port v ⟨u, huv.symm⟩).val := by
  intro p
  have hw : (N.port u).symm p = ⟨v, huv⟩ := Equiv.symm_apply_apply _ _
  cases hw' : (N.port u).symm p with
  | mk w hwu =>
    have hweq : w = v := congrArg Subtype.val (hw'.symm.trans hw)
    subst hweq
    rfl

/-- Validity of `path4MatchedPort` as a port matching of `path4Sub`. -/
theorem path4MatchedPort_valid :
    IsValidPortMatching cycle4PortNumbering path4Sub path4MatchedPort := by
  intro u p hp
  dsimp only [path4MatchedPort] at hp
  by_cases hu1 : u = 1
  · subst hu1
    rw [ite_eq_left rfl] at hp
    rcases Option.some.inj hp with rfl
    refine ⟨(cycle4PortNumbering.port 1 ⟨2, by decide⟩).isLt, ?_, ?_⟩
    · simp only [Fin.eta, Equiv.symm_apply_apply]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · simp only [Fin.eta]
      rw [port_symm_eq cycle4PortNumbering (by decide : cycle4.Adj 1 2)]
      simp only [Equiv.symm_apply_apply, path4MatchedPort, show (2 : Fin 4) ≠ 1 by decide,
        ↓reduceIte]
  · rw [ite_eq_right hu1] at hp
    by_cases hu2 : u = 2
    · subst hu2
      rw [ite_eq_left rfl] at hp
      rcases Option.some.inj hp with rfl
      refine ⟨(cycle4PortNumbering.port 2 ⟨1, by decide⟩).isLt, ?_, ?_⟩
      · simp only [Fin.eta, Equiv.symm_apply_apply]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · simp only [Fin.eta]
        rw [port_symm_eq cycle4PortNumbering (by decide : cycle4.Adj 2 1)]
        simp only [Equiv.symm_apply_apply, path4MatchedPort, ↓reduceIte]
    · rw [ite_eq_right hu2] at hp; cases hp

private theorem path4MatchedPort_spec :
    let side : Fin 4 → Bool := fun u ↦ decide (u.val % 2 = 0)
    (∀ u v, path4Sub.Adj u v → side u ≠ side v) ∧
    (∀ w : Fin 4, (by classical exact (Finset.univ.filter fun u ↦ path4Sub.Adj w u).card) ≤ 2) ∧
    IsApproxMatching path4Sub.spanningCoe (1 - (1 / 2 : ℝ))
      (portMatchingSubgraph cycle4PortNumbering path4Sub path4MatchedPort path4MatchedPort_valid) ∧
    HasNoShorterAugPath path4Sub side
      (portMatchingSubgraph cycle4PortNumbering path4Sub path4MatchedPort
        path4MatchedPort_valid) 3 := by
  classical
  let side : Fin 4 → Bool := fun u ↦ decide (u.val % 2 = 0)
  let M := portMatchingSubgraph cycle4PortNumbering path4Sub path4MatchedPort path4MatchedPort_valid
  have hbip : ∀ u v, path4Sub.Adj u v → side u ≠ side v := by
    intro u v h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide
  have hΔ : ∀ w : Fin 4, (Finset.univ.filter fun u ↦ path4Sub.Adj w u).card ≤ 2 := by
    intro w
    fin_cases w
    · have hsub : (Finset.univ.filter fun u : Fin 4 ↦ path4Sub.Adj 0 u) ⊆ {1} := by
        intro u hu; have h := (Finset.mem_filter.1 hu).2
        fin_cases u <;> simp_all [path4Sub]
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : (Finset.univ.filter fun u : Fin 4 ↦ path4Sub.Adj 1 u) ⊆ {0, 2} := by
        intro u hu; have h := (Finset.mem_filter.1 hu).2
        fin_cases u <;> simp_all [path4Sub]
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : (Finset.univ.filter fun u : Fin 4 ↦ path4Sub.Adj 2 u) ⊆ {1, 3} := by
        intro u hu; have h := (Finset.mem_filter.1 hu).2
        fin_cases u <;> simp_all [path4Sub]
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : (Finset.univ.filter fun u : Fin 4 ↦ path4Sub.Adj 3 u) ⊆ {2} := by
        intro u hu; have h := (Finset.mem_filter.1 hu).2
        fin_cases u <;> simp_all [path4Sub]
      exact (Finset.card_le_card hsub).trans (by decide)
  have hM_match : M.IsMatching :=
    portMatchingSubgraph_isMatching cycle4PortNumbering path4MatchedPort_valid
  have hM_12 : M.Adj 1 2 := by
    refine ⟨(cycle4PortNumbering.port 1 ⟨2, by decide⟩).val, ?_,
      (cycle4PortNumbering.port 1 ⟨2, by decide⟩).isLt, ?_⟩
    · simp [path4MatchedPort]
    · simp
  have hmn_le : path4Sub.spanningCoe.matchingNum.toNat ≤ 2 := by
    have hbip_p4 : path4Sub.spanningCoe.IsBipartite :=
      ⟨{ toFun := fun u ↦ ⟨u.val % 2, Nat.mod_lt _ (by decide)⟩, map_rel' := by
           intro u v huv; have h := hbip u v huv
           fin_cases u <;> fin_cases v <;> simp_all [side] }⟩
    rw [matchingNum_toNat_eq_optMVC_of_isBipartite hbip_p4]
    exact (optMVC_mono path4Sub.spanningCoe_le).trans cycle4_optMVC_eq_two.le
  have happrox : IsApproxMatching path4Sub.spanningCoe (1 - (1 / 2 : ℝ)) M := by
    refine ⟨hM_match, ?_⟩
    dsimp only
    let _ := SimpleGraph.instFintypeEdgeSet M
    have hM_edge : s((1 : Fin 4), (2 : Fin 4)) ∈ M.edgeFinset :=
      M.mem_edgeFinset.2 (SimpleGraph.Subgraph.mem_edgeSet.2 hM_12)
    have hcard1 : 1 ≤ M.edgeFinset.card := Finset.card_pos.2 ⟨_, hM_edge⟩
    have hcR : (1 : ℝ) ≤ (M.edgeFinset.card : ℝ) := by exact_mod_cast hcard1
    have hmR : (path4Sub.spanningCoe.matchingNum.toNat : ℝ) ≤ 2 := by exact_mod_cast hmn_le
    linarith
  have hno : HasNoShorterAugPath path4Sub side M 3 := by
    intro d' hd' hodd' ⟨p, hp⟩
    have hd1 : d' = 1 := by omega
    subst hd1
    have h12_v1 : (1 : Fin 4) ∈ M.verts := M.edge_vert hM_12
    have h12_v2 : (2 : Fin 4) ∈ M.verts := M.edge_vert hM_12.symm
    have h0_un : p 0 ∉ M.verts := hp.2.2.2.1
    have h1_un : p ⟨1, by decide⟩ ∉ M.verts := hp.2.2.2.2.2.1
    have hadj : path4Sub.Adj (p 0) (p ⟨1, by decide⟩) := hp.2.1 ⟨0, by decide⟩
    rcases hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact h1_un (h1 ▸ h12_v1)
    · exact h0_un (h0 ▸ h12_v1)
    · exact h0_un (h0 ▸ h12_v1)
    · exact h0_un (h0 ▸ h12_v2)
    · exact h0_un (h0 ▸ h12_v2)
    · exact h1_un (h1 ▸ h12_v2)
  exact ⟨hbip, hΔ, happrox, hno⟩

/-! ### Non-Degenerate Bipartite Graph 2: 6-Vertex Path `P_6` with 2-Cluster `3`-Hop Clustering -/

/-- The 6-vertex path `P_6` (`0—1—2—3—4—5`) on `Fin 6`: `6` vertices, `5` edges, bipartite,
`optMVC = 3`. -/
@[expose] def path6 : SimpleGraph (Fin 6) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun u h ↦ by omega⟩

instance instDecidableRelPath6Adj : DecidableRel path6.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.val + 1 = v.val ∨ v.val + 1 = u.val))

private theorem path6_isBipartite : path6.IsBipartite := by
  refine ⟨{ toFun := fun u ↦ ⟨u.val % 2, Nat.mod_lt _ (by decide)⟩, map_rel' := ?_ }⟩
  intro u v huv heq
  have hv := congrArg Fin.val heq
  dsimp only at hv
  rcases huv with h | h <;> omega

/-- Canonical port numbering on `path6`. -/
noncomputable def path6PortNumbering : PortNumbering path6 where
  port u := Fintype.equivFinOfCardEq (SimpleGraph.card_neighborSet_eq_degree path6 u)

private theorem path6_validIDs : ValidIDs 1 (fun u : Fin 6 ↦ u.val) :=
  ⟨fun _ _ h ↦ Fin.ext h, fun u ↦ by
    have hu := u.isLt
    simp only [Fintype.card_fin]
    omega⟩

/-- Perfect (hence maximal) matching `{{0, 1}, {2, 3}, {4, 5}}` on `path6`. -/
def path6Matching : path6.Subgraph where
  verts := Set.univ
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)
  adj_sub := by
    intro u v h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide
  edge_vert := fun _ ↦ trivial
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp⟩

private theorem path6Matching_maximal : IsMaximalMatching path6 path6Matching := by
  refine ⟨fun u _ ↦ ?_, fun _ _ _ ↦ Or.inl trivial⟩
  fin_cases u
  · exact ⟨1, by simp [path6Matching], fun w hw ↦ by fin_cases w <;> simp_all [path6Matching]⟩
  · exact ⟨0, by simp [path6Matching], fun w hw ↦ by fin_cases w <;> simp_all [path6Matching]⟩
  · exact ⟨3, by simp [path6Matching], fun w hw ↦ by fin_cases w <;> simp_all [path6Matching]⟩
  · exact ⟨2, by simp [path6Matching], fun w hw ↦ by fin_cases w <;> simp_all [path6Matching]⟩
  · exact ⟨5, by simp [path6Matching], fun w hw ↦ by fin_cases w <;> simp_all [path6Matching]⟩
  · exact ⟨4, by simp [path6Matching], fun w hw ↦ by fin_cases w <;> simp_all [path6Matching]⟩

private def path6Tree0 : RoutingTree path6 where
  nodes := {0, 1}
  root := 0
  parent u := if u = 1 then some 0 else none
  depth u := if u = 1 then 1 else 0
  root_mem _ := by decide
  parent_root := rfl
  depth_root := rfl
  parent_spec v hv hne := by
    fin_cases v
    · exact (hne rfl).elim
    · exact ⟨0, by decide, rfl, by decide, rfl⟩
    · simp at hv
    · simp at hv
    · simp at hv
    · simp at hv

private def path6Tree5 : RoutingTree path6 where
  nodes := {4, 5}
  root := 5
  parent u := if u = 4 then some 5 else none
  depth u := if u = 4 then 1 else 0
  root_mem _ := by decide
  parent_root := rfl
  depth_root := rfl
  parent_spec v hv hne := by
    fin_cases v
    · simp at hv
    · simp at hv
    · simp at hv
    · simp at hv
    · exact ⟨5, by decide, rfl, by decide, rfl⟩
    · exact (hne rfl).elim

private def path6EmptyTree : RoutingTree path6 where
  nodes := ∅
  root := 0
  parent _ := none
  depth _ := 0
  root_mem h := by simp at h
  parent_root := rfl
  depth_root := rfl
  parent_spec _ hv _ := by simp at hv

/-- Non-trivial 2-cluster `3`-hop separated `(1, 1)`-routable clustering on `P_6`:
cluster `0` = `{0, 1}` and cluster `5` = `{4, 5}`, with vertices `2, 3` unclustered. -/
def path6RoutableClustering : RoutableClustering path6 1 1 where
  cluster u := if u.val ≤ 1 then some 0 else if 4 ≤ u.val then some 5 else none
  clusterIds := {0, 5}
  tree cid := if cid = 0 then path6Tree0 else if cid = 5 then path6Tree5 else path6EmptyTree
  mem_clusterIds v cid hv := by fin_cases v <;> simp_all
  subset_tree v cid hv := by
    fin_cases v
    · rcases Option.some.inj hv with rfl; decide
    · rcases Option.some.inj hv with rfl; decide
    · cases hv
    · cases hv
    · rcases Option.some.inj hv with rfl; decide
    · rcases Option.some.inj hv with rfl; decide
  height_le cid hcid v hv := by
    rcases Finset.mem_insert.1 hcid with rfl | h5
    · simp only [↓reduceIte] at hv ⊢; fin_cases v <;> simp_all [path6Tree0]
    · rcases Finset.mem_singleton.1 h5 with rfl
      simp only [show (5 : ℕ) ≠ 0 by decide, ↓reduceIte] at hv ⊢
      fin_cases v <;> simp_all [path6Tree5]
  congestion_le e _ := by
    classical
    induction e using Sym2.ind with
    | _ u v =>
      have hdisj : ¬(path6Tree0.usesEdge s(u, v) ∧ path6Tree5.usesEdge s(u, v)) := by
        rintro ⟨⟨a, b, hab, ha0, _, _⟩, ⟨c, d, hcd, hc5, hd5, _⟩⟩
        have ha_le : a.val ≤ 1 := by
          simp only [path6Tree0, Finset.mem_insert, Finset.mem_singleton] at ha0
          rcases ha0 with rfl | rfl <;> decide
        have hc_ge : 4 ≤ c.val := by
          simp only [path6Tree5, Finset.mem_insert, Finset.mem_singleton] at hc5
          rcases hc5 with rfl | rfl <;> decide
        have hd_ge : 4 ≤ d.val := by
          simp only [path6Tree5, Finset.mem_insert, Finset.mem_singleton] at hd5
          rcases hd5 with rfl | rfl <;> decide
        have ha_mem : a ∈ s(c, d) := (hab.symm.trans hcd) ▸ Sym2.mem_mk_left a b
        rcases Sym2.mem_iff.1 ha_mem with rfl | rfl <;> omega
      have hcard : (({0, 5} : Finset ℕ).filter fun cid ↦
          (if cid = 0 then path6Tree0 else if cid = 5 then path6Tree5 else path6EmptyTree).usesEdge
            s(u, v)).card ≤ 1 := by
        by_cases h0 : path6Tree0.usesEdge s(u, v)
        · have h5 : ¬path6Tree5.usesEdge s(u, v) := fun h ↦ hdisj ⟨h0, h⟩
          have hsub : (({0, 5} : Finset ℕ).filter fun cid ↦
              (if cid = 0 then path6Tree0 else if cid = 5 then path6Tree5
                else path6EmptyTree).usesEdge s(u, v)) ⊆ {0} := by
            intro cid hcid
            rcases Finset.mem_filter.1 hcid with ⟨hm, hu⟩
            rcases Finset.mem_insert.1 hm with rfl | hm5
            · exact Finset.mem_singleton_self 0
            · rcases Finset.mem_singleton.1 hm5 with rfl
              simp only [show (5 : ℕ) ≠ 0 by decide, ↓reduceIte] at hu
              exact (h5 hu).elim
          exact (Finset.card_le_card hsub).trans (by decide)
        · have hsub : (({0, 5} : Finset ℕ).filter fun cid ↦
              (if cid = 0 then path6Tree0 else if cid = 5 then path6Tree5
                else path6EmptyTree).usesEdge s(u, v)) ⊆ {5} := by
            intro cid hcid
            rcases Finset.mem_filter.1 hcid with ⟨hm, hu⟩
            rcases Finset.mem_insert.1 hm with rfl | hm5
            · simp only [↓reduceIte] at hu; exact (h0 hu).elim
            · rcases Finset.mem_singleton.1 hm5 with rfl
              exact Finset.mem_singleton_self 5
          exact (Finset.card_le_card hsub).trans (by decide)
      exact hcard

private theorem path6_reachable (u v : Fin 6) : path6.Reachable u v := by
  have h01 : path6.Adj 0 1 := by decide
  have h12 : path6.Adj 1 2 := by decide
  have h23 : path6.Adj 2 3 := by decide
  have h34 : path6.Adj 3 4 := by decide
  have h45 : path6.Adj 4 5 := by decide
  have hr : ∀ w : Fin 6, path6.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
    · exact (((h01.reachable.trans h12.reachable).trans h23.reachable).trans
        h34.reachable).trans h45.reachable
  exact (hr u).symm.trans (hr v)

private theorem path6_edist_ge_three {u v : Fin 6}
    (hdiff : 3 + u.val ≤ v.val ∨ 3 + v.val ≤ u.val) :
    (3 : ℕ∞) ≤ path6.edist u v := by
  have hr := path6_reachable u v
  rw [← hr.coe_dist_eq_edist]
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hstep : ∀ {a b : Fin 6} (w : path6.Walk a b),
      a.val ≤ b.val + w.length ∧ b.val ≤ a.val + w.length := by
    intro a b w
    induction w with
    | nil => omega
    | @cons x y z hxy _ ih =>
      simp only [Walk.length_cons]
      rcases hxy with h | h <;> omega
  have hlen := hstep p
  exact_mod_cast (show 3 ≤ path6.dist u v by omega)

private theorem path6RoutableClustering_spec :
    IsLambdaDense path6 (matchingEdgeWeight path6Matching) (1 - 1 / 3)
      path6RoutableClustering.cluster ∧
    IsHopSeparated path6 3 path6RoutableClustering.cluster ∧
    (∀ cid ∈ path6RoutableClustering.clusterIds, cid < (6 + 2) ^ 1) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rw [isLambdaDense_iff, totalEdgeWeight_eq_sum, clusteredEdgeWeight_eq_sum]
    have hE : path6.edgeFinset =
        {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5)} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        simp only [path6, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Fin.ext_iff]
        have hu := u.isLt; have hv := v.isLt
        constructor
        · rintro (h | h)
          · match huval : u.val with
            | 0 => exact Or.inl (Or.inl ⟨rfl, by omega⟩)
            | 1 => exact Or.inr (Or.inl (Or.inl ⟨rfl, by omega⟩))
            | 2 => exact Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, by omega⟩)))
            | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, by omega⟩))))
            | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))))
            | _ + 5 => omega
          · match hvval : v.val with
            | 0 => exact Or.inl (Or.inr ⟨by omega, rfl⟩)
            | 1 => exact Or.inr (Or.inl (Or.inr ⟨by omega, rfl⟩))
            | 2 => exact Or.inr (Or.inr (Or.inl (Or.inr ⟨by omega, rfl⟩)))
            | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨by omega, rfl⟩))))
            | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))))
            | _ + 5 => omega
        · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) |
              (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)) <;> omega
    have hF : ∀ dec : DecidablePred (fun e : Sym2 (Fin 6) ↦
        ∀ v ∈ e, (path6RoutableClustering.cluster v).isSome),
        @Finset.filter _ _ dec path6.edgeFinset = {s(0, 1), s(4, 5)} := by
      intro dec
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rw [Finset.mem_filter, hE]
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.mem_iff, forall_eq_or_imp,
          forall_eq, path6RoutableClustering, Sym2.eq_iff]
        constructor
        · rintro ⟨he, hu, hv⟩
          rcases he with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
              (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
          · simp at hv
          · simp at hu
          · simp at hu
          · simp at hu
          · simp at hu
          · simp at hv
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
          · exact ⟨Or.inl (Or.inl ⟨rfl, rfl⟩), by decide, by decide⟩
          · exact ⟨Or.inl (Or.inr ⟨rfl, rfl⟩), by decide, by decide⟩
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), by decide, by decide⟩
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))), by decide, by decide⟩
    have h01 : matchingEdgeWeight path6Matching s((0 : Fin 6), (1 : Fin 6)) = 1 := by
      rw [matchingEdgeWeight_eq_ite]; simp [path6Matching]
    have h12 : matchingEdgeWeight path6Matching s((1 : Fin 6), (2 : Fin 6)) = 0 := by
      rw [matchingEdgeWeight_eq_ite]; simp [path6Matching]
    have h23 : matchingEdgeWeight path6Matching s((2 : Fin 6), (3 : Fin 6)) = 1 := by
      rw [matchingEdgeWeight_eq_ite]; simp [path6Matching]
    have h34 : matchingEdgeWeight path6Matching s((3 : Fin 6), (4 : Fin 6)) = 0 := by
      rw [matchingEdgeWeight_eq_ite]; simp [path6Matching]
    have h45 : matchingEdgeWeight path6Matching s((4 : Fin 6), (5 : Fin 6)) = 1 := by
      rw [matchingEdgeWeight_eq_ite]; simp [path6Matching]
    rw [hF _, hE]
    have hne_01 : s((0 : Fin 6), (1 : Fin 6)) ∉ ({s(1, 2), s(2, 3), s(3, 4), s(4, 5)} :
        Finset (Sym2 (Fin 6))) := by simp
    have hne_12 : s((1 : Fin 6), (2 : Fin 6)) ∉ ({s(2, 3), s(3, 4), s(4, 5)} :
        Finset (Sym2 (Fin 6))) := by simp
    have hne_23 : s((2 : Fin 6), (3 : Fin 6)) ∉ ({s(3, 4), s(4, 5)} :
        Finset (Sym2 (Fin 6))) := by simp
    have hne_34 : s((3 : Fin 6), (4 : Fin 6)) ≠ s((4 : Fin 6), (5 : Fin 6)) := by simp
    have hne_01_45 : s((0 : Fin 6), (1 : Fin 6)) ≠ s((4 : Fin 6), (5 : Fin 6)) := by simp
    rw [Finset.sum_insert hne_01, Finset.sum_insert hne_12, Finset.sum_insert hne_23,
      Finset.sum_pair hne_34, Finset.sum_pair hne_01_45, h01, h12, h23, h34, h45]
    norm_num
  · intro u v c₁ c₂ hu hv hne
    dsimp only [path6RoutableClustering] at hu hv
    by_cases hu1 : u.val ≤ 1
    · rw [ite_eq_left hu1] at hu
      rcases Option.some.inj hu with rfl
      by_cases hv1 : v.val ≤ 1
      · rw [ite_eq_left hv1] at hv
        exact (hne (Option.some.inj hv)).elim
      · rw [ite_eq_right hv1] at hv
        by_cases hv4 : 4 ≤ v.val
        · exact path6_edist_ge_three (Or.inl (by omega))
        · rw [ite_eq_right hv4] at hv; cases hv
    · rw [ite_eq_right hu1] at hu
      by_cases hu4 : 4 ≤ u.val
      · rw [ite_eq_left hu4] at hu
        rcases Option.some.inj hu with rfl
        by_cases hv1 : v.val ≤ 1
        · exact path6_edist_ge_three (Or.inr (by omega))
        · rw [ite_eq_right hv1] at hv
          by_cases hv4 : 4 ≤ v.val
          · rw [ite_eq_left hv4] at hv
            exact (hne (Option.some.inj hv)).elim
          · rw [ite_eq_right hv4] at hv; cases hv
      · rw [ite_eq_right hu4] at hu; cases hu
  · intro cid hcid
    rcases Finset.mem_insert.1 hcid with rfl | h5
    · decide
    · rcases Finset.mem_singleton.1 h5 with rfl; decide

/-- Local clustering output realizing `path6RoutableClustering` on `path6PortNumbering`. -/
noncomputable def path6ClOut (u : Fin 6) : LocalClusteringOutput := by
  classical
  exact
    { cluster := path6RoutableClustering.cluster u
      treeEdgeCids := fun p ↦
        if hp : p < path6.degree u then
          let v := ((path6PortNumbering.port u).symm ⟨p, hp⟩).1
          if (path6RoutableClustering.tree 0).usesEdge s(u, v) then [0]
          else if (path6RoutableClustering.tree 5).usesEdge s(u, v) then [5]
          else []
        else [] }

private theorem path6ClOut_realizes :
    RealizesRoutableClustering path6PortNumbering path6RoutableClustering path6ClOut := by
  classical
  refine ⟨fun _ ↦ rfl, fun u p ↦ ?_⟩
  dsimp only [path6ClOut]
  rw [dite_eq_left p.isLt]
  set v := ((path6PortNumbering.port u).symm p).1
  by_cases h0 : (path6RoutableClustering.tree 0).usesEdge s(u, v)
  · rw [ite_eq_left h0]
    refine ⟨by simp, by decide, fun cid ↦ ?_⟩
    simp only [List.mem_singleton, path6RoutableClustering, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨Or.inl rfl, h0⟩
    · rintro ⟨rfl | rfl, hu⟩
      · rfl
      · exfalso
        have hdisj : ¬(path6Tree0.usesEdge s(u, v) ∧ path6Tree5.usesEdge s(u, v)) := by
          rintro ⟨⟨a, b, hab, ha0, _, _⟩, ⟨c, d, hcd, hc5, hd5, _⟩⟩
          have ha_le : a.val ≤ 1 := by
            simp only [path6Tree0, Finset.mem_insert, Finset.mem_singleton] at ha0
            rcases ha0 with rfl | rfl <;> decide
          have hc_ge : 4 ≤ c.val := by
            simp only [path6Tree5, Finset.mem_insert, Finset.mem_singleton] at hc5
            rcases hc5 with rfl | rfl <;> decide
          have hd_ge : 4 ≤ d.val := by
            simp only [path6Tree5, Finset.mem_insert, Finset.mem_singleton] at hd5
            rcases hd5 with rfl | rfl <;> decide
          have ha_mem : a ∈ s(c, d) := (hab.symm.trans hcd) ▸ Sym2.mem_mk_left a b
          rcases Sym2.mem_iff.1 ha_mem with rfl | rfl <;> omega
        exact hdisj ⟨h0, by simpa only [show (5 : ℕ) ≠ 0 by decide, ↓reduceIte] using hu⟩
  · rw [ite_eq_right h0]
    by_cases h5 : (path6RoutableClustering.tree 5).usesEdge s(u, v)
    · rw [ite_eq_left h5]
      refine ⟨by simp, by decide, fun cid ↦ ?_⟩
      simp only [List.mem_singleton, path6RoutableClustering, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨Or.inr rfl, h5⟩
      · rintro ⟨rfl | rfl, hu⟩
        · exact (h0 hu).elim
        · rfl
    · rw [ite_eq_right h5]
      refine ⟨by simp, by decide, fun cid ↦ ?_⟩
      simp only [List.not_mem_nil, false_iff, not_and, path6RoutableClustering, Finset.mem_insert,
        Finset.mem_singleton]
      rintro (rfl | rfl) hu
      · exact h0 hu
      · exact h5 hu

/-! ### Joint Non-Vacuity Instantiations of All 12 Compiled Claims -/

/-- Joint non-vacuity witness for **Theorem 1.1 (`thm_exact`)** on `C_4` (`optMVC = 2`). -/
theorem witness_thm_exact :
    ∃ (B : ℕ) (S : Type) (P : CongestProtocol B ℕ S Bool) (T : ℕ),
      B ≤ 5 * Nat.clog 2 6 ∧
      T ≤ 288 * (2 * Nat.clog 2 4 + 1) ∧
      let C : Finset (Fin 4) := Finset.univ.filter fun u ↦
        P.run cycle4PortNumbering (fun u ↦ u.val) T u = true
      cycle4.IsVertexCover (C : Set (Fin 4)) ∧ C.card = 2 := by
  obtain ⟨B, S, P, hB, hspec⟩ := thm_exact 4 1
  obtain ⟨T, hT, hrun⟩ := hspec (Fintype.card_fin 4) cycle4 cycle4_isBipartite
    cycle4PortNumbering (fun u ↦ u.val) cycle4_validIDs
  rw [cycle4_optMVC_eq_two] at hT hrun
  exact ⟨B, S, P, T, hB, hT, hrun T le_rfl⟩

/-- Joint non-vacuity witness for **Theorem 1.2 (`thm_randomized`)** on `C_4` with `ε = 1/2`. -/
theorem witness_thm_randomized :
    ∃ (B : ℕ) (S R : Type) (_ : Finite R) (P : RandCongestProtocol B ℕ S R Bool) (T : ℕ),
      let μ := ProbComp.eval (P.run cycle4PortNumbering (fun u ↦ u.val) T)
      (∀ out ∈ μ.support,
        cycle4.IsVertexCover ((Finset.univ.filter fun u ↦ out u = true : Finset (Fin 4)) :
          Set (Fin 4))) ∧
      (∑' out : Fin 4 → Bool, (μ out).toReal *
        ((Finset.univ.filter fun u ↦ out u = true : Finset (Fin 4)).card : ℝ)) ≤ 3 := by
  obtain ⟨B, S, R, hFin, P, T, _, _, hspec⟩ :=
    thm_randomized 4 1 (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hvc, hexp⟩ := hspec (Fintype.card_fin 4) cycle4 cycle4_isBipartite
    cycle4PortNumbering (fun u ↦ u.val) cycle4_validIDs
  rw [cycle4_optMVC_eq_two] at hexp
  push_cast at hexp
  exact ⟨B, S, R, hFin, P, T, hvc, by linarith⟩

/-- Joint non-vacuity witness for **Theorem 1.3 (`thm_deterministic`)** on `C_4` with `ε = 1/2`. -/
theorem witness_thm_deterministic :
    ∃ (B : ℕ) (S : Type) (P : CongestProtocol B ℕ S Bool) (T : ℕ),
      IsApproxMVC cycle4 (3 / 2)
        (Finset.univ.filter fun u ↦ P.run cycle4PortNumbering (fun u ↦ u.val) T u = true) := by
  obtain ⟨B, S, P, T, _, _, hspec⟩ := thm_deterministic 4 1 (1 / 2) (by norm_num) (by norm_num)
  have h := hspec (Fintype.card_fin 4) cycle4 cycle4_isBipartite
    cycle4PortNumbering (fun u ↦ u.val) cycle4_validIDs
  exact ⟨B, S, P, T, by norm_num at h ⊢; exact h⟩

/-- Joint non-vacuity witness for **Lemma 3.1 (`lemma_diameter1`)** on `C_4` (`D = 2, k = 1`). -/
theorem witness_lemma_diameter1 :
    ∃ (B : ℕ) (S : Type) (P : CongestProtocol B LocalMatchingInput S Bool) (T : ℕ),
      T ≤ 9 ∧
      let M_G := cycle4PerfectMatching.map
        (SimpleGraph.Hom.ofLE (⊤ : cycle4.Subgraph).spanningCoe_le)
      let x := mkLocalMatchingInput cycle4PortNumbering (fun u ↦ u.val) ⊤ M_G
      IsApproxMVC (⊤ : cycle4.Subgraph).spanningCoe 2
        (Finset.univ.filter fun u ↦ P.run cycle4PortNumbering x T u = true) := by
  obtain ⟨B, S, P, T, _, hT, hspec⟩ := lemma_diameter1 4 1 2 1 le_rfl
  obtain ⟨hM, hno⟩ := cycle4PerfectMatching_spec
  have h := hspec (Fintype.card_fin 4) cycle4 cycle4_connected cycle4_diam_le cycle4_isBipartite
    cycle4PortNumbering (fun u ↦ u.val) cycle4_validIDs ⊤ cycle4PerfectMatching hM hno
  exact ⟨B, S, P, T, hT,
    by simpa only [show (1 : ℝ) + 1 / ((1 : ℕ) : ℝ) = 2 by norm_num] using h.1⟩

/-- Joint non-vacuity witness for **Theorem 3.1 (`approxMVC_rand`)** on `C_4` and `P_4`. -/
theorem witness_approxMVC_rand :
    ∃ (B : ℕ) (S R : Type) (_ : Finite R)
      (P : RandCongestProtocol B LocalSubgraphInput S R Bool) (T : ℕ),
      let μ := ProbComp.eval
        (P.run cycle4PortNumbering
          (mkLocalSubgraphInput cycle4PortNumbering (fun u : Fin 4 ↦ u.val) path4Sub) T)
      μ.toOuterMeasure
        {out | ¬ IsApproxMVC path4Sub.spanningCoe (3 / 2)
          (Finset.univ.filter fun u ↦ out u = true)} ≤ ((6 : ℝ≥0∞) ^ 1)⁻¹ := by
  obtain ⟨B, S, R, hFin, P, T, _, _, hspec⟩ :=
    approxMVC_rand 4 1 1 2 (1 / 2) (by norm_num) (by norm_num)
  have h := hspec (Fintype.card_fin 4) cycle4 cycle4PortNumbering cycle4_connected cycle4_diam_le
    cycle4_isBipartite (fun u ↦ u.val) cycle4_validIDs path4Sub
  refine ⟨B, S, R, hFin, P, T, ?_⟩
  simpa only [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
    show (((4 : ℕ) : ℝ≥0∞) + 2) = 6 by norm_num] using h.2

/-- Joint non-vacuity witness for **Theorem 3.2 (`approxMVC_det`)** on `C_4` and `P_4`. -/
theorem witness_approxMVC_det :
    ∃ (B : ℕ) (S : Type) (P : CongestProtocol B LocalSubgraphInput S Bool) (T : ℕ),
      IsApproxMVC path4Sub.spanningCoe (3 / 2)
        (Finset.univ.filter fun u ↦
          P.run cycle4PortNumbering
            (mkLocalSubgraphInput cycle4PortNumbering (fun u : Fin 4 ↦ u.val) path4Sub) T u =
              true) := by
  obtain ⟨B, S, P, T, _, _, hspec⟩ := approxMVC_det 4 1 2 (1 / 2) (by norm_num) (by norm_num)
  have h := hspec (Fintype.card_fin 4) cycle4 cycle4PortNumbering cycle4_connected cycle4_diam_le
    cycle4_isBipartite (fun u ↦ u.val) cycle4_validIDs path4Sub
  exact ⟨B, S, P, T, by simpa only [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using h.1⟩

/-- Joint non-vacuity witness for **Lemmas 3.2, 3.3, and 3.4** (`lemma_pathcounting`,
`lemma_onephase`, `lemma_S1bound`) on `P_4 ⊆ C_4` with matching `{{1, 2}}` (`d = 3, δ = 1/2`). -/
theorem witness_path_lemmas :
    let side : Fin 4 → Bool := fun u ↦ decide (u.val % 2 = 0)
    let M := portMatchingSubgraph cycle4PortNumbering path4Sub path4MatchedPort
      path4MatchedPort_valid
    (∀ u : Fin 4,
      ((pathCountProtocol 2 3 (Nat.clog 2 (2 + 2)) (Nat.le_pow_clog one_lt_two (2 + 2))).run
        cycle4PortNumbering
        (fun v ↦ { sub := mkLocalSubgraphInput cycle4PortNumbering (fun w ↦ w.val) path4Sub v,
                   side := side v, matchedPort := path4MatchedPort v }) (2 * 3 ^ 2 + 3) u).2 =
        augPathCount path4Sub side M 3 u) ∧
    (∃ S_H : Finset (Fin 4),
      HasNoShorterAugPath (deleteVertsSubgraph path4Sub (S_H : Set (Fin 4))) side
        (deleteVertsMatching path4Sub M (S_H : Set (Fin 4))) (3 + 2)) ∧
    (∃ S_1 : Finset (Fin 4),
      HasNoShortAugmentingPath
        (deleteVertsMatching path4Sub M (S_1 : Set (Fin 4))) (2 * 2 - 1)) := by
  obtain ⟨hbip, hΔ, happrox, hno⟩ := path4MatchedPort_spec
  refine ⟨?_, ?_, ?_⟩
  · exact lemma_pathcounting cycle4PortNumbering (Δ := 2) (d := 3) (by decide)
      (fun u ↦ u.val) path4Sub _ hbip hΔ path4MatchedPort path4MatchedPort_valid hno
  · obtain ⟨S_H, _, _, _, hno5, _, _⟩ := lemma_onephase cycle4PortNumbering (Δ := 2) (d := 3)
      (by decide) (fun u ↦ u.val) path4Sub _ hbip hΔ path4MatchedPort path4MatchedPort_valid
      happrox hno
    exact ⟨S_H, hno5⟩
  · obtain ⟨S_1, _, _, _, hno3, _, _⟩ := lemma_S1bound cycle4PortNumbering (Δ := 2) (k := 2)
      (by decide) (fun u ↦ u.val) path4Sub _ hbip hΔ path4MatchedPort path4MatchedPort_valid happrox
    exact ⟨S_1, hno3⟩

/-- Joint non-vacuity witness for **Lemma 4.1 (`approxMVC_givenclustering_det` &
`approxMVC_givenclustering_rand`)** on `P_6` with its 2-cluster `3`-hop separated clustering. -/
theorem witness_approxMVC_givenclustering :
    (∃ (B : ℕ) (S : Type) (P : CongestProtocol B GivenClusteringInput S Bool) (T : ℕ),
      IsApproxMVC path6 2
        (Finset.univ.filter fun u ↦
          P.run path6PortNumbering
            (mkGivenClusteringInput path6PortNumbering (fun u ↦ u.val) path6Matching path6ClOut)
            T u = true)) ∧
    (∃ (B : ℕ) (S R : Type) (_ : Finite R)
      (P : RandCongestProtocol B GivenClusteringInput S R Bool) (T : ℕ),
      let μ := ProbComp.eval (P.run path6PortNumbering
        (mkGivenClusteringInput path6PortNumbering (fun u ↦ u.val) path6Matching path6ClOut) T)
      μ.toOuterMeasure
        {out | ¬ IsApproxMVC path6 2 (Finset.univ.filter fun u ↦ out u = true)} ≤
        ((8 : ℝ≥0∞) ^ 1)⁻¹) := by
  obtain ⟨hdense, hsep, hcid_lt⟩ := path6RoutableClustering_spec
  constructor
  · obtain ⟨B, S, P, T, _, _, hspec⟩ := approxMVC_givenclustering_det 6 1 1 1
      (by decide) (by decide) (1 / 3) (1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h := hspec (Fintype.card_fin 6) path6 path6PortNumbering path6_isBipartite
      (fun u ↦ u.val) path6_validIDs path6Matching path6Matching_maximal path6RoutableClustering
      hdense hsep hcid_lt path6ClOut path6ClOut_realizes
    exact ⟨B, S, P, T, by simpa only [show (1 : ℝ) + 2 * (1 / 3) + 1 / 3 = 2 by norm_num] using h⟩
  · obtain ⟨B, S, R, hFin, P, T, _, _, hspec⟩ := approxMVC_givenclustering_rand 6 1 1 1 1
      (by decide) (by decide) (1 / 3) (1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h := hspec (Fintype.card_fin 6) path6 path6PortNumbering path6_isBipartite
      (fun u ↦ u.val) path6_validIDs path6Matching path6Matching_maximal path6RoutableClustering
      hdense hsep hcid_lt path6ClOut path6ClOut_realizes
    refine ⟨B, S, R, hFin, P, T, ?_⟩
    simpa only [show (1 : ℝ) + 2 * (1 / 3) + 1 / 3 = 2 by norm_num,
      show (((6 : ℕ) : ℝ≥0∞) + 2) = 8 by norm_num] using h.2

/-- Joint non-vacuity witness for **Lemmas 4.2 & 4.3 (`clustering_rand` & `clustering_det`)**
on `P_6` with `{0, 1}` matching edge weights (`lam = 1/2`). -/
theorem witness_clustering_lemmas :
    (∃ (B : ℕ) (S R : Type) (_ : Finite R)
      (P : RandCongestProtocol B ℕ S R LocalClusteringOutput) (T : ℕ),
      let μ := ProbComp.eval (P.run path6PortNumbering (fun u ↦ u.val) T)
      (1 / 2 : ℝ) * totalEdgeWeight path6 (matchingEdgeWeight path6Matching) ≤
        ∑' out, (μ out).toReal *
          clusteredEdgeWeight path6 (matchingEdgeWeight path6Matching) (fun u ↦ (out u).cluster)) ∧
    (∃ (B c d : ℕ) (S : Type) (P : CongestProtocol B WeightedClusterInput S LocalClusteringOutput)
      (T : ℕ) (RC : RoutableClustering path6 c d),
      IsLambdaDense path6 (matchingEdgeWeight path6Matching) (1 / 2) RC.cluster ∧
      IsHopSeparated path6 3 RC.cluster ∧
      RealizesRoutableClustering path6PortNumbering RC
        (P.run path6PortNumbering
          (mkWeightedClusterInput path6PortNumbering (fun u ↦ u.val)
            (matchingEdgeWeight path6Matching)) T)) := by
  constructor
  · obtain ⟨B, _, S, R, hFin, P, T, _, _, _, _, hspec⟩ :=
      clustering_rand 6 1 (by decide) (1 / 2) (by norm_num) (by norm_num)
    have h := hspec (Fintype.card_fin 6) path6 path6PortNumbering (fun u ↦ u.val) path6_validIDs
      (matchingEdgeWeight path6Matching) (matchingEdgeWeight_nonneg path6Matching)
    refine ⟨B, S, R, hFin, P, T, ?_⟩
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using h.2
  · obtain ⟨B, c, d, S, P, T, _, _, _, _, _, _, hspec⟩ :=
      clustering_det 6 1 (by decide) (1 / 2) (by norm_num) (by norm_num)
    obtain ⟨RC, hdense, hsep, _, hreal⟩ := hspec (Fintype.card_fin 6) path6 path6PortNumbering
      (fun u ↦ u.val) path6_validIDs (matchingEdgeWeight path6Matching)
      (fun e _ ↦ matchingEdgeWeight_zero_or_one path6Matching e)
    refine ⟨B, c, d, S, P, T, RC, ?_, hsep, hreal⟩
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hdense

end Papers.arxiv_2011_10014
