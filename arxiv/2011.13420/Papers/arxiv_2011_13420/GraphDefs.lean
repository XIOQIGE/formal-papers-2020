module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, Alexander Kliesch, Robert
   Koenig, Eugene Tang, "Hybrid quantum-classical algorithms for approximate graph coloring",
   arXiv:2011.13420, https://arxiv.org/abs/2011.13420, DOI:
   https://doi.org/10.22331/q-2022-03-30-678. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Graph Ensembles, Classical MAX-$k$-CUT, and Local Tree Neighborhoods

Classical graph-theoretic definitions and finite probability helpers for `arXiv:2011.13420`
(Bravyi, Kliesch, Koenig, and Tang, *Hybrid quantum-classical algorithms for approximate graph
coloring*):

- MAX-$k$-CUT objective `kCutCost` (`eq:figureofmeritmaxkcut`) and maximum `maxKCut`
  (`\mathrm{MC}_k(G)`), exact value `nd/2` on $d$-regular bipartite graphs, and the
  random-coloring lower bound `(1 - 1/k) * |E(G)|`.
- Finite graph ensembles `RegularGraph` ($\mathcal{G}_{n,d}$) and `BipartiteRegularGraph`
  ($\mathcal{G}^{bi}_{n,d}$).
- $p$-local edge neighborhoods `edgeNeighborhood` ($N_p(e)$), canonical $(p, d)$-regular
  edge-rooted tree `regularEdgeTree` ($T_{p,d}$), non-tree edge count `nonTreeEdgeCount`
  ($n_{T_{p,d}}(G)$), and $T$-typicality `IsTTypical`.
- Uniform finite expectation `uniformExpect` and probability `uniformProb`, with union bound,
  complement rule, and Markov's inequality.
-/

public section

namespace Papers.arxiv_2011_13420

open SimpleGraph
open scoped BigOperators

/-! ### Classical MAX-$k$-CUT -/

section ClassicalMaxKCut

/-- The MAX-$k$-CUT objective `C(x) = ∑_{(i,j) ∈ E} (1 - δ_{x_i, x_j})` for a vertex
$k$-coloring `x : V → ZMod k` (`eq:figureofmeritmaxkcut`, `main.tex:400`). -/
noncomputable def kCutCost {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (x : V → ZMod k) : ℕ := by
  classical
  exact (G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ x u ≠ x v, fun _ _ ↦ propext ne_comm⟩ e).card

/-- `kCutCost` expressed as half the sum over ordered adjacent pairs `(u, v)` with `x u ≠ x v`. -/
theorem two_mul_kCutCost {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (x : V → ZMod k) :
    2 * kCutCost G k x =
      ∑ u : V, ∑ v : V, by classical exact if G.Adj u v ∧ x u ≠ x v then 1 else 0 := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ x u ≠ x v
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
  have hcard : kCutCost G k x = H.edgeFinset.card := by
    unfold kCutCost
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp [H, SimpleGraph.mem_edgeFinset]
  rw [hcard, ← SimpleGraph.sum_degrees_eq_twice_card_edges H]
  congr 1
  ext u
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  simp only [Finset.sum_boole, Nat.cast_id]
  congr 1
  ext v
  simp [H]

/-- `kCutCost` is bounded above by the number of edges of `G`. -/
theorem kCutCost_le_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (x : V → ZMod k) :
    kCutCost G k x ≤ G.edgeFinset.card := by
  classical
  unfold kCutCost
  convert Finset.card_filter_le _ _

/-- `kCutCost` equals the total number of edges when `x` is a proper coloring. -/
theorem kCutCost_eq_card_edgeFinset_of_proper {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (x : V → ZMod k)
    (hx : ∀ u v, G.Adj u v → x u ≠ x v) :
    kCutCost G k x = G.edgeFinset.card := by
  classical
  unfold kCutCost
  have hfilt : (G.edgeFinset.filter fun e ↦
      Sym2.lift ⟨fun u v ↦ x u ≠ x v, fun _ _ ↦ propext ne_comm⟩ e) = G.edgeFinset := by
    rw [Finset.filter_eq_self]
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      exact hx u v (G.mem_edgeFinset.mp he)
  convert congrArg Finset.card hfilt

/-- `kCutCost` expressed as a real sum over `G.edgeFinset`. -/
theorem kCutCost_cast_real {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (x : V → ZMod k) :
    (kCutCost G k x : ℝ) =
      ∑ e ∈ G.edgeFinset,
        by classical exact
          if Sym2.lift ⟨fun u v ↦ x u ≠ x v, fun _ _ ↦ propext ne_comm⟩ e
          then (1 : ℝ) else 0 := by
  classical
  unfold kCutCost
  convert (Finset.sum_boole (s := G.edgeFinset)
    (p := fun e ↦ Sym2.lift ⟨fun u v ↦ x u ≠ x v, fun _ _ ↦ propext ne_comm⟩ e)).symm

/-- `kCutCost` on `Fin n` expressed as a double sum over `i < j`. -/
theorem kCutCost_fin_eq_sum_lt {n k : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ZMod k) :
    kCutCost G k x =
      ∑ i : Fin n, ∑ j : Fin n,
        by classical exact if i < j ∧ G.Adj i j ∧ x i ≠ x j then 1 else 0 := by
  classical
  have h2 := two_mul_kCutCost G k x
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j ∧ x i ≠ x j then 1 else 0) =
        2 * ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j ∧ x i ≠ x j then 1 else 0 := by
    have hlt_gt :
        (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j ∧ x i ≠ x j then 1 else 0) =
          (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j ∧ x i ≠ x j then 1 else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if j < i ∧ G.Adj i j ∧ x i ≠ x j then 1 else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      congr 1; ext i; congr 1; ext j
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hnot : ¬ j < i := not_lt.mpr hlt.le
        simp [hlt, hnot]
      · simp
      · have hnot : ¬ i < j := not_lt.mpr hgt.le
        simp [hgt, hnot]
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n, if j < i ∧ G.Adj i j ∧ x i ≠ x j then 1 else 0) =
          ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j ∧ x i ≠ x j then 1 else 0 := by
      rw [Finset.sum_comm]
      congr 1; ext i; congr 1; ext j
      have hiff : (i < j ∧ G.Adj j i ∧ x j ≠ x i) ↔ (i < j ∧ G.Adj i j ∧ x i ≠ x j) := by
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2.symm, h3.symm⟩
      simp [hiff]
    omega
  omega

/-- The maximum $k$-cut `\mathrm{MC}_k(G) = \max_{x \in \mathbb{Z}_k^n} C(x)` (`main.tex:530`). -/
noncomputable def maxKCut {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  exact if h : NeZero k then
    Finset.univ.sup (fun x : V → ZMod k ↦ kCutCost G k x)
  else 0

/-- Every coloring has cost at most `maxKCut G k`. -/
theorem kCutCost_le_maxKCut {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ} [NeZero k]
    (x : V → ZMod k) :
    kCutCost G k x ≤ maxKCut G k := by
  classical
  unfold maxKCut
  simp only [‹NeZero k›, ↓reduceDIte]
  exact Finset.le_sup (f := fun y : V → ZMod k ↦ kCutCost G k y) (Finset.mem_univ x)

/-- There exists a coloring attaining `maxKCut G k`. -/
theorem exists_kCutCost_eq_maxKCut {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    [NeZero k] :
    ∃ x : V → ZMod k, kCutCost G k x = maxKCut G k := by
  classical
  unfold maxKCut
  simp only [‹NeZero k›, ↓reduceDIte]
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (V → ZMod k))
    Finset.univ_nonempty (fun y ↦ kCutCost G k y)
  exact ⟨x, hx.symm⟩

/-- `maxKCut G k` is at most the number of edges of `G`. -/
theorem maxKCut_le_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    maxKCut G k ≤ G.edgeFinset.card := by
  classical
  unfold maxKCut
  split_ifs with hk
  · refine Finset.sup_le fun x _ ↦ kCutCost_le_card_edgeFinset G k x
  · exact Nat.zero_le _

/-- `maxKCut G k ≤ m` iff every coloring has cost at most `m`. -/
theorem maxKCut_le_iff {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ} [NeZero k]
    {m : ℕ} :
    maxKCut G k ≤ m ↔ ∀ x : V → ZMod k, kCutCost G k x ≤ m := by
  constructor
  · intro h x
    exact (kCutCost_le_maxKCut G x).trans h
  · intro h
    obtain ⟨x, hx⟩ := exists_kCutCost_eq_maxKCut G (k := k)
    rw [← hx]
    exact h x

/-- For any bipartite graph `G` and `k ≥ 2`, `maxKCut G k` equals the total number of edges
(`main.tex:530, 662`). -/
theorem maxKCut_eq_card_edgeFinset_of_isBipartite {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (hbip : G.IsBipartite) :
    maxKCut G k = G.edgeFinset.card := by
  classical
  have : NeZero k := ⟨by omega⟩
  apply le_antisymm (maxKCut_le_card_edgeFinset G k)
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  let x : V → ZMod k := fun v ↦ if v ∈ s then (0 : ZMod k) else (1 : ZMod k)
  have hne : (0 : ZMod k) ≠ (1 : ZMod k) := by
    have : Fact (1 < k) := ⟨by omega⟩
    exact zero_ne_one
  have hproper : ∀ u v, G.Adj u v → x u ≠ x v := by
    intro u v huv
    rcases hst.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hv' : v ∉ s := fun hvs ↦ Set.disjoint_left.mp hst.disjoint hvs hv
      simp [x, hu, hv', hne]
    · have hu' : u ∉ s := fun hus ↦ Set.disjoint_left.mp hst.disjoint hus hu
      simp [x, hu', hv, hne.symm]
  rw [← kCutCost_eq_card_edgeFinset_of_proper G k x hproper]
  exact kCutCost_le_maxKCut G x

/-- For any `d`-regular graph on `Fin n`, `2 * #G.edgeFinset = n * d`. -/
theorem two_mul_card_edgeFinset_of_isRegularOfDegree {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree d) :
    2 * G.edgeFinset.card = n * d := by
  have h := SimpleGraph.sum_degrees_eq_twice_card_edges G
  rw [← h]
  simp [hreg.degree_eq]

/-- For any `d`-regular bipartite graph on `Fin n` and `k ≥ 2`, `maxKCut G k = n * d / 2`
(`main.tex:530, 662`). -/
theorem maxKCut_of_isRegularOfDegree_isBipartite {n d k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hk : 2 ≤ k) (hreg : G.IsRegularOfDegree d) (hbip : G.IsBipartite) :
    (maxKCut G k : ℝ) = (n * d : ℝ) / 2 := by
  rw [maxKCut_eq_card_edgeFinset_of_isBipartite G hk hbip]
  have h := two_mul_card_edgeFinset_of_isRegularOfDegree G hreg
  have hR : (2 : ℝ) * (G.edgeFinset.card : ℝ) = (n : ℝ) * (d : ℝ) := by exact_mod_cast h
  linarith

/-- Averaging over uniformly random $k$-colorings shows `maxKCut G k ≥ (1 - 1/k) * |E(G)|`
(`main.tex:406, 640`). -/
theorem random_coloring_le_maxKCut {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    (1 - 1 / (k : ℝ)) * (G.edgeFinset.card : ℝ) ≤ (maxKCut G k : ℝ) := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hcard_pos : (0 : ℝ) < (Fintype.card (V → ZMod k) : ℝ) := by
    rw [Fintype.card_fun, ZMod.card]
    positivity
  have hsum_le :
      (∑ x : V → ZMod k, (kCutCost G k x : ℝ)) ≤
        (Fintype.card (V → ZMod k) : ℝ) * (maxKCut G k : ℝ) := by
    calc (∑ x : V → ZMod k, (kCutCost G k x : ℝ))
        ≤ ∑ _x : V → ZMod k, (maxKCut G k : ℝ) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          exact_mod_cast kCutCost_le_maxKCut G x
      _ = (Fintype.card (V → ZMod k) : ℝ) * (maxKCut G k : ℝ) := by
          simp
  have hsum_eq :
      (∑ x : V → ZMod k, (kCutCost G k x : ℝ)) =
        (Fintype.card (V → ZMod k) : ℝ) * ((1 - 1 / (k : ℝ)) * (G.edgeFinset.card : ℝ)) := by
    simp_rw [kCutCost_cast_real]
    rw [Finset.sum_comm]
    have hedge : ∀ e ∈ G.edgeFinset,
        (∑ x : V → ZMod k,
          if Sym2.lift ⟨fun u v ↦ x u ≠ x v, fun _ _ ↦ propext ne_comm⟩ e
          then (1 : ℝ) else 0) =
        (Fintype.card (V → ZMod k) : ℝ) * (1 - 1 / (k : ℝ)) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
        simp only [Sym2.lift_mk]
        have hcomp :
            (∑ x : V → ZMod k, if x u ≠ x v then (1 : ℝ) else 0) +
            (∑ x : V → ZMod k, if x u = x v then (1 : ℝ) else 0) =
            (Fintype.card (V → ZMod k) : ℝ) := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ x : V → ZMod k,
              (if x u ≠ x v then (1 : ℝ) else 0) + (if x u = x v then (1 : ℝ) else 0) = 1 := by
            intro x; by_cases h : x u = x v <;> simp [h]
          simp_rw [h1]
          simp
        have heq_cnt :
            (∑ x : V → ZMod k, if x u = x v then (1 : ℝ) else 0) =
            (Fintype.card (V → ZMod k) : ℝ) / (k : ℝ) := by
          have hbij : (Finset.univ.filter fun x : V → ZMod k ↦ x u = x v).card * k =
              Fintype.card (V → ZMod k) := by
            let f : (V → ZMod k) ≃
                { x : V → ZMod k // x u = x v } × ZMod k :=
              { toFun := fun x ↦
                  (⟨Function.update x u (x v), by simp [Function.update_of_ne huv.symm]⟩,
                    x u - x v)
                invFun := fun p ↦ Function.update p.1.1 u (p.1.1 v + p.2)
                left_inv := fun x ↦ by
                  ext w
                  by_cases hwu : w = u
                  · subst hwu; simp [Function.update_of_ne huv.symm]
                  · simp [hwu]
                right_inv := fun ⟨⟨x, hx⟩, c⟩ ↦ by
                  ext w
                  · by_cases hwu : w = u
                    · subst hwu; simp [Function.update_of_ne huv.symm, hx]
                    · simp [hwu]
                  · simp [Function.update_of_ne huv.symm] }
            have hfc := Fintype.card_congr f
            rw [Fintype.card_prod, ZMod.card, Fintype.card_subtype] at hfc
            exact hfc.symm
          rw [Finset.sum_boole]
          have hR : ((Finset.univ.filter fun x : V → ZMod k ↦ x u = x v).card : ℝ) * (k : ℝ) =
              (Fintype.card (V → ZMod k) : ℝ) := by exact_mod_cast hbij
          rw [eq_div_iff hkpos.ne']
          exact hR
        have hcalc : (Fintype.card (V → ZMod k) : ℝ) * (1 - 1 / (k : ℝ)) =
            (Fintype.card (V → ZMod k) : ℝ) - (Fintype.card (V → ZMod k) : ℝ) / (k : ℝ) := by
          ring
        have hne_cnt :
            (∑ x : V → ZMod k, if x u ≠ x v then (1 : ℝ) else 0) =
            (Fintype.card (V → ZMod k) : ℝ) - (Fintype.card (V → ZMod k) : ℝ) / (k : ℝ) := by
          linarith
        convert hne_cnt.trans hcalc.symm using 2
        split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hedge, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum_eq] at hsum_le
  exact le_of_mul_le_mul_left hsum_le hcard_pos

/-- `maxKCut` is preserved by graph isomorphisms. -/
theorem maxKCut_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    maxKCut G k = maxKCut H k := by
  classical
  have hcost : ∀ x : W → ZMod k, kCutCost G k (x ∘ e) = kCutCost H k x := by
    intro x
    have h2G := two_mul_kCutCost G k (x ∘ e)
    have h2H := two_mul_kCutCost H k x
    have hsum : (∑ u : V, ∑ v : V, if G.Adj u v ∧ x (e u) ≠ x (e v) then 1 else 0) =
        ∑ u : W, ∑ v : W, if H.Adj u v ∧ x u ≠ x v then 1 else 0 := by
      refine Fintype.sum_equiv e.toEquiv _ _ fun u ↦ ?_
      refine Fintype.sum_equiv e.toEquiv _ _ fun v ↦ ?_
      simp [e.map_rel_iff]
    have h2eq : 2 * kCutCost G k (x ∘ e) = 2 * kCutCost H k x := by
      rw [h2G, h2H]
      exact hsum
    omega
  unfold maxKCut
  split_ifs with hk
  · apply le_antisymm
    · refine Finset.sup_le fun x _ ↦ ?_
      have hx : x = (x ∘ e.symm) ∘ e := by ext v; simp
      rw [hx, hcost]
      exact Finset.le_sup (Finset.mem_univ (x ∘ e.symm))
    · refine Finset.sup_le fun x _ ↦ ?_
      rw [← hcost x]
      exact Finset.le_sup (Finset.mem_univ (x ∘ e))
  · rfl

end ClassicalMaxKCut

/-! ### Graph Ensembles, $p$-Local Neighborhoods, and Canonical Tree $T_{p,d}$ -/

section GraphEnsembles

/-- Predicate that a simple graph on `Fin n` is $d$-regular, independent of a `DecidableRel`
instance. -/
def IsDRegular {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∀ [DecidableRel G.Adj], G.IsRegularOfDegree d

/-- Equivalence between `IsDRegular G d` and `G.IsRegularOfDegree d`
given `[DecidableRel G.Adj]`. -/
theorem isDRegular_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) :
    IsDRegular G d ↔ G.IsRegularOfDegree d := by
  constructor
  · intro h; exact h
  · intro h inst v
    convert h v

/-- The finite ensemble `\mathcal{G}_{n,d}` of $d$-regular simple graphs on `Fin n`
(`main.tex:552`). -/
abbrev RegularGraph (n d : ℕ) : Type :=
  { G : SimpleGraph (Fin n) // IsDRegular G d }

/-- The finite ensemble `\mathcal{G}^{bi}_{n,d}` of $d$-regular bipartite simple graphs on `Fin n`
(`main.tex:530`). -/
abbrev BipartiteRegularGraph (n d : ℕ) : Type :=
  { G : SimpleGraph (Fin n) // IsDRegular G d ∧ G.IsBipartite }

/-- Vertex set of the $p$-local neighborhood of an edge `{u, v}`:
`{ h | G.edist h u ≤ p ∨ G.edist h v ≤ p }` (`main.tex:550`).
Using `SimpleGraph.edist` avoids disconnected-component junk values of `SimpleGraph.dist`. -/
def edgeNeighborhoodVerts {V : Type*} (G : SimpleGraph V) (p : ℕ) (u v : V) : Set V :=
  { h : V | G.edist h u ≤ (p : ℕ∞) ∨ G.edist h v ≤ (p : ℕ∞) }

/-- The $p$-local neighborhood `N_p(e)` of an edge `e = (u, v)`, defined as the induced
subgraph on `edgeNeighborhoodVerts G p u v` (`main.tex:550`). -/
abbrev edgeNeighborhood {V : Type*} (G : SimpleGraph V) (p : ℕ) (u v : V) :
    SimpleGraph (edgeNeighborhoodVerts G p u v) :=
  G.induce (edgeNeighborhoodVerts G p u v)

/-- Membership characterization of `edgeNeighborhoodVerts`. -/
theorem mem_edgeNeighborhoodVerts_iff {V : Type*} (G : SimpleGraph V) (p : ℕ) (u v h : V) :
    h ∈ edgeNeighborhoodVerts G p u v ↔ G.edist h u ≤ (p : ℕ∞) ∨ G.edist h v ≤ (p : ℕ∞) :=
  Iff.rfl

/-- `edgeNeighborhoodVerts` is symmetric in `u` and `v`. -/
theorem edgeNeighborhoodVerts_comm {V : Type*} (G : SimpleGraph V) (p : ℕ) (u v : V) :
    edgeNeighborhoodVerts G p u v = edgeNeighborhoodVerts G p v u := by
  ext h; exact or_comm

/-- The left endpoint belongs to `edgeNeighborhoodVerts G p u v`. -/
theorem left_mem_edgeNeighborhoodVerts {V : Type*} (G : SimpleGraph V) (p : ℕ) (u v : V) :
    u ∈ edgeNeighborhoodVerts G p u v :=
  Or.inl (by simp [SimpleGraph.edist_self])

/-- The right endpoint belongs to `edgeNeighborhoodVerts G p u v`. -/
theorem right_mem_edgeNeighborhoodVerts {V : Type*} (G : SimpleGraph V) (p : ℕ) (u v : V) :
    v ∈ edgeNeighborhoodVerts G p u v :=
  Or.inr (by simp [SimpleGraph.edist_self])

/-- Vertex type of the canonical $(p, d)$-regular edge-rooted tree `T_{p,d}` (`main.tex:550`):
a side `Bool` (left/right endpoint of the central edge) together with a root-to-vertex path
of length `r ≤ p` with branching factor `d - 1`. -/
abbrev RegularEdgeTreeVert (p d : ℕ) : Type :=
  Bool × Σ r : Fin (p + 1), Fin r.1 → Fin (d - 1)

/-- The left endpoint of the central edge of `T_{p,d}`. -/
def regularEdgeTreeLeft (p d : ℕ) : RegularEdgeTreeVert p d :=
  (false, ⟨⟨0, Nat.zero_lt_succ p⟩, Fin.elim0⟩)

/-- The right endpoint of the central edge of `T_{p,d}`. -/
def regularEdgeTreeRight (p d : ℕ) : RegularEdgeTreeVert p d :=
  (true, ⟨⟨0, Nat.zero_lt_succ p⟩, Fin.elim0⟩)

/-- Parent-child relation on a side of `T_{p,d}`: `v` is a child of `u` when `v` extends
`u`'s branching word by one symbol. -/
def isTreeChild {p d : ℕ} (u v : RegularEdgeTreeVert p d) : Prop :=
  u.1 = v.1 ∧ ∃ (h : u.2.1.1 + 1 = v.2.1.1),
    ∀ (i : Fin u.2.1.1), u.2.2 i = v.2.2 ⟨i.1, by omega⟩

/-- The canonical $(p, d)$-regular edge-rooted tree `T_{p,d}` (`main.tex:550`):
every non-leaf vertex has degree `d`, and every leaf lies at distance `p` from the central
edge `(regularEdgeTreeLeft p d, regularEdgeTreeRight p d)`. -/
def regularEdgeTree (p d : ℕ) : SimpleGraph (RegularEdgeTreeVert p d) where
  Adj u v :=
    (u = regularEdgeTreeLeft p d ∧ v = regularEdgeTreeRight p d) ∨
    (u = regularEdgeTreeRight p d ∧ v = regularEdgeTreeLeft p d) ∨
    isTreeChild u v ∨ isTreeChild v u
  symm := ⟨by
    intro u v h
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl ⟨h1.2, h1.1⟩)
    · exact Or.inl ⟨h2.2, h2.1⟩
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inl h4))⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, hlen, _⟩ | ⟨_, hlen, _⟩
    · have := h1.symm.trans h2
      simp [regularEdgeTreeLeft, regularEdgeTreeRight] at this
    · have := h1.symm.trans h2
      simp [regularEdgeTreeLeft, regularEdgeTreeRight] at this
    · omega
    · omega⟩

/-- Evaluation of `regularEdgeTreeLeft p d`. -/
theorem regularEdgeTreeLeft_eq (p d : ℕ) :
    regularEdgeTreeLeft p d = (false, ⟨⟨0, Nat.zero_lt_succ p⟩, Fin.elim0⟩) := by rfl

/-- Evaluation of `regularEdgeTreeRight p d`. -/
theorem regularEdgeTreeRight_eq (p d : ℕ) :
    regularEdgeTreeRight p d = (true, ⟨⟨0, Nat.zero_lt_succ p⟩, Fin.elim0⟩) := by rfl

/-- Characterization of `isTreeChild`. -/
theorem isTreeChild_iff {p d : ℕ} (u v : RegularEdgeTreeVert p d) :
    isTreeChild u v ↔
      u.1 = v.1 ∧ ∃ (h : u.2.1.1 + 1 = v.2.1.1),
        ∀ (i : Fin u.2.1.1), u.2.2 i = v.2.2 ⟨i.1, by omega⟩ := by exact Iff.rfl

/-- Adjacency characterization of `regularEdgeTree`. -/
theorem regularEdgeTree_adj_iff {p d : ℕ} (u v : RegularEdgeTreeVert p d) :
    (regularEdgeTree p d).Adj u v ↔
      (u = regularEdgeTreeLeft p d ∧ v = regularEdgeTreeRight p d) ∨
      (u = regularEdgeTreeRight p d ∧ v = regularEdgeTreeLeft p d) ∨
      isTreeChild u v ∨ isTreeChild v u := by exact Iff.rfl

/-- The central edge connects `regularEdgeTreeLeft p d` and `regularEdgeTreeRight p d`. -/
theorem regularEdgeTree_adj_roots (p d : ℕ) :
    (regularEdgeTree p d).Adj (regularEdgeTreeLeft p d) (regularEdgeTreeRight p d) :=
  Or.inl ⟨rfl, rfl⟩

/-- Canonical isomorphism between induced subgraphs on equal vertex sets. -/
def induceIsoOfEq {V : Type*} (G : SimpleGraph V) {s t : Set V} (h : s = t) :
    G.induce s ≃g G.induce t where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1, h ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, h.symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl

/-- Predicate expressing that the $p$-local neighborhood of an unordered edge `e : Sym2 V`
is isomorphic to `regularEdgeTree p d`. -/
def isTreeNeighborhood {V : Type*} (G : SimpleGraph V) (p d : ℕ) (e : Sym2 V) : Prop :=
  Sym2.lift
    ⟨fun u v ↦ Nonempty (edgeNeighborhood G p u v ≃g regularEdgeTree p d),
     fun u v ↦ by
       apply propext
       have hcomm := edgeNeighborhoodVerts_comm G p u v
       constructor <;> rintro ⟨φ⟩
       · exact ⟨(induceIsoOfEq G hcomm).symm.trans φ⟩
       · exact ⟨(induceIsoOfEq G hcomm).trans φ⟩⟩
    e

/-- Number of edges `e ∈ E(G)` whose $p$-local neighborhood `N_p(e)` is not isomorphic to
`T_{p,d}`, denoted `n_{T_{p,d}}(G)` (`main.tex:551`). -/
noncomputable def nonTreeEdgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) (p d : ℕ) : ℕ := by
  classical
  exact (G.edgeFinset.filter fun e ↦ ¬ isTreeNeighborhood G p d e).card

/-- Evaluation of `isTreeNeighborhood` on an unordered pair `s(u, v)`. -/
theorem isTreeNeighborhood_mk {V : Type*} (G : SimpleGraph V) (p d : ℕ) (u v : V) :
    isTreeNeighborhood G p d s(u, v) ↔ Nonempty (edgeNeighborhood G p u v ≃g regularEdgeTree p d) :=
  by exact Iff.rfl

/-- Evaluation of `nonTreeEdgeCount` using any `DecidableRel G.Adj`. -/
theorem nonTreeEdgeCount_eq_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p d : ℕ) [DecidablePred (isTreeNeighborhood G p d)] :
    nonTreeEdgeCount G p d = (G.edgeFinset.filter fun e ↦ ¬ isTreeNeighborhood G p d e).card := by
  unfold nonTreeEdgeCount
  congr 1
  ext e
  simp

/-- `nonTreeEdgeCount` is bounded above by the total number of edges of `G`. -/
theorem nonTreeEdgeCount_le_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p d : ℕ) :
    nonTreeEdgeCount G p d ≤ G.edgeFinset.card := by
  classical
  unfold nonTreeEdgeCount
  convert Finset.card_filter_le _ _

/-- A graph `G` on `Fin n` is $T$-typical (for parameters `p, d, B`) if
`n_{T_{p,d}}(G) < n^B` (`main.tex:570`). -/
def IsTTypical {n : ℕ} (G : SimpleGraph (Fin n)) (p d : ℕ) (B : ℝ) : Prop :=
  (nonTreeEdgeCount G p d : ℝ) < (n : ℝ) ^ B

/-- Characterization of `IsTTypical`. -/
theorem isTTypical_iff {n : ℕ} (G : SimpleGraph (Fin n)) (p d : ℕ) (B : ℝ) :
    IsTTypical G p d B ↔ (nonTreeEdgeCount G p d : ℝ) < (n : ℝ) ^ B := by exact Iff.rfl

/-- Uniform finite expectation over a finite type `α`. -/
noncomputable def uniformExpect {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a : α, f a) / (Fintype.card α : ℝ)

/-- Evaluation of `uniformExpect`. -/
theorem uniformExpect_eq {α : Type*} [Fintype α] (f : α → ℝ) :
    uniformExpect f = (∑ a : α, f a) / (Fintype.card α : ℝ) := by rfl

/-- Uniform finite probability of a predicate `P` on a finite type `α`. -/
noncomputable def uniformProb {α : Type*} [Fintype α] (P : α → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ)

/-- Evaluation of `uniformProb` using any `DecidablePred` instance. -/
theorem uniformProb_eq {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    uniformProb P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) := by
  unfold uniformProb
  congr 3
  ext a
  simp

/-- `uniformProb` is bounded by `1`. -/
theorem uniformProb_le_one {α : Type*} [Fintype α] (P : α → Prop) :
    uniformProb P ≤ 1 := by
  classical
  rw [uniformProb_eq]
  by_cases h0 : Fintype.card α = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact_mod_cast Finset.card_filter_le Finset.univ P

/-- `uniformProb` is nonnegative. -/
theorem uniformProb_nonneg {α : Type*} [Fintype α] (P : α → Prop) :
    0 ≤ uniformProb P := by
  classical
  rw [uniformProb_eq]
  positivity

/-- Complement rule `uniformProb (fun a ↦ ¬ P a) = 1 - uniformProb P` on nonempty finite types. -/
theorem uniformProb_not {α : Type*} [Fintype α] [Nonempty α] (P : α → Prop) :
    uniformProb (fun a ↦ ¬ P a) = 1 - uniformProb P := by
  classical
  rw [uniformProb_eq, uniformProb_eq]
  have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdisj : Disjoint (Finset.univ.filter fun a ↦ ¬ P a) (Finset.univ.filter P) := by
    rw [Finset.disjoint_filter]
    intro a _ h1 h2; exact h1 h2
  have hunion : (Finset.univ.filter fun a ↦ ¬ P a) ∪ (Finset.univ.filter P) = Finset.univ := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (em (P a)).symm
  have hcard : (Finset.univ.filter fun a ↦ ¬ P a).card + (Finset.univ.filter P).card =
      Fintype.card α := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hR : ((Finset.univ.filter fun a ↦ ¬ P a).card : ℝ) +
      ((Finset.univ.filter P).card : ℝ) = (Fintype.card α : ℝ) := by exact_mod_cast hcard
  have hsub : ((Finset.univ.filter fun a ↦ ¬ P a).card : ℝ) =
      (Fintype.card α : ℝ) - ((Finset.univ.filter P).card : ℝ) := by linarith
  rw [hsub, sub_div, div_self hpos]

/-- Union bound for `uniformProb`. -/
theorem uniformProb_or_le {α : Type*} [Fintype α] (P Q : α → Prop) :
    uniformProb (fun a ↦ P a ∨ Q a) ≤ uniformProb P + uniformProb Q := by
  classical
  rw [uniformProb_eq, uniformProb_eq, uniformProb_eq, ← add_div]
  gcongr
  have hsub : Finset.univ.filter (fun a ↦ P a ∨ Q a) ⊆
      Finset.univ.filter P ∪ Finset.univ.filter Q := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ha ⊢
    exact ha
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact_mod_cast hcard

/-- Monotonicity of `uniformProb`. -/
theorem uniformProb_mono {α : Type*} [Fintype α] {P Q : α → Prop} (h : ∀ a, P a → Q a) :
    uniformProb P ≤ uniformProb Q := by
  classical
  rw [uniformProb_eq, uniformProb_eq]
  have hsub : Finset.univ.filter P ⊆ Finset.univ.filter Q := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact h a ha
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)

/-- Markov's inequality for `uniformProb` and `uniformExpect`. -/
theorem uniformProb_ge_le_expect_div {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) {t : ℝ} (ht : 0 < t) :
    uniformProb (fun a ↦ t ≤ f a) ≤ uniformExpect f / t := by
  classical
  rw [uniformProb_eq]
  unfold uniformExpect
  by_cases h0 : Fintype.card α = 0
  · simp [h0]
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
  rw [div_div, div_le_div_iff₀ hcard (mul_pos hcard ht)]
  have hsum : t * ((Finset.univ.filter fun a ↦ t ≤ f a).card : ℝ) ≤ ∑ a : α, f a := by
    calc t * ((Finset.univ.filter fun a ↦ t ≤ f a).card : ℝ)
        = ∑ _a ∈ Finset.univ.filter (fun a ↦ t ≤ f a), t := by
          simp [mul_comm]
      _ ≤ ∑ a ∈ Finset.univ.filter (fun a ↦ t ≤ f a), f a :=
          Finset.sum_le_sum fun a ha ↦ (Finset.mem_filter.mp ha).2
      _ ≤ ∑ a : α, f a :=
          Finset.sum_le_univ_sum_of_nonneg hf
  nlinarith

/-- If `uniformProb (fun a ↦ ¬ P a) < 1` on a nonempty finite type, then `∃ a, P a`. -/
theorem exists_of_uniformProb_not_lt_one {α : Type*} [Fintype α] [Nonempty α] {P : α → Prop}
    (h : uniformProb (fun a ↦ ¬ P a) < 1) : ∃ a : α, P a := by
  classical
  by_contra hall
  push Not at hall
  have h1 : uniformProb (fun a ↦ ¬ P a) = 1 := by
    rw [uniformProb_eq]
    have hfilt : (Finset.univ.filter fun a : α ↦ ¬ P a) = Finset.univ := by
      ext a; simp [hall a]
    rw [hfilt, Finset.card_univ]
    exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  linarith

end GraphEnsembles

end Papers.arxiv_2011_13420

end
