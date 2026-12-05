module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Greedoids from flames",
   arXiv:2008.09107 (v1), https://arxiv.org/abs/2008.09107v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2008_09107.EpsilonLemma
public import Papers.arxiv_2008_09107.FlameGreedoid
public import TauCeti.Combinatorics.Network.ShortestAugmentation

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Network.Distance

/-!
# Strongly Polynomial Fractional Flame Algorithm

Formalization of Section 4 of Attila Joó's paper *Greedoids from flames* (`arXiv:2008.09107v1`):
incoming-arc flow trimming, iterative trimming runs, the strongly polynomial Edmonds–Karp fractional
flame algorithm, and deletion of unused incoming arcs of a maximal disjoint path family.

## Source correspondence
Corresponds to `main.tex` (`arXiv:2008.09107v1`), Section 4:
*  (lines 352–358, 405–408):
  `shortestAugmentation_chain_length_le`, `StronglyPolyFlameTrace`,
  `exists_stronglyPoly_flameTrace`, `large_fractional_flame_alg`,
  `large_fractional_flame_alg_rootZero`.
*  (lines 410–426): `side_key_lemma`.
*  (lines 393–404, 428–441): `IsTrimmingRun`, `keep_trim`,
  `IsTrimmingRun.flowConn_eq`, `IsTrimmingRun.terminal_isFractionalFlame`.
* Unnumbered corollary on deleting unused incoming edges (lines 443–449): `unused_inArcs_deletion`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2008_09107
open Finset TauCeti TauCeti.ArrowSubgraph

/-! ### 1. Incoming-Arc Flow Trimming Lemma -/

/-- Replacing capacities of `x` (`0 ≤ x`) on incoming arrows at `v` by an `r`-to-`v` flow `z ≤ x`
of amount `flowConn x r v` preserves `flowConn _ r u` for every vertex `u`. -/
theorem side_key_lemma {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ a b, Fintype (Q a b)] {x z : Assignment Q ℝ} (hx : 0 ≤ x) {r v : V}
    (hz : IsDirectedFlow r v z) (hzx : z ≤ x) (hamt : flowAmount z r = flowConn x r v) (u : V) :
    flowConn (trimInArcs x z v) r u = flowConn x r u := by
  classical
  let y := trimInArcs x z v; have hy : 0 ≤ y := trimInArcs_nonneg hx hz.nonneg v
  have hyx : y ≤ x := trimInArcs_le_left hzx v; rcases eq_or_ne u r with rfl | hu
  · simp
  · refine le_antisymm (flowConn_mono hyx r u) (not_lt.mp fun hlt ↦ ?_)
    obtain ⟨w, v', e, ε, -, hε, hεxy, hunif⟩ := epsilon_lemma_forall_le hy hu hlt
    have hv' : v' = v := by by_contra hne; linarith [trimInArcs_apply_of_ne x z hne e]
    subst v'; have hyε_le : y + Assignment.single e ε ≤ x := fun a b f ↦ by
      change y f + Assignment.single e ε f ≤ x f
      by_cases h : (⟨a, b, f⟩ : Σ a' b', Q a' b') = ⟨w, v, e⟩
      · cases h; rw [Assignment.single_apply_self]; linarith
      · rw [Assignment.single_apply_of_ne e ε h, add_zero]; exact hyx a b f
    have hs₀ : inRestriction v z ∈ polygammoid y r v :=
      mem_polygammoid_iff.mpr ⟨z, hz, le_trimInArcs_of_le hzx v, rfl⟩
    have hmem : inRestriction v z + Pi.single ⟨w, e⟩ ε ∈
        polygammoid (y + Assignment.single e ε) r v := by
      rw [hunif ε hε.le le_rfl]; exact ⟨inRestriction v z, hs₀, ε, hε.le, le_rfl, rfl⟩
    obtain ⟨z', hz', hz'le, hz'in⟩ := mem_polygammoid_iff.mp hmem
    have hz'_amt : flowAmount z' r = flowConn x r v + ε := by
      rw [← inSum_eq_flowAmount_of_isDirectedFlow hz', ← sum_inRestriction v z', hz'in, Pi.add_def,
        sum_add_distrib, sum_inRestriction v z, Fintype.sum_pi_single',
        inSum_eq_flowAmount_of_isDirectedFlow hz, hamt]
    linarith [hz'.flowAmount_le_flowConn (hz'le.trans hyε_le)]

/-! ### 2. Iterative Trimming Sequence and Connectivity Preservation -/

section IterativeTrimming
variable {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V] [∀ a b, Fintype (Q a b)]

/-- Iterative incoming-arc flow-trimming run from `c` along `verts : Fin n ≃ {v : V // v ≠ r}`. -/
def IsTrimmingRun {n : ℕ} {r : V} (verts : Fin n ≃ {v : V // v ≠ r}) (c : Assignment Q ℝ)
    (zSeq : Fin n → Assignment Q ℝ) (fSeq : Fin (n + 1) → Assignment Q ℝ) : Prop :=
  fSeq 0 = c ∧ ∀ k : Fin n, IsDirectedFlow r (verts k).1 (zSeq k) ∧ zSeq k ≤ fSeq k.castSucc ∧
    flowAmount (zSeq k) r = flowConn (fSeq k.castSucc) r (verts k).1 ∧
    fSeq k.succ = trimInArcs (fSeq k.castSucc) (zSeq k) (verts k).1

theorem isTrimmingRun_def {n : ℕ} {r : V} (verts : Fin n ≃ {v : V // v ≠ r}) (c : Assignment Q ℝ)
    (zSeq : Fin n → Assignment Q ℝ) (fSeq : Fin (n + 1) → Assignment Q ℝ) :
    IsTrimmingRun verts c zSeq fSeq = (fSeq 0 = c ∧ ∀ k : Fin n,
      IsDirectedFlow r (verts k).1 (zSeq k) ∧ zSeq k ≤ fSeq k.castSucc ∧
      flowAmount (zSeq k) r = flowConn (fSeq k.castSucc) r (verts k).1 ∧
      fSeq k.succ = trimInArcs (fSeq k.castSucc) (zSeq k) (verts k).1) := by
  unfold IsTrimmingRun; rfl

variable {n : ℕ} {r : V} {verts : Fin n ≃ {v : V // v ≠ r}} {c : Assignment Q ℝ}
  {zSeq : Fin n → Assignment Q ℝ} {fSeq : Fin (n + 1) → Assignment Q ℝ}

@[simp, grind =] theorem isTrimmingRun_iff :
    IsTrimmingRun verts c zSeq fSeq ↔ fSeq 0 = c ∧ ∀ k : Fin n,
      IsDirectedFlow r (verts k).1 (zSeq k) ∧ zSeq k ≤ fSeq k.castSucc ∧
      flowAmount (zSeq k) r = flowConn (fSeq k.castSucc) r (verts k).1 ∧
      fSeq k.succ = trimInArcs (fSeq k.castSucc) (zSeq k) (verts k).1 := by rw [isTrimmingRun_def]

/-- Every intermediate capacity assignment `fSeq j` in a trimming run from `0 ≤ c` is `≥ 0`. -/
theorem IsTrimmingRun.fSeq_nonneg (hc : 0 ≤ c) (hrun : IsTrimmingRun verts c zSeq fSeq)
    (j : Fin (n + 1)) : 0 ≤ fSeq j := by
  obtain ⟨h0, hstep⟩ := isTrimmingRun_iff.mp hrun; refine Fin.induction (h0 ▸ hc) (fun k ih ↦ ?_) j
  obtain ⟨hz, -, -, hf⟩ := hstep k; rw [hf]; exact trimInArcs_nonneg ih hz.nonneg (verts k).1

/-- Every intermediate capacity assignment `fSeq j` in a trimming run is bounded above by `c`. -/
theorem IsTrimmingRun.fSeq_le (hrun : IsTrimmingRun verts c zSeq fSeq) (j : Fin (n + 1)) :
    fSeq j ≤ c := by
  obtain ⟨h0, hstep⟩ := isTrimmingRun_iff.mp hrun; refine Fin.induction h0.le (fun k ih ↦ ?_) j
  obtain ⟨-, hzle, -, hf⟩ := hstep k; rw [hf]; exact (trimInArcs_le_left hzle (verts k).1).trans ih

/-- Each step `k` of a flow-trimming run from `0 ≤ c` preserves `flowConn _ r v` for all `v`. -/
theorem keep_trim (hc : 0 ≤ c) (hrun : IsTrimmingRun verts c zSeq fSeq) (k : Fin n) (v : V) :
    flowConn (fSeq k.succ) r v = flowConn (fSeq k.castSucc) r v := by
  obtain ⟨hz, hzle, hamt, hf⟩ := (isTrimmingRun_iff.mp hrun).2 k
  rw [hf]; exact side_key_lemma (hrun.fSeq_nonneg hc k.castSucc) hz hzle hamt v

/-- Every stage `j` of a flow-trimming run from `0 ≤ c` preserves `flowConn _ r v` from `c`. -/
theorem IsTrimmingRun.flowConn_eq (hc : 0 ≤ c) (hrun : IsTrimmingRun verts c zSeq fSeq)
    (j : Fin (n + 1)) (v : V) : flowConn (fSeq j) r v = flowConn c r v :=
  Fin.induction (by rw [(isTrimmingRun_iff.mp hrun).1])
    (fun k ih ↦ (keep_trim hc hrun k v).trans ih) j

private lemma IsTrimmingRun.inSum_eq_after (hc : 0 ≤ c) (hrun : IsTrimmingRun verts c zSeq fSeq)
    (k : Fin n) (j : Fin (n + 1)) (hkj : k.succ ≤ j) :
    inSum (fSeq j) (verts k).1 = flowConn c r (verts k).1 := by
  have hstep := (isTrimmingRun_iff.mp hrun).2
  refine Fin.induction (fun h0 ↦ absurd (Fin.le_zero_iff.mp h0) (Fin.succ_ne_zero k))
    (fun m ih hkm ↦ ?_) j hkj; rcases eq_or_lt_of_le (Fin.succ_le_succ_iff.mp hkm) with rfl | hlt
  · obtain ⟨hz, -, hamt, hf⟩ := hstep k; rw [hf, inSum_trimInArcs_self,
      inSum_eq_flowAmount_of_isDirectedFlow hz, hamt, hrun.flowConn_eq hc k.castSucc]
  · rw [(hstep m).2.2.2, inSum_trimInArcs_of_ne _ _
      (fun heq ↦ hlt.ne (verts.injective (Subtype.ext heq)))]
    exact ih (Fin.succ_le_castSucc_iff.mpr hlt)

/-- The terminal assignment `f := fSeq (Fin.last n)` of a flow-trimming run from `0 ≤ c` is a
fractional `r`-flame `≤ c` preserving connectivities, root incoming arcs, and integrality. -/
theorem IsTrimmingRun.terminal_isFractionalFlame (hc : 0 ≤ c)
    (hrun : IsTrimmingRun verts c zSeq fSeq) : let f := fSeq (Fin.last n)
    f ≤ c ∧ IsFractionalFlame r f ∧
      (∀ v : V, v ≠ r → flowConn c r v = flowConn f r v ∧ flowConn f r v = inSum f v) ∧
      inRestriction r f = inRestriction r c ∧ (IsIntegralAssignment c →
        (∀ k : Fin n, IsIntegralAssignment (zSeq k)) → IsIntegralAssignment f) := by
  intro f; have hf0 : 0 ≤ f := hrun.fSeq_nonneg hc (Fin.last n)
  have hconn : ∀ v : V, v ≠ r → flowConn c r v = flowConn f r v ∧ flowConn f r v = inSum f v := by
    intro v hv; let k : Fin n := verts.symm ⟨v, hv⟩
    have hvk : (verts k).1 = v := congrArg Subtype.val (verts.apply_symm_apply ⟨v, hv⟩)
    have hfc : flowConn f r v = flowConn c r v := hrun.flowConn_eq hc (Fin.last n) v
    exact ⟨hfc.symm, hfc.trans (hvk ▸ hrun.inSum_eq_after hc k (Fin.last n) (Fin.le_last _)).symm⟩
  obtain ⟨h0, hstep⟩ := isTrimmingRun_iff.mp hrun
  have hroot : ∀ j : Fin (n + 1), inRestriction r (fSeq j) = inRestriction r c :=
    Fin.induction (by rw [h0]) fun k ih ↦ by
      rw [(hstep k).2.2.2, inRestriction_trimInArcs_of_ne _ _ (verts k).2.symm, ih]
  refine ⟨hrun.fSeq_le (Fin.last n), (isFractionalFlame_iff_flowConn_eq_inSum hf0).mpr
    fun v hv ↦ (hconn v hv).2, hconn, hroot (Fin.last n), fun hc_int hz_int ↦ ?_⟩
  exact (Fin.induction (motive := fun j ↦ IsIntegralAssignment (fSeq j)) (by rw [h0]; exact hc_int)
    fun k ih ↦ by rw [(hstep k).2.2.2]; exact ih.trimInArcs (hz_int k) (verts k).1) (Fin.last n)
end IterativeTrimming

/-! ### 3. Strongly Polynomial Edmonds–Karp Step Bound and Fractional Flame Algorithm -/

section EdmondsKarpBound
variable {V : Type*} {Q : V → V → Type*} {K : Type*} [Fintype V]
private noncomputable def ekDistancePairs [AddCommGroup K] [LinearOrder K]
    (c : Assignment (ResidualHom Q) K) (s : V) : Finset (V × Fin (Fintype.card V)) :=
  @Finset.filter _ (fun x ↦ positiveEDist c s x.1 ≤ x.2) (Classical.decPred _) univ
variable [∀ a b, Fintype (Q a b)]
private lemma card_residualHom_sigma :
    Fintype.card (Σ x y : V, ResidualHom Q x y) = 2 * Fintype.card (Σ x y : V, Q x y) := by
  have hE : Fintype.card (Σ x y : V, Q x y) = ∑ x : V, ∑ y : V, Fintype.card (Q x y) := by
    simp [Fintype.card_sigma]
  rw [Fintype.card_sigma]; simp only [Fintype.card_sigma, Fintype.card_sum, sum_add_distrib]
  rw [sum_comm (f := fun x y ↦ Fintype.card (Q y x)), ← hE, two_mul]
variable [AddCommGroup K] [LinearOrder K]
private noncomputable def ekAdmissibleArrows (c : Assignment (ResidualHom Q) K) (s : V) :
    Finset (Σ x y : V, ResidualHom Q x y) :=
  @Finset.filter _ (fun a ↦ 0 < c a.2.2 ∧ positiveEDist c s a.2.1 = positiveEDist c s a.1 + 1)
    (Classical.decPred _) univ
private noncomputable def ekPotential {lo hi : Assignment Q K} {s t : V}
    (f : BoundedFlow lo hi s t) : ℕ := (2 * Fintype.card (Σ x y : V, Q x y) + 1) *
    (ekDistancePairs (residualCapacity lo hi f.toFun) s).card +
    (ekAdmissibleArrows (residualCapacity lo hi f.toFun) s).card
private lemma ekPotential_le {lo hi : Assignment Q K} {s t : V} (f : BoundedFlow lo hi s t) :
    ekPotential f ≤ (2 * Fintype.card (Σ x y : V, Q x y) + 1) * Fintype.card V ^ 2 +
      2 * Fintype.card (Σ x y : V, Q x y) := Nat.add_le_add (Nat.mul_le_mul_left _
    ((card_le_univ _).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin, sq])))
    ((card_le_univ _).trans_eq card_residualHom_sigma)
variable [IsOrderedAddMonoid K] {lo hi : Assignment Q K} {s t : V}

private lemma card_ekAdmissibleArrows_lt {f g : BoundedFlow lo hi s t}
    (h : f.ShortestAugmentationStep g) (heq : positiveEDist (residualCapacity lo hi g.toFun) s =
      positiveEDist (residualCapacity lo hi f.toFun) s) :
    (ekAdmissibleArrows (residualCapacity lo hi g.toFun) s).card <
      (ekAdmissibleArrows (residualCapacity lo hi f.toFun) s).card := by
  classical
  obtain ⟨p, hne, hpos, hlen, hg⟩ := BoundedFlow.shortestAugmentationStep_def.mp h
  have hlt {a : Σ x y : V, ResidualHom Q x y} (ha : a ∈ p.arrows) :=
    positiveEDist_lt_of_mem_arrows hpos hlen ha
  refine card_lt_card ((ssubset_iff_of_subset fun a ha ↦ ?_).2 ?_)
  · simp only [ekAdmissibleArrows, mem_filter, mem_univ, true_and] at ha ⊢; rw [heq] at ha
    have hnot : (⟨a.2.1, a.1, a.2.2.swap⟩ : Σ x y : V, ResidualHom Q x y) ∉ p.arrows :=
      fun hm ↦ (ha.2 ▸ hlt hm).not_ge le_self_add
    have hcap_le : residualCapacity lo hi g.toFun a.2.2 ≤ residualCapacity lo hi f.toFun a.2.2 := by
      rw [hg, residualCapacity_residualUpdate, walkAssignment_eq_zero_of_notMem p _ hnot, add_zero,
        sub_le_self_iff]
      exact walkAssignment_nonneg p (ArrowWalk.lt_bottleneck_iff.2 hpos).le a.1 a.2.1 a.2.2
    exact ⟨ha.1.trans_le hcap_le, ha.2⟩
  · obtain ⟨a, ha, hδ⟩ :=
      ArrowWalk.exists_mem_bottleneck_eq (c := residualCapacity lo hi f.toFun) (hne := hne)
    have hswap : (⟨a.2.1, a.1, a.2.2.swap⟩ : Σ x y : V, ResidualHom Q x y) ∉ p.arrows :=
      fun hmem ↦ (hlt ha).not_gt (hlt hmem)
    have hp := ArrowWalk.isPath_of_length_eq_positiveEDist hpos hlen
    refine ⟨a, by simp [ekAdmissibleArrows, hpos a ha,
      positiveEDist_eq_add_one_of_mem_arrows hpos hlen ha], fun hmem ↦ ?_⟩
    simp only [ekAdmissibleArrows, mem_filter, mem_univ, true_and] at hmem; have hcap := hmem.1
    rw [hg, residualCapacity_residualUpdate, walkAssignment_eq_of_mem hp.nodup_arrows _ ha,
      walkAssignment_eq_zero_of_notMem p _ hswap, hδ, sub_self, add_zero] at hcap
    exact lt_irrefl 0 hcap

private lemma ekDistancePairs_ssubset {f g : BoundedFlow lo hi s t}
    (h : f.ShortestAugmentationStep g) (hne : positiveEDist (residualCapacity lo hi g.toFun) s ≠
      positiveEDist (residualCapacity lo hi f.toFun) s) :
    ekDistancePairs (residualCapacity lo hi g.toFun) s ⊂
      ekDistancePairs (residualCapacity lo hi f.toFun) s := by
  classical
  have hsub : ekDistancePairs (residualCapacity lo hi g.toFun) s ⊆
      ekDistancePairs (residualCapacity lo hi f.toFun) s := fun x hx ↦ by
    simp only [ekDistancePairs, mem_filter, mem_univ, true_and] at hx ⊢
    exact (h.positiveEDist_le x.1).trans hx
  obtain ⟨v, hv⟩ := Function.ne_iff.1 hne; have hlt := (h.positiveEDist_le v).lt_of_ne' hv
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hlt.ne_top
  have hkcard : k < Fintype.card V := by
    exact_mod_cast hk ▸ positiveEDist_lt_card (positiveEDist_ne_top_iff.1 hlt.ne_top)
  exact (ssubset_iff_of_subset hsub).2 ⟨(v, ⟨k, hkcard⟩), by simp [ekDistancePairs, hk],
    by simpa [ekDistancePairs, ← hk] using hlt⟩

private lemma ekPotential_lt_of_step {f g : BoundedFlow lo hi s t}
    (h : f.ShortestAugmentationStep g) : ekPotential g < ekPotential f := by
  by_cases heq : positiveEDist (residualCapacity lo hi g.toFun) s =
      positiveEDist (residualCapacity lo hi f.toFun) s
  · have hd_eq : ekDistancePairs (residualCapacity lo hi g.toFun) s =
        ekDistancePairs (residualCapacity lo hi f.toFun) s := by ext x; simp [ekDistancePairs, heq]
    have ha_lt := card_ekAdmissibleArrows_lt h heq; dsimp only [ekPotential]; rw [hd_eq]; omega
  · have hd_lt := card_lt_card (ekDistancePairs_ssubset h heq)
    have ha_le : (ekAdmissibleArrows (residualCapacity lo hi g.toFun) s).card ≤
        2 * Fintype.card (Σ x y : V, Q x y) := (card_le_univ _).trans_eq card_residualHom_sigma
    have hmul := Nat.mul_le_mul_left (2 * Fintype.card (Σ x y : V, Q x y) + 1) hd_lt
    rw [Nat.mul_succ] at hmul; dsimp only [ekPotential]; omega

/-- Strongly polynomial Edmonds–Karp step bound: any chain of `m` `ShortestAugmentationStep`s on
`(V, Q)` has length `≤ (2|E| + 1)|V|^2 + 2|E|`, independent of capacities and coefficients. -/
theorem shortestAugmentation_chain_length_le {m : ℕ} (steps : Fin (m + 1) → BoundedFlow lo hi s t)
    (hsteps : ∀ i : Fin m, (steps i.castSucc).ShortestAugmentationStep (steps i.succ)) :
    m ≤ (2 * Fintype.card (Σ x y : V, Q x y) + 1) * Fintype.card V ^ 2 +
      2 * Fintype.card (Σ x y : V, Q x y) := by
  have hind : ∀ j : Fin (m + 1), (j : ℕ) + ekPotential (steps j) ≤ ekPotential (steps 0) :=
    Fin.induction (by simp) fun i ih ↦ by
      have hlt := ekPotential_lt_of_step (hsteps i)
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢; omega
  have hlast := hind (Fin.last m); rw [Fin.val_last] at hlast
  exact (Nat.le_add_right m _).trans (hlast.trans (ekPotential_le (steps 0)))
end EdmondsKarpBound

section FlameTrace
variable {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V] [∀ a b, Fintype (Q a b)]

/-- Concrete execution trace for the strongly polynomial fractional flame algorithm on `c` at `r`,
packaging capacities `fSeq`, flows `zSeq`, Edmonds–Karp trajectories `augSteps`, and bounded
path-cycle decompositions `decomp`. -/
structure StronglyPolyFlameTrace (c : Assignment Q ℝ) (r : V) where
  /-- Number of non-root vertices. -/
  n : ℕ
  /-- Enumeration of `{v : V // v ≠ r}`. -/
  verts : Fin n ≃ {v : V // v ≠ r}
  /-- Sequence of capacity assignments from `c` to the output fractional flame. -/
  fSeq : Fin (n + 1) → Assignment Q ℝ
  /-- Directed flow extracted at each stage `k : Fin n`. -/
  zSeq : Fin n → Assignment Q ℝ
  /-- Number of shortest-augmenting-path steps executed at stage `k`. -/
  augCount : Fin n → ℕ
  /-- Edmonds–Karp flow trajectory from `0` to a maximum `r`-to-`(verts k).1` flow at stage `k`. -/
  augSteps : ∀ k : Fin n, Fin (augCount k + 1) → Flow (fSeq k.castSucc) r (verts k).1
  /-- Each Edmonds–Karp trajectory starts at the zero flow. -/
  augSteps_zero : ∀ k : Fin n, (augSteps k 0).toFun = 0
  /-- Consecutive flows evolve by `BoundedFlow.ShortestAugmentationStep`. -/
  augSteps_step : ∀ (k : Fin n) (i : Fin (augCount k)),
    (augSteps k i.castSucc).toBoundedFlow.ShortestAugmentationStep (augSteps k i.succ).toBoundedFlow
  /-- Each stage terminates at a maximum flow. -/
  augSteps_last_max : ∀ k : Fin n, (augSteps k (Fin.last (augCount k))).IsMaximum
  /-- Path-cycle decomposition of the terminal maximum flow at stage `k`. -/
  decomp : ∀ k : Fin n, PathCycleDecomposition (augSteps k (Fin.last (augCount k))).toFun
  /-- Path weights stay in every additive subgroup containing the flow's values. -/
  decomp_weight_mem : ∀ (k : Fin n) (H : AddSubgroup ℝ),
    (∀ ⦃x y : V⦄ (e : Q x y), (augSteps k (Fin.last (augCount k))).toFun e ∈ H) →
    ∀ p ∈ (decomp k).paths, p.weight ∈ H
  /-- Total number of paths and cycles in `decomp k` is bounded by `|E|`. -/
  decomp_len_le : ∀ k : Fin n,
    (decomp k).paths.length + (decomp k).cycles.length ≤ Fintype.card (Σ x y : V, Q x y)
  /-- `zSeq k` is the path part of `decomp k`. -/
  zSeq_eq : ∀ k : Fin n, zSeq k = (decomp k).pathAssignment
  /-- `(verts, c, zSeq, fSeq)` forms a valid iterative flow-trimming run. -/
  isTrimmingRun : IsTrimmingRun verts c zSeq fSeq

private lemma reflTransGen_to_fin_chain {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) : ∃ (m : ℕ) (seq : Fin (m + 1) → α),
      seq 0 = a ∧ seq (Fin.last m) = b ∧ ∀ i : Fin m, R (seq i.castSucc) (seq i.succ) := by
  induction h with
  | refl => exact ⟨0, fun _ ↦ a, rfl, rfl, fun i ↦ i.elim0⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m, seq, h0, hlast, hstep⟩ := ih
    refine ⟨m + 1, Fin.snoc seq c, ?_, by simp, Fin.lastCases ?_ fun j ↦ ?_⟩
    · rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl, Fin.snoc_castSucc, h0]
    · rw [Fin.snoc_castSucc, hlast, show (Fin.last m).succ = Fin.last (m + 1) from rfl,
        Fin.snoc_last]; exact hbc
    · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact hstep j

private lemma exists_stagePkg {cap : Assignment Q ℝ} (hcap : 0 ≤ cap) {r v : V} (hv : v ≠ r) :
    ∃ pkg : Σ (m : ℕ) (steps : Fin (m + 1) → Flow cap r v),
        PathCycleDecomposition (steps (Fin.last m)).toFun,
      (pkg.2.1 0).toFun = 0 ∧ (∀ i : Fin pkg.1,
      (pkg.2.1 i.castSucc).toBoundedFlow.ShortestAugmentationStep (pkg.2.1 i.succ).toBoundedFlow) ∧
      (pkg.2.1 (Fin.last pkg.1)).IsMaximum ∧ (∀ (H : AddSubgroup ℝ),
        (∀ ⦃x y : V⦄ (e : Q x y), (pkg.2.1 (Fin.last pkg.1)).toFun e ∈ H) →
        ∀ p ∈ pkg.2.2.paths, p.weight ∈ H) ∧
      pkg.2.2.paths.length + pkg.2.2.cycles.length ≤ Fintype.card (Σ x y : V, Q x y) ∧
      IsDirectedFlow r v pkg.2.2.pathAssignment ∧ pkg.2.2.pathAssignment ≤ cap ∧
      flowAmount pkg.2.2.pathAssignment r = flowConn cap r v := by
  let f₀ : Flow cap r v := Flow.zero hcap; obtain ⟨g_bf, hrel, hgmax⟩ :=
    BoundedFlow.exists_reflTransGen_shortestAugmentationStep_isMaximum f₀.toBoundedFlow
  obtain ⟨m, seq, h0, hlast, hstep⟩ := reflTransGen_to_fin_chain hrel
  have hval : ∀ j : Fin (m + 1), 0 ≤ (seq j).val :=
    Fin.induction (by rw [h0]; exact f₀.val_nonneg) fun i ih ↦ (ih.trans_lt (hstep i).val_lt).le
  let steps : Fin (m + 1) → Flow cap r v := fun j ↦ Flow.equivBoundedFlow.symm ⟨seq j, hval j⟩
  have htoBF : ∀ j : Fin (m + 1), (steps j).toBoundedFlow = seq j :=
    fun j ↦ Flow.toBoundedFlow_equivBoundedFlow_symm_apply ⟨seq j, hval j⟩
  let g := steps (Fin.last m); obtain ⟨D, hP, -, hlen⟩ := exists_pathCycleDecomposition
    (AddSubgroup.closure (Set.range fun a : Σ x y : V, Q x y ↦ g.toFun a.2.2))
    (fun _ _ e ↦ g.nonneg e) fun x y e ↦ AddSubgroup.subset_closure ⟨⟨x, y, e⟩, rfl⟩
  have hg_max : g.IsMaximum := by
    rw [← Flow.isMaximum_toBoundedFlow, htoBF (Fin.last m), hlast]; exact hgmax
  have hflow : IsDirectedFlow r v D.pathAssignment := by
    rw [D.pathAssignment_def]; exact isDirectedFlow_sum_weightedWalk D.paths D.isPath_walk
      (fun p hp ↦ (D.weight_pos_of_mem_paths p hp).le)
      (fun p hp ↦ D.source_eq_of_mem_paths hp) (fun p hp ↦ D.target_eq_of_mem_paths hp)
  obtain ⟨S_cut, hrS, hvS, hS⟩ := hg_max.exists_val_eq_arrowSum hv.symm
  obtain ⟨W₀, hvW₀, hrW₀, hW₀⟩ := exists_cutInSum_eq_flowConn cap hv
  have hgval : g.val = flowConn cap r v := le_antisymm
    (by have h1 := g.val_le_arrowSum (S := W₀ᶜ) (mem_compl.mpr hrW₀) (by simpa using hvW₀)
        rwa [compl_compl, ← cutInSum_def, hW₀] at h1)
    (by rw [hS]; have h2 := flowConn_le_cutInSum cap (W := S_cutᶜ) (mem_compl.mpr hvS)
          (by simpa using hrS); rwa [cutInSum_def, compl_compl] at h2)
  have hexc : excessAt D.pathAssignment v = g.val := by rw [D.excessAt_pathAssignment, g.val_def]
  rw [excessAt_eq_inSum_sub_outSum, hflow.outSum_sink, sub_zero,
    inSum_eq_flowAmount_of_isDirectedFlow hflow] at hexc
  exact ⟨⟨m, steps, D⟩, by rw [htoBF 0, h0]; exact Flow.zero_toFun hcap,
    fun i ↦ by rw [htoBF i.castSucc, htoBF i.succ]; exact hstep i, hg_max,
    fun H hgH p hp ↦ (AddSubgroup.closure_le H).mpr (by rintro _ ⟨a, rfl⟩; exact hgH a.2.2)
      (hP p hp), hlen.trans (card_le_univ _), hflow,
    D.pathAssignment_le.trans fun _ _ e ↦ g.le_upper e, hexc.trans hgval⟩

private noncomputable def buildRunNat {c : Assignment Q ℝ} (hc : 0 ≤ c) {r : V} {n : ℕ}
    (verts : Fin n ≃ {v : V // v ≠ r}) : ℕ → {fk : Assignment Q ℝ // 0 ≤ fk}
  | 0 => ⟨c, hc⟩
  | k + 1 => let prev := buildRunNat hc verts k
    if hk : k < n then let pkg := (exists_stagePkg prev.2 (verts ⟨k, hk⟩).2).choose
      ⟨trimInArcs prev.1 pkg.2.2.pathAssignment (verts ⟨k, hk⟩).1,
        trimInArcs_nonneg prev.2 pkg.2.2.pathAssignment_nonneg (verts ⟨k, hk⟩).1⟩ else prev

/-- Total augmentation and decomposition steps of `T` are bounded by
`(|V| - 1) * ((2|E| + 1)|V|^2 + 3|E|)`, independent of the capacities `c`. -/
theorem StronglyPolyFlameTrace.total_steps_le {c : Assignment Q ℝ} {r : V}
    (T : StronglyPolyFlameTrace c r) :
    (∑ k : Fin T.n, (T.augCount k + (T.decomp k).paths.length + (T.decomp k).cycles.length)) ≤
      (Fintype.card V - 1) * ((2 * Fintype.card (Σ x y : V, Q x y) + 1) * Fintype.card V ^ 2 +
        3 * Fintype.card (Σ x y : V, Q x y)) := by
  have hn : T.n = Fintype.card V - 1 := by
    rw [← Fintype.card_fin T.n, Fintype.card_congr T.verts, Fintype.card_subtype,
      show (univ.filter fun v : V ↦ v ≠ r) = univ.erase r by ext v; simp [mem_erase, and_comm],
      card_erase_of_mem (mem_univ r), card_univ]
  refine (sum_le_sum fun k _ ↦ ?_).trans_eq
    (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hn])
  have haug := shortestAugmentation_chain_length_le
    (fun j ↦ (T.augSteps k j).toBoundedFlow) (T.augSteps_step k)
  have hdec := T.decomp_len_le k; omega

/-- Every execution trace `T : StronglyPolyFlameTrace c r` preserves integrality of `c`. -/
theorem StronglyPolyFlameTrace.terminal_isIntegral {c : Assignment Q ℝ} {r : V}
    (T : StronglyPolyFlameTrace c r) (hc : IsIntegralAssignment c) :
    IsIntegralAssignment (T.fSeq (Fin.last T.n)) := by
  let H : AddSubgroup ℝ := AddSubgroup.zmultiples (1 : ℝ)
  obtain ⟨h0, hstep⟩ := isTrimmingRun_iff.mp T.isTrimmingRun
  refine Fin.induction (by rw [h0]; exact hc) (fun k ih ↦ ?_) (Fin.last T.n)
  have hcapH : ∀ ⦃u w : V⦄ (e : Q u w), T.fSeq k.castSucc e ∈ H := fun _ _ e ↦ by
    obtain ⟨m, hm⟩ := isIntegralAssignment_iff.mp ih e; exact ⟨(m : ℤ), by simp [hm]⟩
  have haugH : ∀ (j : Fin (T.augCount k + 1)) ⦃u w : V⦄ (e : Q u w), (T.augSteps k j).toFun e ∈ H :=
    Fin.induction (fun _ _ e ↦ by rw [T.augSteps_zero k]; exact H.zero_mem) fun i ih_aug _ _ e ↦
      (T.augSteps_step k i).toFun_mem H (fun _ _ _ ↦ H.zero_mem) hcapH ih_aug e
  have hP := T.decomp_weight_mem k H (haugH (Fin.last (T.augCount k)))
  have hz_int : IsIntegralAssignment (T.zSeq k) := isIntegralAssignment_iff.mpr fun u w e ↦ by
    have hzH : T.zSeq k e ∈ H := by
      rw [T.zSeq_eq k, (T.decomp k).pathAssignment_def]
      simp only [Pi.list_sum_apply, List.map_map, Function.comp_def, WeightedWalk.assignment_def]
      exact list_sum_mem fun a ha ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha; exact walkAssignment_mem p.walk (hP p hp) e
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hzH
    have hz0 : 0 ≤ T.zSeq k e := (hstep k).1.nonneg u w e; rw [← hm, zsmul_one] at hz0
    exact ⟨m.toNat, by rw [← hm, zsmul_one, ← Int.cast_natCast,
      Int.toNat_of_nonneg (by exact_mod_cast hz0)]⟩
  rw [(hstep k).2.2.2]; exact ih.trimInArcs hz_int (T.verts k).1

/-- Existence of a strongly polynomial execution trace `T : StronglyPolyFlameTrace c r` computing a
fractional `r`-flame `f ≤ c` preserving all non-root connectivities and integrality in at most
`(|V| - 1) * ((2|E| + 1)|V|^2 + 3|E|)` steps. -/
theorem exists_stronglyPoly_flameTrace {c : Assignment Q ℝ} (hc : 0 ≤ c) (r : V) :
    ∃ T : StronglyPolyFlameTrace c r, let f := T.fSeq (Fin.last T.n)
      0 ≤ f ∧ f ≤ c ∧ IsFractionalFlame r f ∧
        (∀ v : V, v ≠ r → flowConn c r v = flowConn f r v ∧ flowConn f r v = inSum f v) ∧
        inRestriction r f = inRestriction r c ∧ (IsIntegralAssignment c → IsIntegralAssignment f) ∧
        (∑ k : Fin T.n, (T.augCount k + (T.decomp k).paths.length + (T.decomp k).cycles.length)) ≤
          (Fintype.card V - 1) * ((2 * Fintype.card (Σ x y : V, Q x y) + 1) * Fintype.card V ^ 2 +
            3 * Fintype.card (Σ x y : V, Q x y)) := by
  let n := Fintype.card {v : V // v ≠ r}
  let verts : Fin n ≃ {v : V // v ≠ r} := (Fintype.equivFin {v : V // v ≠ r}).symm
  let fSeq : Fin (n + 1) → Assignment Q ℝ := fun j ↦ (buildRunNat hc verts j.1).1
  let pkgs := fun k : Fin n ↦ (exists_stagePkg (buildRunNat hc verts k.1).2 (verts k).2).choose
  have hpkgs :=
    fun k : Fin n ↦ (exists_stagePkg (buildRunNat hc verts k.1).2 (verts k).2).choose_spec
  let zSeq : Fin n → Assignment Q ℝ := fun k ↦ (pkgs k).2.2.pathAssignment
  have hrun : IsTrimmingRun verts c zSeq fSeq := isTrimmingRun_iff.mpr ⟨rfl, fun k ↦ by
    obtain ⟨-, -, -, -, -, hflow, hle, hamt⟩ := hpkgs k; refine ⟨hflow, hle, hamt, ?_⟩
    change (buildRunNat hc verts (k.1 + 1)).1 =
      trimInArcs (fSeq k.castSucc) (pkgs k).2.2.pathAssignment (verts k).1
    dsimp only [buildRunNat]; split_ifs with hk; exacts [rfl, (hk k.2).elim]⟩
  let T : StronglyPolyFlameTrace c r :=
    ⟨n, verts, fSeq, zSeq, fun k ↦ (pkgs k).1, fun k ↦ (pkgs k).2.1, fun k ↦ (hpkgs k).1,
      fun k ↦ (hpkgs k).2.1, fun k ↦ (hpkgs k).2.2.1, fun k ↦ (pkgs k).2.2,
      fun k ↦ (hpkgs k).2.2.2.1, fun k ↦ (hpkgs k).2.2.2.2.1, fun _ ↦ rfl, hrun⟩
  obtain ⟨hfle, hflame, hconn, hroot, -⟩ := T.isTrimmingRun.terminal_isFractionalFlame hc
  exact ⟨T, (isFractionalFlame_iff.mp hflame).1, hfle, hflame, hconn, hroot,
    T.terminal_isIntegral, T.total_steps_le⟩

/-- Fractional flame existence theorem: for every `0 ≤ c` and root `r`, there exists `0 ≤ f ≤ c`
with `IsFractionalFlame r f`, `flowConn c r v = flowConn f r v = inSum f v` for all `v ≠ r`, and
integrality preserved whenever `c` is integral. -/
theorem large_fractional_flame_alg {c : Assignment Q ℝ} (hc : 0 ≤ c) (r : V) :
    ∃ f : Assignment Q ℝ, 0 ≤ f ∧ f ≤ c ∧ IsFractionalFlame r f ∧
      (∀ v : V, v ≠ r → flowConn c r v = flowConn f r v ∧ flowConn f r v = inSum f v) ∧
      (IsIntegralAssignment c → IsIntegralAssignment f) := by
  obtain ⟨T, hf0, hfle, hflame, hconn, -, hint, -⟩ := exists_stronglyPoly_flameTrace hc r
  exact ⟨T.fSeq (Fin.last T.n), hf0, hfle, hflame, hconn, hint⟩

/-- Root-zero refinement of `large_fractional_flame_alg` additionally achieving `inSum f r = 0`. -/
theorem large_fractional_flame_alg_rootZero {c : Assignment Q ℝ} (hc : 0 ≤ c) (r : V) :
    ∃ f : Assignment Q ℝ, 0 ≤ f ∧ f ≤ c ∧ inSum f r = 0 ∧ IsFractionalFlame r f ∧
      (∀ v : V, v ≠ r → flowConn c r v = flowConn f r v ∧ flowConn f r v = inSum f v) ∧
      (IsIntegralAssignment c → IsIntegralAssignment f) := by
  obtain ⟨f₀, hf₀0, hf₀le, -, hconn₀, hint₀⟩ := large_fractional_flame_alg hc r
  let f := trimInArcs f₀ 0 r; have hf0 : 0 ≤ f := trimInArcs_nonneg hf₀0 le_rfl r
  have hz0 : IsDirectedFlow r r (0 : Assignment Q ℝ) :=
    isDirectedFlow_iff.mpr ⟨le_rfl, fun _ _ _ ↦ by simp, by simp, by simp⟩
  have hconn : ∀ v : V, v ≠ r → flowConn c r v = flowConn f r v ∧ flowConn f r v = inSum f v :=
    fun v hv ↦ by
      have hfc := side_key_lemma hf₀0 hz0 hf₀0 (by simp) v
      exact ⟨(hconn₀ v hv).1.trans hfc.symm,
        hfc.trans ((hconn₀ v hv).2.trans (inSum_trimInArcs_of_ne f₀ 0 hv).symm)⟩
  refine ⟨f, hf0, (trimInArcs_le_left hf₀0 r).trans hf₀le,
    by dsimp only [f]; rw [inSum_trimInArcs_self, inSum_zero],
    (isFractionalFlame_iff_flowConn_eq_inSum hf0).mpr fun v hv ↦ (hconn v hv).2, hconn,
    fun hc_int ↦ (hint₀ hc_int).trimInArcs
      (isIntegralAssignment_iff.mpr fun _ _ _ ↦ ⟨0, by simp⟩) r⟩
end FlameTrace

/-! ### 4. Deleting Unused Incoming Edges of a Maximal Edge-Disjoint Path Family -/

section UnusedInArcsDeletion
variable {V : Type*} {Q : V → V → Type*} [DecidableEq V] [∀ a b, DecidableEq (Q a b)]

private def charSubAssign (D F : Finset (Σ x y, Q x y)) : Assignment (restrictHom D) ℝ :=
  fun a b e ↦ if (⟨a, b, e.1⟩ : Σ x y, Q x y) ∈ F then 1 else 0

private lemma cutInSum_charSubAssign [Fintype V] {D F : Finset (Σ x y, Q x y)}
    [∀ a b, Fintype (restrictHom D a b)] (hFD : F ⊆ D) (W : Finset V) :
    cutInSum (charSubAssign D F) W = (cutInDegree F W : ℝ) := by
  have hsigma : (∑ x : Σ a b : V, restrictHom D a b,
      if x.1 ∈ Wᶜ ∧ x.2.1 ∈ W then charSubAssign D F x.2.2 else 0) =
      ∑ a : V, ∑ b : V, ∑ e : restrictHom D a b,
        if a ∈ Wᶜ ∧ b ∈ W then charSubAssign D F e else 0 :=
    (Fintype.sum_sigma _).trans (sum_congr rfl fun _ _ ↦ Fintype.sum_sigma _)
  rw [cutInSum_def, arrowSum_eq_sum_ite, ← hsigma]
  have hite : ∀ x : Σ a b : V, restrictHom D a b,
      (if x.1 ∈ Wᶜ ∧ x.2.1 ∈ W then charSubAssign D F x.2.2 else 0) =
        if arrowIncl D x ∈ cutInArcs F W then (1 : ℝ) else 0 := fun ⟨a, b, e⟩ ↦ by
    simp only [charSubAssign, mem_cutInArcs, mem_compl, arrowIncl_apply]
    by_cases h1 : a ∉ W ∧ b ∈ W <;> by_cases h2 : (⟨a, b, e.1⟩ : Σ x y, Q x y) ∈ F <;> simp [h1, h2]
  simp_rw [hite]; rw [sum_boole, cutInDegree_def]; congr 1
  exact card_bij (fun x _ ↦ arrowIncl D x) (fun _ hx ↦ (mem_filter.mp hx).2)
    (fun _ _ _ _ h ↦ (arrowIncl D).injective h) fun e he ↦
      ⟨⟨e.1, e.2.1, ⟨e.2.2, hFD (mem_cutInArcs.mp he).1⟩⟩, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩

private lemma flowConn_charSubAssign [Fintype V] {D F : Finset (Σ x y, Q x y)}
    [∀ a b, Fintype (restrictHom D a b)] (hFD : F ⊆ D) {r u : V} (hu : u ≠ r) :
    flowConn (charSubAssign D F) r u = (localEdgeConn F r u : ℝ) := by
  obtain ⟨X, hX⟩ := exists_isTightSet F hu
  obtain ⟨W, huW, hrW, hW⟩ := exists_cutInSum_eq_flowConn (charSubAssign D F) hu
  refine le_antisymm ((flowConn_le_cutInSum _ hX.mem hX.root_notMem).trans_eq
    ((cutInSum_charSubAssign hFD X).trans (congrArg Nat.cast hX.cutInDegree_eq))) ?_
  rw [← hW, cutInSum_charSubAssign hFD W]; exact_mod_cast localEdgeConn_le_cutInDegree F huW hrW

private lemma sum_disjoint_path_walkAssignment {r v : V} {k : ℕ} {P : Fin k → ArrowWalk Q r v}
    (hpath : ∀ i : Fin k, (P i).IsPath)
    (hdisj : Pairwise fun i j : Fin k ↦ (P i).arrows.Disjoint (P j).arrows) {a b : V} (f : Q a b) :
    ((((List.finRange k).map fun i ↦ (⟨r, v, P i, 1⟩ : WeightedWalk Q ℝ)).map
      WeightedWalk.assignment).sum) f = if ∃ i : Fin k, ⟨a, b, f⟩ ∈ (P i).arrows then 1 else 0 := by
  have hsum_eq : ((((List.finRange k).map fun i ↦ (⟨r, v, P i, 1⟩ : WeightedWalk Q ℝ)).map
      WeightedWalk.assignment).sum) f = ∑ i : Fin k, walkAssignment (P i) (1 : ℝ) f := by
    simp only [Pi.list_sum_apply, List.map_map, Function.comp_def, WeightedWalk.assignment_def]
    rw [Fin.sum_univ_def]
  rw [hsum_eq]; by_cases hex : ∃ i : Fin k, ⟨a, b, f⟩ ∈ (P i).arrows
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hex).elim]; obtain ⟨i₀, hi₀⟩ := hex
    rw [Fintype.sum_eq_single i₀ fun j hj ↦
      walkAssignment_eq_zero_of_notMem (P j) 1 fun hjmem ↦ hdisj hj.symm hi₀ hjmem]
    exact walkAssignment_eq_of_mem (hpath i₀).nodup_arrows 1 hi₀
  · rw [ite_eq_right_iff.mpr fun h ↦ (hex h).elim]; push Not at hex
    exact sum_eq_zero fun i _ ↦ walkAssignment_eq_zero_of_notMem (P i) 1 (hex i)

/-- Deleting incoming edges at `v` unused by a maximal-size family `P` of pairwise edge-disjoint
`r`-to-`v` paths in `D` preserves `localEdgeConn _ r u` for every `u ≠ r`. -/
theorem unused_inArcs_deletion [Finite V] (D : Finset (Σ x y, Q x y)) (r v : V) {k : ℕ}
    {P : Fin k → ArrowWalk (restrictHom D) r v} (hpath : ∀ i : Fin k, (P i).IsPath)
    (hdisj : Pairwise fun i j : Fin k ↦ (P i).arrows.Disjoint (P j).arrows)
    (hmax : ∀ (k' : ℕ) (P' : Fin k' → ArrowWalk (restrictHom D) r v), (∀ i, (P' i).IsPath) →
      (Pairwise fun i j : Fin k' ↦ (P' i).arrows.Disjoint (P' j).arrows) → k' ≤ k)
    {u : V} (hu : u ≠ r) :
    let unused := (inArcs D v).filter fun e ↦ ∀ i : Fin k, e ∉ (P i).arrows.map (arrowIncl D)
    localEdgeConn (D \ unused) r u = localEdgeConn D r u := by
  intro unused; let _ : Fintype V := Fintype.ofFinite V; by_cases hv : v = r
  · refine le_antisymm (localEdgeConn_mono sdiff_subset r u) ?_
    rw [← localEdgeConn_sdiff_inArcs_root D r u]
    exact localEdgeConn_mono (sdiff_subset_sdiff Subset.rfl (hv ▸ filter_subset _ (inArcs D v))) r u
  · let _ (a b : V) : Fintype (restrictHom D a b) := @Fintype.ofFinite _ (finite_restrictHom D a b)
    obtain ⟨Pstar, hPstar_path, hPstar_disj⟩ := exists_paths_eq_localEdgeConn D hv
    have hk_eq : k = localEdgeConn D r v := le_antisymm
      (by simpa using card_le_localEdgeConn_of_paths hv hdisj)
      (hmax (localEdgeConn D r v) Pstar hPstar_path hPstar_disj)
    let x : Assignment (restrictHom D) ℝ := charSubAssign D D
    have hx_one : ∀ a b (f : restrictHom D a b), x f = 1 :=
      fun _ _ f ↦ by simp [x, charSubAssign, f.2]
    have hx0 : 0 ≤ x := fun a b f ↦ by rw [hx_one]; exact zero_le_one
    let L : List (WeightedWalk (restrictHom D) ℝ) := (List.finRange k).map fun i ↦ ⟨r, v, P i, 1⟩
    let z : Assignment (restrictHom D) ℝ := (L.map WeightedWalk.assignment).sum
    have hz_flow : IsDirectedFlow r v z := isDirectedFlow_sum_weightedWalk L
      (fun _ hp ↦ by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp; exact hpath i)
      (fun _ hp ↦ by obtain ⟨_, -, rfl⟩ := List.mem_map.mp hp; exact zero_le_one)
      (fun _ hp ↦ by obtain ⟨_, -, rfl⟩ := List.mem_map.mp hp; rfl)
      (fun _ hp ↦ by obtain ⟨_, -, rfl⟩ := List.mem_map.mp hp; rfl)
    have hzx : z ≤ x := fun a b f ↦ by
      rw [hx_one]; dsimp only [z, L]; rw [sum_disjoint_path_walkAssignment hpath hdisj f]
      split_ifs; exacts [le_rfl, zero_le_one]
    have hamt : flowAmount z r = flowConn x r v := by
      have hexc := WeightedWalk.excessAt_sum_map_assignment L v
      rw [List.filter_eq_self.mpr fun _ hp ↦ by obtain ⟨_, -, rfl⟩ := List.mem_map.mp hp; simp,
        List.filter_eq_nil_iff.mpr fun _ hp ↦ by
          obtain ⟨_, -, rfl⟩ := List.mem_map.mp hp; simp [Ne.symm hv]] at hexc
      simp only [List.map_nil, List.sum_nil, sub_zero] at hexc; change excessAt z v = _ at hexc
      rw [excessAt_eq_inSum_sub_outSum, hz_flow.outSum_sink, sub_zero,
        inSum_eq_flowAmount_of_isDirectedFlow hz_flow,
      show (L.map WeightedWalk.weight).sum = (k : ℝ) by simp [L, Function.comp_def], hk_eq] at hexc
      exact hexc.trans (flowConn_charSubAssign Subset.rfl hv).symm
    have htrim_eq : trimInArcs x z v = charSubAssign D (D \ unused) := by
      funext a b f; by_cases hbv : b = v
      · subst hbv; rw [trimInArcs_apply_self]; dsimp only [z, L]
        rw [sum_disjoint_path_walkAssignment hpath hdisj f]
        have hinj : (∃ i : Fin k, (⟨a, b, f.1⟩ : Σ x y, Q x y) ∈ (P i).arrows.map (arrowIncl D)) ↔
            ∃ i : Fin k, ⟨a, b, f⟩ ∈ (P i).arrows := exists_congr fun i ↦ ⟨fun hm ↦ by
          obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hm
          have hqeq' : arrowIncl D q = arrowIncl D ⟨a, b, f⟩ := hqeq
          exact (arrowIncl D).injective hqeq' ▸ hq, fun hm ↦ List.mem_map_of_mem hm⟩
        have hmem_sdiff : (⟨a, b, f.1⟩ : Σ x y, Q x y) ∈ D \ unused ↔
            ∃ i : Fin k, ⟨a, b, f⟩ ∈ (P i).arrows := by
          simp only [unused, mem_sdiff, f.2, true_and, mem_filter, mem_inArcs, and_self,
            not_forall, Decidable.not_not]; exact hinj
        dsimp only [charSubAssign]; simp only [hmem_sdiff]
      · rw [trimInArcs_apply_of_ne x z hbv f, hx_one]
        have hnot : (⟨a, b, f.1⟩ : Σ x y, Q x y) ∉ unused :=
          fun hm ↦ hbv (mem_inArcs.mp (mem_filter.mp hm).1).2
        simp [charSubAssign, f.2, hnot]
    have hfc := side_key_lemma hx0 hz_flow hzx hamt u
    rw [htrim_eq, flowConn_charSubAssign sdiff_subset hu,
      flowConn_charSubAssign Subset.rfl hu] at hfc
    exact Nat.cast_inj.mp hfc
end UnusedInArcsDeletion

/-! ### 5. Non-Vacuity Witnesses on Three-Vertex Multigraphs -/

section Witnesses

@[simp] private lemma sum_tm_01 (g : ThreeMultiHom 0 1 → ℝ) : (∑ e, g e) = g .a0 + g .a1 := by
  change ({ThreeMultiHom.a0, .a1} : Finset (ThreeMultiHom 0 1)).sum g = _
  exact sum_pair fun h ↦ nomatch h
@[simp] private lemma sum_tm_12 (g : ThreeMultiHom 1 2 → ℝ) :
    (∑ e, g e) = g .b0 + g .b1 + g .b2 := by
  change ({ThreeMultiHom.b0, .b1, .b2} : Finset (ThreeMultiHom 1 2)).sum g = _
  have hb0 : (ThreeMultiHom.b0 : ThreeMultiHom 1 2) ∉ ({.b1, .b2} : Finset _) := by
    simp only [mem_insert, mem_singleton]; rintro (h | h) <;> nomatch h
  rw [sum_insert hb0, sum_pair (fun h : (ThreeMultiHom.b1 : ThreeMultiHom 1 2) = .b2 ↦ nomatch h),
    add_assoc]
@[simp] private lemma sum_tm_02 (g : ThreeMultiHom 0 2 → ℝ) : (∑ e, g e) = g .c0 :=
  sum_singleton g .c0
@[simp] private lemma sum_tm_20 (g : ThreeMultiHom 2 0 → ℝ) : (∑ e, g e) = g .d0 :=
  sum_singleton g .d0
@[simp] private lemma sum_tm_00 (g : ThreeMultiHom 0 0 → ℝ) : (∑ e, g e) = 0 := rfl
@[simp] private lemma sum_tm_10 (g : ThreeMultiHom 1 0 → ℝ) : (∑ e, g e) = 0 := rfl
@[simp] private lemma sum_tm_11 (g : ThreeMultiHom 1 1 → ℝ) : (∑ e, g e) = 0 := rfl
@[simp] private lemma sum_tm_21 (g : ThreeMultiHom 2 1 → ℝ) : (∑ e, g e) = 0 := rfl
@[simp] private lemma sum_tm_22 (g : ThreeMultiHom 2 2 → ℝ) : (∑ e, g e) = 0 := rfl

private lemma cutInSum_tm_eq (x : Assignment ThreeMultiHom ℝ) (W : Finset (Fin 3)) :
    cutInSum x W = (if 0 ∉ W ∧ 1 ∈ W then x ThreeMultiHom.a0 + x .a1 else 0) +
      (if 0 ∉ W ∧ 2 ∈ W then x .c0 else 0) + (if 1 ∉ W ∧ 2 ∈ W then x .b0 + x .b1 + x .b2 else 0) +
      (if 2 ∉ W ∧ 0 ∈ W then x .d0 else 0) := by
  rw [cutInSum_def, arrowSum_eq_sum_ite]; simp only [Fin.sum_univ_three, sum_tm_00, sum_tm_01,
    sum_tm_02, sum_tm_10, sum_tm_11, sum_tm_12, sum_tm_20, sum_tm_21, sum_tm_22, mem_compl]
  by_cases h0 : (0 : Fin 3) ∈ W <;> by_cases h1 : (1 : Fin 3) ∈ W <;>
    by_cases h2 : (2 : Fin 3) ∈ W <;> simp [h0, h1, h2]

/-- Fractional capacity assignment on `ThreeMultiHom` with half-integral capacities. -/
noncomputable def threeMultiFracCap : Assignment ThreeMultiHom ℝ
  | 0, 1, .a0 => 1 / 2 | 0, 1, .a1 => 1 | 1, 2, .b0 => 1 | 1, 2, .b1 => 1 / 2 | 1, 2, .b2 => 1
  | 0, 2, .c0 => 3 / 2 | 2, 0, .d0 => 1 / 2

/-- Maximum `0`-to-`2` flow under `threeMultiFracCap` saturating `{1, 2}` of value `3`. -/
noncomputable def threeMultiMaxFlow2 : Assignment ThreeMultiHom ℝ
  | 0, 1, .a0 => 1 / 2 | 0, 1, .a1 => 1 | 1, 2, .b0 => 1 | 1, 2, .b1 => 1 / 2 | 1, 2, .b2 => 0
  | 0, 2, .c0 => 3 / 2 | 2, 0, .d0 => 0

/-- Integral capacity assignment `2 • threeMultiFracCap` on `ThreeMultiHom`. -/
noncomputable def threeMultiIntCap : Assignment ThreeMultiHom ℝ := (2 : ℝ) • threeMultiFracCap

private lemma fin3_cut_cases_nonroot {X : Finset (Fin 3)} (h0 : (0 : Fin 3) ∉ X) :
    X = ∅ ∨ X = {1} ∨ X = {2} ∨ X = {1, 2} := by
  by_cases h1 : (1 : Fin 3) ∈ X <;> by_cases h2 : (2 : Fin 3) ∈ X
  · exact .inr (.inr (.inr (by ext x; fin_cases x <;> simp_all)))
  · exact .inr (.inl (by ext x; fin_cases x <;> simp_all))
  · exact .inr (.inr (.inl (by ext x; fin_cases x <;> simp_all)))
  · exact .inl (by ext x; fin_cases x <;> simp_all)

private lemma flowConn_threeMultiFracCap_eq : flowConn threeMultiFracCap (0 : Fin 3) 1 = 3 / 2 ∧
    flowConn threeMultiFracCap (0 : Fin 3) 2 = 3 := by
  refine ⟨le_antisymm ((flowConn_le_cutInSum _ (W := {1}) (by decide) (by decide)).trans_eq
      (by rw [cutInSum_tm_eq]; norm_num [threeMultiFracCap])) ?_,
    le_antisymm ((flowConn_le_cutInSum _ (W := {1, 2}) (by decide) (by decide)).trans_eq
      (by rw [cutInSum_tm_eq]; norm_num [threeMultiFracCap])) ?_⟩
  · obtain ⟨W, h1W, h0W, hW⟩ :=
      exists_cutInSum_eq_flowConn threeMultiFracCap (by decide : (1 : Fin 3) ≠ 0)
    rw [← hW]; rcases fin3_cut_cases_nonroot h0W with rfl | rfl | rfl | rfl <;>
      first | exact absurd h1W (by decide) | (rw [cutInSum_tm_eq]; norm_num [threeMultiFracCap])
  · obtain ⟨W, h2W, h0W, hW⟩ :=
      exists_cutInSum_eq_flowConn threeMultiFracCap (by decide : (2 : Fin 3) ≠ 0)
    rw [← hW]; rcases fin3_cut_cases_nonroot h0W with rfl | rfl | rfl | rfl <;>
      first | exact absurd h2W (by decide) | (rw [cutInSum_tm_eq]; norm_num [threeMultiFracCap])

/-- Fractional multigraph witness verifying `side_key_lemma` and
`large_fractional_flame_alg_rootZero` on genuinely non-integral capacities. -/
theorem threeMultiFracCap_witness :
    0 ≤ threeMultiFracCap ∧ ¬ IsIntegralAssignment threeMultiFracCap ∧
      ¬ IsFractionalFlame (0 : Fin 3) threeMultiFracCap ∧
      IsDirectedFlow (0 : Fin 3) 2 threeMultiMaxFlow2 ∧ threeMultiMaxFlow2 ≤ threeMultiFracCap ∧
      flowAmount threeMultiMaxFlow2 (0 : Fin 3) = flowConn threeMultiFracCap (0 : Fin 3) 2 ∧
      trimInArcs threeMultiFracCap threeMultiMaxFlow2 2 ≠ threeMultiFracCap ∧
      (∀ u : Fin 3, flowConn (trimInArcs threeMultiFracCap threeMultiMaxFlow2 2) 0 u =
        flowConn threeMultiFracCap 0 u) ∧
      ∃ f : Assignment ThreeMultiHom ℝ, 0 ≤ f ∧ f ≤ threeMultiFracCap ∧ f ≠ threeMultiFracCap ∧
        inSum f 0 = 0 ∧ IsFractionalFlame 0 f ∧ ¬ IsIntegralAssignment f ∧
        inSum f 1 = 3 / 2 ∧ inSum f 2 = 3 := by
  have hc0 : 0 ≤ threeMultiFracCap := fun _ _ e ↦ by cases e <;> norm_num [threeMultiFracCap]
  have hnot_int : ¬ IsIntegralAssignment threeMultiFracCap := fun hint ↦ by
    obtain ⟨n, hn⟩ := isIntegralAssignment_iff.mp hint ThreeMultiHom.a0
    have h2n : 2 * n = 1 := by
      exact_mod_cast (by linarith [show threeMultiFracCap .a0 = 1 / 2 from rfl] : (2 : ℝ) * n = 1)
    omega
  have hin_c2 : inSum threeMultiFracCap 2 = 4 := by
    rw [inSum_def, Fin.sum_univ_three]; norm_num [threeMultiFracCap]
  obtain ⟨hfc1, hfc2⟩ := flowConn_threeMultiFracCap_eq
  have hnot_flame : ¬ IsFractionalFlame (0 : Fin 3) threeMultiFracCap := fun hfl ↦ by
    linarith [(isFractionalFlame_iff_flowConn_eq_inSum hc0).mp hfl 2 (by decide)]
  have hz_flow : IsDirectedFlow (0 : Fin 3) 2 threeMultiMaxFlow2 := isDirectedFlow_iff.mpr
    ⟨fun _ _ e ↦ by cases e <;> norm_num [threeMultiMaxFlow2], fun u hu0 hu2 ↦ by
      have hu1 : u = 1 := by fin_cases u <;> simp_all
      subst hu1; rw [inSum_def, outSum_def, Fin.sum_univ_three, Fin.sum_univ_three]
      norm_num [threeMultiMaxFlow2],
      by rw [inSum_def, Fin.sum_univ_three]; norm_num [threeMultiMaxFlow2],
      by rw [outSum_def, Fin.sum_univ_three]; norm_num [threeMultiMaxFlow2]⟩
  have hzx : threeMultiMaxFlow2 ≤ threeMultiFracCap :=
    fun _ _ e ↦ by cases e <;> norm_num [threeMultiMaxFlow2, threeMultiFracCap]
  have hamt : flowAmount threeMultiMaxFlow2 0 = flowConn threeMultiFracCap 0 2 := by
    rw [flowAmount_def, outSum_def, Fin.sum_univ_three, hfc2]; norm_num [threeMultiMaxFlow2]
  have htrim_ne : trimInArcs threeMultiFracCap threeMultiMaxFlow2 2 ≠ threeMultiFracCap :=
    fun heq ↦ by
      have hb2 := congrArg (fun g : Assignment ThreeMultiHom ℝ ↦ g ThreeMultiHom.b2) heq
      rw [trimInArcs_apply_self] at hb2; norm_num [threeMultiMaxFlow2, threeMultiFracCap] at hb2
  obtain ⟨f, hf0, hfle, hin0, hflame, hconn, -⟩ := large_fractional_flame_alg_rootZero hc0 0
  have hin1 : inSum f 1 = 3 / 2 := by linarith [(hconn 1 (by decide)).1, (hconn 1 (by decide)).2]
  have hin2 : inSum f 2 = 3 := by linarith [(hconn 2 (by decide)).1, (hconn 2 (by decide)).2]
  have hf_not_int : ¬ IsIntegralAssignment f := fun hint ↦ by
    obtain ⟨n0, hn0⟩ := isIntegralAssignment_iff.mp hint ThreeMultiHom.a0
    obtain ⟨n1, hn1⟩ := isIntegralAssignment_iff.mp hint ThreeMultiHom.a1
    have hsum1 : inSum f 1 = f ThreeMultiHom.a0 + f ThreeMultiHom.a1 := by
      rw [inSum_def, Fin.sum_univ_three]; simp
    rw [hin1, hn0, hn1] at hsum1; have h2n : 2 * (n0 + n1) = 3 := by
      exact_mod_cast (by push_cast; linarith : (2 : ℝ) * ((n0 + n1 : ℕ) : ℝ) = 3)
    omega
  exact ⟨hc0, hnot_int, hnot_flame, hz_flow, hzx, hamt, htrim_ne,
    side_key_lemma hc0 hz_flow hzx hamt, f, hf0, hfle,
    fun heq ↦ by rw [heq, hin_c2] at hin2; norm_num at hin2, hin0, hflame, hf_not_int, hin1, hin2⟩

/-- Integral capacity and disjoint-path witness verifying `large_fractional_flame_alg_rootZero` on
`threeMultiIntCap` and `unused_inArcs_deletion` with non-empty unused incoming arcs. -/
theorem threeMultiIntCap_witness :
    IsIntegralAssignment threeMultiIntCap ∧ ¬ IsFractionalFlame (0 : Fin 3) threeMultiIntCap ∧
      (∃ f : Assignment ThreeMultiHom ℝ, 0 ≤ f ∧ f ≤ threeMultiIntCap ∧ f ≠ threeMultiIntCap ∧
        inSum f 0 = 0 ∧ IsFractionalFlame 0 f ∧ IsIntegralAssignment f) ∧
      ∃ (D : Finset (Σ _ _ : Fin 3, Bool)) (k : ℕ) (P : Fin k → ArrowWalk (restrictHom D) 0 2),
        0 < k ∧ (∀ i : Fin k, (P i).IsPath) ∧
        (Pairwise fun i j : Fin k ↦ (P i).arrows.Disjoint (P j).arrows) ∧
        (∀ (k' : ℕ) (P' : Fin k' → ArrowWalk (restrictHom D) 0 2), (∀ i : Fin k', (P' i).IsPath) →
          (Pairwise fun i j : Fin k' ↦ (P' i).arrows.Disjoint (P' j).arrows) → k' ≤ k) ∧
        let unused := (inArcs D 2).filter fun e ↦ ∀ i : Fin k, e ∉ (P i).arrows.map (arrowIncl D)
        D \ unused ⊂ D ∧ ∀ u ≠ 0, localEdgeConn (D \ unused) 0 u = localEdgeConn D 0 u := by
  have hint_c : IsIntegralAssignment threeMultiIntCap :=
    isIntegralAssignment_iff.mpr fun u v e ↦ match u, v, e with
    | 0, 1, .a0 | 1, 2, .b1 | 2, 0, .d0 => ⟨1, by norm_num [threeMultiIntCap, threeMultiFracCap]⟩
    | 0, 1, .a1 | 1, 2, .b0 | 1, 2, .b2 => ⟨2, by norm_num [threeMultiIntCap, threeMultiFracCap]⟩
    | 0, 2, .c0 => ⟨3, by norm_num [threeMultiIntCap, threeMultiFracCap]⟩
  have hin0_c : inSum threeMultiIntCap 0 = 1 := by
    rw [inSum_def, Fin.sum_univ_three]; simp [threeMultiIntCap, threeMultiFracCap]
  have hnot_flame : ¬ IsFractionalFlame (0 : Fin 3) threeMultiIntCap := fun hfl ↦ by
    have heq := (isFractionalFlame_iff_flowConn_eq_inSum hint_c.nonneg).mp hfl 2 (by decide)
    have hle :=
      flowConn_le_cutInSum threeMultiIntCap (r := 0) (v := 2) (W := {1, 2}) (by decide) (by decide)
    have hcut : cutInSum threeMultiIntCap ({1, 2} : Finset (Fin 3)) = 6 := by
      rw [cutInSum_tm_eq]; norm_num [threeMultiIntCap, threeMultiFracCap]
    have hin2 : inSum threeMultiIntCap 2 = 8 := by
      rw [inSum_def, Fin.sum_univ_three, sum_tm_02, sum_tm_12, sum_tm_22]
      norm_num [threeMultiIntCap, threeMultiFracCap]
    linarith
  obtain ⟨f, hf0, hfle, hin0, hflame, -, hint⟩ :=
    large_fractional_flame_alg_rootZero hint_c.nonneg 0
  let D₀ : Finset (Σ _ _ : Fin 3, Bool) := {⟨0, 2, false⟩, ⟨1, 2, false⟩}
  obtain ⟨P₀, hpath₀, hdisj₀⟩ := exists_paths_eq_localEdgeConn D₀ (by decide : (2 : Fin 3) ≠ 0)
  have hmax₀ : ∀ (k' : ℕ) (P' : Fin k' → ArrowWalk (restrictHom D₀) 0 2),
      (∀ i : Fin k', (P' i).IsPath) →
      (Pairwise fun i j : Fin k' ↦ (P' i).arrows.Disjoint (P' j).arrows) →
      k' ≤ localEdgeConn D₀ 0 2 := fun _ _ _ hd ↦
    by simpa using card_le_localEdgeConn_of_paths (by decide : (2 : Fin 3) ≠ 0) hd
  have hk_pos : 0 < localEdgeConn D₀ 0 2 := by
    obtain ⟨X, hX⟩ := exists_isTightSet D₀ (by decide : (2 : Fin 3) ≠ 0); rw [← hX.cutInDegree_eq]
    rcases fin3_cut_cases_nonroot hX.root_notMem with rfl | rfl | rfl | rfl <;>
      first | exact absurd hX.mem (by decide) | decide
  have hwalk : ∀ {u : Fin 3} (w : ArrowWalk (restrictHom D₀) 0 u),
      (u = 0 ∨ u = 2) ∧ ∀ q ∈ w.arrows, q.1 = 0 := fun w ↦ by
    induction w with
    | nil => exact ⟨.inl rfl, fun _ h ↦ by simp [ArrowWalk.arrows_nil] at h⟩
    | @cons b c p e ih =>
      obtain ⟨rfl, rfl⟩ : b = 0 ∧ c = 2 := by
        revert e; rcases ih.1 with rfl | rfl <;> fin_cases c <;> rintro ⟨(_ | _), h⟩ <;>
          first | exact absurd h (by decide) | exact ⟨rfl, rfl⟩
      refine ⟨.inr rfl, fun q hq ↦ ?_⟩; rw [ArrowWalk.arrows_cons, List.mem_append] at hq
      rcases hq with hq | hq; exacts [ih.2 q hq, by rw [List.mem_singleton.mp hq]]
  have hssub : D₀ \ ((inArcs D₀ 2).filter fun e ↦
      ∀ i, e ∉ (P₀ i).arrows.map (arrowIncl D₀)) ⊂ D₀ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun heq ↦ by
      have hb0 : (⟨1, 2, false⟩ : Σ _ _ : Fin 3, Bool) ∈ D₀ := by decide
      rw [← heq, mem_sdiff] at hb0; refine hb0.2 (mem_filter.mpr ⟨by decide, fun i hm ↦ ?_⟩)
      obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hm; have hq1 : q.1 = 1 := congrArg Sigma.fst hqeq
      exact absurd (((hwalk (P₀ i)).2 q hq).symm.trans hq1) (by decide)⟩
  exact ⟨hint_c, hnot_flame, ⟨f, hf0, hfle,
    fun heq ↦ by rw [heq, hin0_c] at hin0; norm_num at hin0, hin0, hflame, hint hint_c⟩,
    D₀, localEdgeConn D₀ 0 2, P₀, hk_pos, hpath₀, hdisj₀, hmax₀, hssub,
    fun u hu ↦ unused_inArcs_deletion D₀ 0 2 hpath₀ hdisj₀ hmax₀ hu⟩
end Witnesses
end Papers.arxiv_2008_09107
