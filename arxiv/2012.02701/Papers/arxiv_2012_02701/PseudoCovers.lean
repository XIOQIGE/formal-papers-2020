module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Kublenz, Sebastian Siebertz,
   Alexandre Vigny, "Constant round distributed domination on graph classes with bounded
   expansion", arXiv:2012.02701, https://arxiv.org/abs/2012.02701. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02701.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 3: Covers and Pseudo-Covers

Formalization of Section 3 (`main.tex:482-595`) of Kublenz–Siebertz–Vigny:
greedy extraction of pseudo-covers from covers (`lem:cover-to-pseudo-cover`),
the bounded-expansion bound on $\alpha$-strong vertices (`lem:num-high-degree`),
the bound on the number of pseudo-covers (`lem:num-pseudo-covers`), and the resulting
bounds on $|\mathcal{T}(v)|$ and $|\mathcal{P}(v)|$ (`cor:nb-dominators`).

## Main results

- `exists_ordering_pseudoCover_of_cover_le`, `exists_ordering_pseudoCover_of_cover`
  (`lem:cover-to-pseudo-cover`, `main.tex:519-524`): greedy ordering of a cover of size $\le k$
  (or $= k$) whose prefix is a pseudo-cover.
- `exists_pseudoCover_of_cover_le`: direct corollary yielding a pseudo-cover supported inside `Z`.
- `card_alphaStrong_le` (`lem:num-high-degree`, `main.tex:560-564`): at most $4\nabla_1(G)/\alpha$
  vertices are $\alpha$-strong for `W` when $|W| \ge 8\nabla_1(G)/\alpha^2$ ($G \neq \bot$).
- `card_pseudoCovers_le` (`lem:num-pseudo-covers`, `main.tex:579-581`): at most
  $2(4\nabla_1(G)/\alpha)^k$ pseudo-covers exist for any $W$.
- `card_pseudoCoversAt_le`, `card_pseudoCoverElemsAt_le_sharp`, `card_pseudoCoverElemsAt_le`
  (`cor:nb-dominators`, `main.tex:591-594`):
  $|\mathcal{T}(v)| \le 2(2k^2)^k$ and $|\mathcal{P}(v)| \le 2k(2k^2)^k \le (2k)^{2k+1}$.
-/

public section

namespace Papers.arxiv_2012_02701

open SimpleGraph

section CoverToPseudoCover

variable {V : Type*}

/-- Greedy ordering of a finite set `S` maximizing residual coverage of `R` at every step. -/
private lemma exists_greedy_ordering (G : SimpleGraph V) (S : Finset V) (R : Set V) :
    ∃ L : List V, L.Nodup ∧ L.length = S.card ∧ (∀ z, z ∈ L ↔ z ∈ S) ∧
      ∀ (i : ℕ) (hi : i < L.length) (z : V), z ∈ S →
        (∀ j : ℕ, (hj : j < i) → L[j]'(hj.trans hi) ≠ z) →
        (closedNeighborSet G z ∩ uncoveredAfter G R (L.take i)).ncard ≤
          (closedNeighborSet G (L[i]'hi) ∩ uncoveredAfter G R (L.take i)).ncard := by
  classical
  induction hcard : S.card generalizing S R with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    refine ⟨[], List.nodup_nil, rfl, by simp, fun i hi ↦ by simp at hi⟩
  | succ n ih =>
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z₀, hz₀S, hz₀max⟩ :=
      Finset.exists_max_image S (fun z ↦ (closedNeighborSet G z ∩ R).ncard) hSne
    have hcard' : (S.erase z₀).card = n := by
      rw [Finset.card_erase_of_mem hz₀S, hcard]
      omega
    obtain ⟨L', hnd', hlen', hmem', hgreedy'⟩ :=
      ih (S.erase z₀) (uncoveredAfter G R [z₀]) hcard'
    refine ⟨z₀ :: L', ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, hnd'⟩
      exact (Finset.mem_erase.mp ((hmem' z₀).mp hmem)).1 rfl
    · rw [List.length_cons, hlen']
    · intro z
      simp only [List.mem_cons, hmem', Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, hzS⟩)
        · exact hz₀S
        · exact hzS
      · intro hzS
        by_cases h : z = z₀
        · exact Or.inl h
        · exact Or.inr ⟨h, hzS⟩
    · intro i hi z hzS hnot
      cases i with
      | zero =>
        simpa [List.take_zero, uncoveredAfter_nil] using hz₀max z hzS
      | succ i' =>
        have hi' : i' < L'.length := Nat.lt_of_succ_lt_succ hi
        have hz_ne : z ≠ z₀ := (hnot 0 (Nat.zero_lt_succ i')).symm
        have hz_er : z ∈ S.erase z₀ := Finset.mem_erase.mpr ⟨hz_ne, hzS⟩
        have hnot' : ∀ j : ℕ, (hj : j < i') → L'[j]'(hj.trans hi') ≠ z := fun j hj ↦
          hnot (j + 1) (Nat.succ_lt_succ hj)
        have htake : (z₀ :: L').take (i' + 1) = [z₀] ++ L'.take i' := by
          simp [List.take_succ_cons]
        have hstep := hgreedy' i' hi' z hz_er hnot'
        rw [htake, uncoveredAfter_append]
        simpa using hstep

/-- Generalized `lem:cover-to-pseudo-cover` (`main.tex:519-524`): for any finite graph `G`,
$k \ge 1$, and cover `Z` of `W` with $|Z| \le k$, there is an ordering `L` of `Z` and a prefix
length $m \le |Z|$ such that `L.take m` is a pseudo-cover of `W` with parameters
$(1/k, \ell(k), q(k), k)$. -/
theorem exists_ordering_pseudoCover_of_cover_le [Finite V] {G : SimpleGraph V} {k : ℕ}
    {W Z : Set V} (hk : 1 ≤ k) (hZcard : Z.ncard ≤ k) (hZcov : IsCover G Z W) :
    ∃ (L : List V) (m : ℕ), L.Nodup ∧ L.length = Z.ncard ∧ (∀ z, z ∈ L ↔ z ∈ Z) ∧
      m ≤ L.length ∧
      IsPseudoCover G ((k : ℝ)⁻¹) (paramEll k) (paramQ k) k W (L.take m) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Zf : Finset V := Z.toFinset
  have hZf_card : Zf.card = Z.ncard := (Set.ncard_eq_toFinset_card' Z).symm
  obtain ⟨L, hnd, hlen, hmem, hgreedy⟩ := exists_greedy_ordering G Zf W
  have hmemZ : ∀ z, z ∈ L ↔ z ∈ Z := fun z ↦ (hmem z).trans Set.mem_toFinset
  have hlenZ : L.length = Z.ncard := hlen.trans hZf_card
  -- Set of valid prefix lengths `m ≤ L.length`.
  let goodSet : Finset ℕ := (Finset.range (L.length + 1)).filter fun m ↦
    ∀ (i : ℕ) (hi : i < m),
      ∀ (hiL : i < L.length),
        let Wprev := uncoveredAfter G W (L.take i)
        IsAlphaStrong G ((k : ℝ)⁻¹) Wprev (L[i]'hiL) ∧
          paramEll k ≤ (closedNeighborSet G (L[i]'hiL) ∩ Wprev).ncard
  have h0_mem : 0 ∈ goodSet := by
    simp only [goodSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.zero_lt_succ _, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
  let m : ℕ := goodSet.max' ⟨0, h0_mem⟩
  have hm_mem : m ∈ goodSet := Finset.max'_mem goodSet ⟨0, h0_mem⟩
  have hm_le : m ≤ L.length := by
    have hlt := (Finset.mem_filter.mp hm_mem).1
    rw [Finset.mem_range] at hlt
    omega
  have hm_prop : ∀ (i : ℕ) (hi : i < m) (hiL : i < L.length),
      let Wprev := uncoveredAfter G W (L.take i)
      IsAlphaStrong G ((k : ℝ)⁻¹) Wprev (L[i]'hiL) ∧
        paramEll k ≤ (closedNeighborSet G (L[i]'hiL) ∩ Wprev).ncard :=
    (Finset.mem_filter.mp hm_mem).2
  refine ⟨L, m, hnd, hlenZ, hmemZ, hm_le, ?_⟩
  rw [isPseudoCover_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- Show `(uncoveredAfter G W (L.take m)).ncard ≤ paramQ k`.
    let W' := uncoveredAfter G W (L.take m)
    by_cases hmeq : m = L.length
    · have htake : L.take m = L := by rw [hmeq, List.take_length]
      have hemp : W' = ∅ := by
        ext x
        simp only [W', htake, mem_uncoveredAfter_iff, Set.mem_empty_iff_false, iff_false, not_and,
          not_not]
        intro hxW
        have hcov := isCover_iff.mp hZcov x hxW
        rw [mem_setClosedNeighborSet_iff]
        rcases hcov with hxZ | ⟨z, hzZ, hzx⟩
        · exact Or.inl ((hmemZ x).mpr hxZ)
        · exact Or.inr ⟨z, (hmemZ z).mpr hzZ, hzx⟩
      change W'.ncard ≤ paramQ k
      rw [hemp, Set.ncard_empty]
      exact Nat.zero_le _
    · have hm_lt : m < L.length := lt_of_le_of_ne hm_le hmeq
      -- Remaining cover `Zrem = {z ∈ Zf | ∀ j < m, L[j] ≠ z}` covers `W'`.
      let Zrem : Finset V := Zf.filter fun z ↦
        ∀ j : ℕ, (hj : j < m) → L[j]'(hj.trans hm_lt) ≠ z
      have hW'_sub : W' ⊆ ⋃ z ∈ (Zrem : Set V), closedNeighborSet G z ∩ W' := by
        intro x hxW'
        have hxW : x ∈ W := (mem_uncoveredAfter_iff.mp hxW').1
        have hxNot : x ∉ setClosedNeighborSet G {v | v ∈ L.take m} :=
          (mem_uncoveredAfter_iff.mp hxW').2
        have hcov := isCover_iff.mp hZcov x hxW
        have hex_z : ∃ z ∈ Z, x ∈ closedNeighborSet G z := by
          rcases hcov with hxZ | ⟨z, hzZ, hzx⟩
          · exact ⟨x, hxZ, mem_closedNeighborSet.mpr (Or.inl rfl)⟩
          · exact ⟨z, hzZ, mem_closedNeighborSet.mpr (Or.inr hzx)⟩
        obtain ⟨z, hzZ, hxz⟩ := hex_z
        have hz_rem : z ∈ Zrem := by
          refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hzZ, fun j hj heq ↦ ?_⟩
          have hz_in_take : z ∈ L.take m := by
            have hj_take : j < (L.take m).length := by rw [List.length_take]; omega
            have hget : (L.take m)[j]'hj_take = z := by rw [List.getElem_take, heq]
            rw [← hget]
            exact List.getElem_mem hj_take
          rw [mem_setClosedNeighborSet_iff] at hxNot
          rcases mem_closedNeighborSet.mp hxz with rfl | hzx
          · exact hxNot (Or.inl hz_in_take)
          · exact hxNot (Or.inr ⟨z, hz_in_take, hzx⟩)
        exact Set.mem_biUnion hz_rem ⟨hxz, hxW'⟩
      -- Every `z ∈ Zrem` covers at most as many vertices of `W'` as `L[m]`.
      have hmax_m : ∀ z ∈ Zrem,
          (closedNeighborSet G z ∩ W').ncard ≤
            (closedNeighborSet G (L[m]'hm_lt) ∩ W').ncard := by
        intro z hz
        have hz' := Finset.mem_filter.mp hz
        exact hgreedy m hm_lt z hz'.1 hz'.2
      have hW'_le_sum : W'.ncard ≤ ∑ z ∈ Zrem, (closedNeighborSet G z ∩ W').ncard := by
        have h1 : W'.ncard ≤ (⋃ z ∈ (Zrem : Set V), closedNeighborSet G z ∩ W').ncard :=
          Set.ncard_le_ncard hW'_sub (Set.toFinite _)
        have h2 : (⋃ z ∈ (Zrem : Set V), closedNeighborSet G z ∩ W').ncard ≤
            ∑ z ∈ Zrem, (closedNeighborSet G z ∩ W').ncard := by
          have hfin : ∀ S : Finset V,
              (⋃ z ∈ (S : Set V), closedNeighborSet G z ∩ W').ncard ≤
                ∑ z ∈ S, (closedNeighborSet G z ∩ W').ncard := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | @insert a s ha ihs =>
              rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
              exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ihs _)
          exact hfin Zrem
        exact h1.trans h2
      have hW'_le_mul : W'.ncard ≤ k * (closedNeighborSet G (L[m]'hm_lt) ∩ W').ncard := by
        have hsum_le : ∑ z ∈ Zrem, (closedNeighborSet G z ∩ W').ncard ≤
            Zrem.card * (closedNeighborSet G (L[m]'hm_lt) ∩ W').ncard := by
          calc ∑ z ∈ Zrem, (closedNeighborSet G z ∩ W').ncard
              ≤ ∑ _z ∈ Zrem, (closedNeighborSet G (L[m]'hm_lt) ∩ W').ncard :=
                Finset.sum_le_sum hmax_m
            _ = Zrem.card * (closedNeighborSet G (L[m]'hm_lt) ∩ W').ncard := by
                rw [Finset.sum_const, smul_eq_mul]
        have hZrem_le : Zrem.card ≤ k :=
          (Finset.card_filter_le _ _).trans (hZf_card.le.trans hZcard)
        exact hW'_le_sum.trans (hsum_le.trans (Nat.mul_le_mul_right _ hZrem_le))
      -- Therefore `L[m]` is `(1/k)`-strong for `W'`.
      have hstrong_m : IsAlphaStrong G ((k : ℝ)⁻¹) W' (L[m]'hm_lt) := by
        rw [isAlphaStrong_iff]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hcast : (W'.ncard : ℝ) ≤
            (k : ℝ) * ((closedNeighborSet G (L[m]'hm_lt) ∩ W').ncard : ℝ) := by
          exact_mod_cast hW'_le_mul
        rw [inv_mul_le_iff₀ hk_pos]
        exact hcast
      -- By maximality of `m`, `L[m]` must fail the `≥ paramEll k` threshold.
      have hlt_ell : (closedNeighborSet G (L[m]'hm_lt) ∩ W').ncard < paramEll k := by
        by_contra hge
        push Not at hge
        have hm1_mem : m + 1 ∈ goodSet := by
          simp only [goodSet, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, fun i hi hiL ↦ ?_⟩
          by_cases him : i < m
          · exact hm_prop i him hiL
          · have heq : i = m := by omega
            subst heq
            exact ⟨hstrong_m, hge⟩
        have hle_m : m + 1 ≤ m := Finset.le_max' goodSet (m + 1) hm1_mem
        omega
      rw [paramEll_eq] at hlt_ell
      rw [paramQ_eq]
      have hle_4k3 : (closedNeighborSet G (L[m]'hm_lt) ∩ W').ncard ≤ 4 * k ^ 3 := by omega
      calc W'.ncard
          ≤ k * (closedNeighborSet G (L[m]'hm_lt) ∩ W').ncard := hW'_le_mul
        _ ≤ k * (4 * k ^ 3) := Nat.mul_le_mul_left k hle_4k3
        _ = 4 * k ^ 4 := by ring
  · rw [List.length_take]
    omega
  · intro i hi
    have him : i < m := by
      rw [List.length_take] at hi
      omega
    have hiL : i < L.length := him.trans_le hm_le
    have htake : (L.take m).take i = L.take i := by
      rw [List.take_take, Nat.min_eq_left him.le]
    have hget : (L.take m)[i]'hi = L[i]'hiL := List.getElem_take
    simpa only [htake, hget] using hm_prop i him hiL

/-- `lem:cover-to-pseudo-cover` (`main.tex:519-524`): if $|W| \ge q(k)$ and `Z` is a cover of `W`
of exact cardinality `k ≥ 1`, there exists an ordering `L` of `Z` and $m \le k$ such that
`L.take m` is a pseudo-cover of `W`. -/
theorem exists_ordering_pseudoCover_of_cover [Finite V] {G : SimpleGraph V} {k : ℕ}
    {W Z : Set V} (hk : 1 ≤ k) (_hW : paramQ k ≤ W.ncard) (hZcard : Z.ncard = k)
    (hZcov : IsCover G Z W) :
    ∃ (L : List V) (m : ℕ), L.Nodup ∧ L.length = k ∧ (∀ z, z ∈ L ↔ z ∈ Z) ∧
      m ≤ k ∧
      IsPseudoCover G ((k : ℝ)⁻¹) (paramEll k) (paramQ k) k W (L.take m) := by
  obtain ⟨L, m, hnd, hlen, hmem, hm_le, hpc⟩ :=
    exists_ordering_pseudoCover_of_cover_le hk hZcard.le hZcov
  exact ⟨L, m, hnd, hlen.trans hZcard, hmem, hm_le.trans (hlen.trans hZcard).le, hpc⟩

/-- Direct corollary of `exists_ordering_pseudoCover_of_cover_le`: any cover `Z` of `W` of size
at most `k ≥ 1` yields a pseudo-cover `L` of `W` whose entries all lie in `Z`. -/
theorem exists_pseudoCover_of_cover_le [Finite V] {G : SimpleGraph V} {k : ℕ}
    {W Z : Set V} (hk : 1 ≤ k) (hZcard : Z.ncard ≤ k) (hZcov : IsCover G Z W) :
    ∃ L : List V, L.Nodup ∧ (∀ z ∈ L, z ∈ Z) ∧
      IsPseudoCover G ((k : ℝ)⁻¹) (paramEll k) (paramQ k) k W L := by
  obtain ⟨L, m, hnd, _, hmem, _, hpc⟩ :=
    exists_ordering_pseudoCover_of_cover_le hk hZcard hZcov
  refine ⟨L.take m, hnd.take, fun z hz ↦ (hmem z).mp (List.mem_of_mem_take hz), hpc⟩

end CoverToPseudoCover

section NumHighDegree

variable {V : Type*}

/-- Greedy bipartite matching: if every vertex in `A` has at least `|A|` neighbors in `B`,
then `A` admits an injective matching into `B`. -/
private lemma exists_inj_adj_matching (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V)
    (hdeg : ∀ a ∈ A, A.card ≤ (B.filter (G.Adj a)).card) :
    ∃ f : V → V, (∀ a ∈ A, f a ∈ B ∧ G.Adj a (f a)) ∧ Set.InjOn f (A : Set V) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨id, fun _ h ↦ by simp at h, by simp⟩
  | @insert a s ha ih =>
    have hdeg_s : ∀ x ∈ s, s.card ≤ (B.filter (G.Adj x)).card := by
      intro x hx
      have h1 := hdeg x (Finset.mem_insert_of_mem hx)
      rw [Finset.card_insert_of_notMem ha] at h1
      omega
    obtain ⟨f, hf_spec, hf_inj⟩ := ih hdeg_s
    have hcard_a := hdeg a (Finset.mem_insert_self a s)
    rw [Finset.card_insert_of_notMem ha] at hcard_a
    have hrem_ne : ((B.filter (G.Adj a)) \ (s.image f)).Nonempty := by
      have h1 : (B.filter (G.Adj a)).card - (s.image f).card ≤
          ((B.filter (G.Adj a)) \ (s.image f)).card := Finset.le_card_sdiff _ _
      have h2 : (s.image f).card ≤ s.card := Finset.card_image_le
      exact Finset.card_pos.mp (by omega)
    obtain ⟨b, hb⟩ := hrem_ne
    have hbB : b ∈ B ∧ G.Adj a b := Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1
    have hb_not_img : b ∉ s.image f := (Finset.mem_sdiff.mp hb).2
    refine ⟨fun x ↦ if x = a then b else f x, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · simp [hbB]
      · have hxa : x ≠ a := fun h ↦ ha (h ▸ hxs)
        simp [hxa, hf_spec x hxs]
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with hxa | hxs <;> rcases hy with hya | hys
      · exact hxa.trans hya.symm
      · have hyne : y ≠ a := fun h ↦ ha (h ▸ hys)
        simp only [hxa, ite_true, hyne, ite_false] at hxy
        exact absurd (Finset.mem_image.mpr ⟨y, hys, hxy.symm⟩) hb_not_img
      · have hxne : x ≠ a := fun h ↦ ha (h ▸ hxs)
        simp only [hxne, ite_false, hya, ite_true] at hxy
        exact absurd (Finset.mem_image.mpr ⟨x, hxs, hxy⟩) hb_not_img
      · have hxne : x ≠ a := fun h ↦ ha (h ▸ hxs)
        have hyne : y ≠ a := fun h ↦ ha (h ▸ hys)
        simp only [hxne, hyne, ite_false] at hxy
        exact hf_inj hxs hys hxy

/-- `lem:num-high-degree` (`main.tex:560-564`): for any finite graph `G ≠ ⊥`
(so $\nabla_1(G) \ge 1/2$), $\alpha > 0$, and $W \subseteq V(G)$ with
$|W| \ge 8\nabla_1(G) / \alpha^2$, at most $4\nabla_1(G) / \alpha$ vertices are
$\alpha$-strong for `W`. -/
theorem card_alphaStrong_le [Finite V] {G : SimpleGraph V} {α : ℝ} {W : Set V}
    (hG : G ≠ ⊥) (hα : 0 < α) (hW : 8 * grad G 1 / α ^ 2 ≤ (W.ncard : ℝ)) :
    (({z : V | IsAlphaStrong G α W z} : Set V).ncard : ℝ) ≤ 4 * grad G 1 / α := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hgrad_half : (1 : ℝ) / 2 ≤ grad G 1 := half_le_grad_of_ne_bot hG 1
  have hWpos_real : (0 : ℝ) < (W.ncard : ℝ) := by
    have hpos : (0 : ℝ) < 8 * grad G 1 / α ^ 2 := by positivity
    linarith
  have hWpos : 0 < W.ncard := by exact_mod_cast hWpos_real
  -- Case 1: `α > 1` — no vertex can cover more than `|W|` vertices of `W`.
  by_cases hα1 : 1 < α
  · have hemp : ({z : V | IsAlphaStrong G α W z} : Set V) = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, isAlphaStrong_iff, not_le]
      have hle : ((closedNeighborSet G z ∩ W).ncard : ℝ) ≤ (W.ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite W)
      have hlt : (W.ncard : ℝ) < α * (W.ncard : ℝ) := by nlinarith
      linarith
    rw [hemp, Set.ncard_empty, Nat.cast_zero]
    positivity
  -- Case 2: `0 < α ≤ 1`.
  push Not at hα1
  let x : ℝ := 4 * grad G 1 / α
  have hx_ge2 : (2 : ℝ) ≤ x := by
    dsimp only [x]
    rw [le_div_iff₀ hα]
    linarith
  have hαW_ge : 2 * x ≤ α * (W.ncard : ℝ) := by
    have h1 : 8 * grad G 1 / α ≤ α * (W.ncard : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left hW hα.le
      have heq : α * (8 * grad G 1 / α ^ 2) = 8 * grad G 1 / α := by
        field_simp [hα.ne']
      linarith
    have heq : 2 * x = 8 * grad G 1 / α := by
      dsimp only [x]
      ring
    linarith
  by_contra hgt
  push Not at hgt
  -- Pick `c = ⌊x⌋ + 1` distinct `α`-strong vertices.
  let c : ℕ := Nat.floor x + 1
  have hx_lt_c : x < (c : ℝ) := by
    dsimp only [c]
    push_cast
    exact Nat.lt_floor_add_one x
  have hc_le_x1 : (c : ℝ) ≤ x + 1 := by
    dsimp only [c]
    push_cast
    linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ x)]
  have hc_le_32x : (c : ℝ) ≤ 3 / 2 * x := by linarith
  have hc_le_34aW : (c : ℝ) ≤ 3 / 4 * (α * (W.ncard : ℝ)) := by linarith
  have hc_le_strong : c ≤ ({z : V | IsAlphaStrong G α W z} : Set V).ncard := by
    have hfloor_lt : Nat.floor x < ({z : V | IsAlphaStrong G α W z} : Set V).ncard := by
      have h1 : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (by linarith)
      have h2 : (Nat.floor x : ℝ) < (({z : V | IsAlphaStrong G α W z} : Set V).ncard : ℝ) :=
        lt_of_le_of_lt h1 hgt
      exact_mod_cast h2
    omega
  obtain ⟨Cset, hCsub, hCcard⟩ := Set.exists_subset_card_eq hc_le_strong
  let Wf : Finset V := W.toFinset
  let Cf : Finset V := Cset.toFinset
  have hWf_card : Wf.card = W.ncard := (Set.ncard_eq_toFinset_card' W).symm
  have hCf_card : Cf.card = c := (Set.ncard_eq_toFinset_card' Cset).symm.trans hCcard
  let Cin : Finset V := Cf ∩ Wf
  let Cout : Finset V := Cf \ Wf
  have hCsplit : Cin.card + Cout.card = c := by
    rw [← hCf_card]
    have h1 := Finset.card_sdiff_add_card_inter Cf Wf
    change Cout.card + Cin.card = Cf.card at h1
    omega
  -- Every `a ∈ Cout` has at least `Cout.card` neighbors in `Wf \ Cin`.
  have hdeg_out : ∀ a ∈ Cout, Cout.card ≤ ((Wf \ Cin).filter (G.Adj a)).card := by
    intro a ha
    have haC : a ∈ Cset := Set.mem_toFinset.mp (Finset.mem_sdiff.mp ha).1
    have haNotW : a ∉ W := fun h ↦ (Finset.mem_sdiff.mp ha).2 (Set.mem_toFinset.mpr h)
    have haStrong : IsAlphaStrong G α W a := hCsub haC
    rw [isAlphaStrong_iff] at haStrong
    -- `closedNeighborSet G a ∩ W = (Wf.filter (G.Adj a) : Set V)` because `a ∉ W`.
    have hfilt_eq : (Wf.filter (G.Adj a) : Set V) = closedNeighborSet G a ∩ W := by
      ext w
      simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_toFinset, Set.mem_inter_iff,
        mem_closedNeighborSet, Wf]
      constructor
      · rintro ⟨hwW, hadj⟩
        exact ⟨Or.inr hadj, hwW⟩
      · rintro ⟨rfl | hadj, hwW⟩
        · exact absurd hwW haNotW
        · exact ⟨hwW, hadj⟩
    have hfilt_card : (Wf.filter (G.Adj a)).card = (closedNeighborSet G a ∩ W).ncard := by
      rw [← Set.ncard_coe_finset, hfilt_eq]
    have hsub_sdiff : (Wf.filter (G.Adj a)) \ Cin ⊆ (Wf \ Cin).filter (G.Adj a) := by
      intro w hw
      have hw1 := Finset.mem_sdiff.mp hw
      have hw2 := Finset.mem_filter.mp hw1.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw2.1, hw1.2⟩, hw2.2⟩
    have hle1 : (Wf.filter (G.Adj a)).card - Cin.card ≤ ((Wf \ Cin).filter (G.Adj a)).card :=
      (Finset.le_card_sdiff Cin (Wf.filter (G.Adj a))).trans (Finset.card_le_card hsub_sdiff)
    have hc_le_a : c ≤ (closedNeighborSet G a ∩ W).ncard := by
      have h1 : (c : ℝ) ≤ ((closedNeighborSet G a ∩ W).ncard : ℝ) := by linarith
      exact_mod_cast h1
    omega
  obtain ⟨matchW, hmatch_spec, hmatch_inj⟩ := exists_inj_adj_matching G Cout (Wf \ Cin) hdeg_out
  -- Build a `1`-shallow minor `H` on `Wf` by merging each `a ∈ Cout` into its matched `matchW a`.
  let matchedW : Finset V := Cout.image matchW
  have hmatched_sub : matchedW ⊆ Wf \ Cin := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
    exact (hmatch_spec a ha).1
  have hmatched_disj : Disjoint Cin matchedW :=
    Finset.disjoint_of_subset_right hmatched_sub Finset.disjoint_sdiff
  have hmatched_card : matchedW.card = Cout.card :=
    Finset.card_image_of_injOn hmatch_inj
  -- Branch set `B w`: `{w, a}` if `w = matchW a` for some `a ∈ Cout`, else `{w}`.
  let B : Wf → Set V := fun w ↦
    if h : ∃ a ∈ Cout, matchW a = w.1 then {w.1, h.choose} else {w.1}
  have hw_mem_B : ∀ w : Wf, w.1 ∈ B w := by
    intro w
    dsimp only [B]
    split_ifs <;> simp
  have hB_match : ∀ a ∈ Cout, ∀ w : Wf, matchW a = w.1 → a ∈ B w := by
    intro a ha w hw
    have hex : ∃ a' ∈ Cout, matchW a' = w.1 := ⟨a, ha, hw⟩
    have hBeq : B w = {w.1, hex.choose} := by
      dsimp only [B]
      simp [hex]
    rw [hBeq]
    have heq : hex.choose = a := hmatch_inj hex.choose_spec.1 ha (hex.choose_spec.2.trans hw.symm)
    rw [heq]
    simp
  -- Induced `1`-shallow minor `H` on `Wf`: edges correspond to `G`-edges across `B u` and `B v`.
  let H : SimpleGraph Wf :=
    { Adj := fun u v ↦ u ≠ v ∧ ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y
      symm := ⟨fun u v ⟨hne, x, hx, y, hy, hxy⟩ ↦ ⟨hne.symm, y, hy, x, hx, hxy.symm⟩⟩
      loopless := ⟨fun u ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hModel : IsShallowMinorModel 1 H G B := by
    rw [isShallowMinorModel_one_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro w
      refine ⟨w.1, hw_mem_B w, fun y hy ↦ ?_⟩
      dsimp only [B] at hy
      split_ifs at hy with hex
      · rcases hy with rfl | rfl
        · exact mem_closedNeighborSet.mpr (Or.inl rfl)
        · have hadj := (hmatch_spec hex.choose hex.choose_spec.1).2
          rw [hex.choose_spec.2] at hadj
          exact mem_closedNeighborSet.mpr (Or.inr hadj.symm)
      · rw [Set.mem_singleton_iff] at hy
        exact mem_closedNeighborSet.mpr (Or.inl hy)
    · intro u v hne
      rw [Set.disjoint_left]
      intro y hyu hyv
      have hmem_case : ∀ z : Wf, y ∈ B z →
          y = z.1 ∨ ∃ a ∈ Cout, matchW a = z.1 ∧ y = a := by
        intro z hyz
        dsimp only [B] at hyz
        split_ifs at hyz with hex
        · rcases hyz with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, rfl⟩
        · exact Or.inl (Set.mem_singleton_iff.mp hyz)
      rcases hmem_case u hyu with rfl | ⟨a₁, ha₁, hm₁, rfl⟩ <;>
        rcases hmem_case v hyv with h2 | ⟨a₂, ha₂, hm₂, h2⟩
      · exact hne (Subtype.ext h2)
      · exact (Finset.mem_sdiff.mp ha₂).2 (h2 ▸ u.2)
      · exact (Finset.mem_sdiff.mp ha₁).2 (h2.symm ▸ v.2)
      · subst h2
        exact hne (Subtype.ext (hm₁.symm.trans hm₂))
    · intro u v huv
      exact huv.2
  have hH_le : (H.edgeSet.ncard : ℝ) ≤ grad G 1 * (Nat.card Wf : ℝ) :=
    edgeSet_ncard_le_grad_mul (isShallowMinor_iff.mpr ⟨B, hModel⟩)
  -- Lower bound `|E(H)|` by counting edges between `S = Cin ∪ matchedW` and `Wf \ S`.
  let S : Finset V := Cin ∪ matchedW
  have hS_sub : S ⊆ Wf :=
    Finset.union_subset Finset.inter_subset_right (hmatched_sub.trans Finset.sdiff_subset)
  have hS_card : S.card = c := by
    rw [Finset.card_union_of_disjoint hmatched_disj, hmatched_card, hCsplit]
  -- For each `s ∈ S`, pick its `α`-strong witness `u(s) ∈ B ⟨s, _⟩`.
  have hu_wit : ∀ s : V, s ∈ S → ∃ u : V, IsAlphaStrong G α W u ∧
      (∀ hs : s ∈ Wf, u ∈ B ⟨s, hs⟩) := by
    intro s hs
    rcases Finset.mem_union.mp hs with hsin | hsmat
    · refine ⟨s, hCsub (Set.mem_toFinset.mp (Finset.mem_inter.mp hsin).1),
        fun hsW ↦ hw_mem_B ⟨s, hsW⟩⟩
    · rcases Finset.mem_image.mp hsmat with ⟨a, ha, rfl⟩
      refine ⟨a, hCsub (Set.mem_toFinset.mp (Finset.mem_sdiff.mp ha).1),
        fun hsW ↦ hB_match a ha ⟨matchW a, hsW⟩ rfl⟩
  choose uWit huStrong huMem using hu_wit
  -- Count pairs `(s, y)` with `s ∈ S`, `y ∈ Wf \ S`, and `H.Adj ⟨s, _⟩ ⟨y, _⟩`.
  let pairs : Finset (V × V) :=
    S.attach.biUnion fun s ↦
      ((Wf \ S).filter fun y ↦ y ∈ closedNeighborSet G (uWit s.1 s.2)).map
        ⟨fun y ↦ (s.1, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hpairs_card : pairs.card =
      ∑ s ∈ S.attach, ((Wf \ S).filter fun y ↦ y ∈ closedNeighborSet G (uWit s.1 s.2)).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun s _ ↦ Finset.card_map _
    · intro s₁ _ s₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_map.mp hp1 with ⟨y₁, _, rfl⟩
      rcases Finset.mem_map.mp hp2 with ⟨y₂, _, h2⟩
      exact hne (Subtype.ext (Prod.mk.inj h2).1.symm)
  -- Map each pair `(s, y) ∈ pairs` injectively into `H.edgeFinset`.
  have hpairs_to_edge : ∀ p ∈ pairs,
      ∃ e ∈ H.edgeFinset, ∃ (hs : p.1 ∈ Wf) (hy : p.2 ∈ Wf), e = s(⟨p.1, hs⟩, ⟨p.2, hy⟩) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨s, _, hp'⟩
    rcases Finset.mem_map.mp hp' with ⟨y, hy, rfl⟩
    have hy' := Finset.mem_filter.mp hy
    have hyW : y ∈ Wf := (Finset.mem_sdiff.mp hy'.1).1
    have hyNotS : y ∉ S := (Finset.mem_sdiff.mp hy'.1).2
    have hsW : s.1 ∈ Wf := hS_sub s.2
    have hne : (⟨s.1, hsW⟩ : Wf) ≠ ⟨y, hyW⟩ := fun h ↦ by
      have hval : s.1 = y := congrArg (Subtype.val : Wf → V) h
      exact hyNotS (hval ▸ s.2)
    have hadj_u_y : G.Adj (uWit s.1 s.2) y := by
      rcases mem_closedNeighborSet.mp hy'.2 with heq | hadj
      · -- `y = uWit s.1 s.2` is impossible because `y ∈ Wf \ S` while `uWit s.1 s.2 ∈ S ∪ Cout`.
        exfalso
        have hu_in_B : uWit s.1 s.2 ∈ B ⟨s.1, hsW⟩ := huMem s.1 s.2 hsW
        dsimp only [B] at hu_in_B
        split_ifs at hu_in_B with hex
        · rcases hu_in_B with h1 | h1
          · exact hyNotS ((heq.trans h1) ▸ s.2)
          · exact (Finset.mem_sdiff.mp hex.choose_spec.1).2 ((heq.trans h1) ▸ hyW)
        · rw [Set.mem_singleton_iff] at hu_in_B
          exact hyNotS ((heq.trans hu_in_B) ▸ s.2)
      · exact hadj
    refine ⟨s(⟨s.1, hsW⟩, ⟨y, hyW⟩), ?_, hsW, hyW, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact ⟨hne, uWit s.1 s.2, huMem s.1 s.2 hsW, y, hw_mem_B ⟨y, hyW⟩, hadj_u_y⟩
  let toEdge : {p // p ∈ pairs} → Sym2 Wf := fun p ↦ (hpairs_to_edge p.1 p.2).choose
  have htoEdge_mem : ∀ p : {p // p ∈ pairs}, toEdge p ∈ H.edgeFinset :=
    fun p ↦ (hpairs_to_edge p.1 p.2).choose_spec.1
  have htoEdge_inj : Function.Injective toEdge := by
    intro p₁ p₂ heq
    obtain ⟨_, hs₁, hy₁, h1⟩ := (hpairs_to_edge p₁.1 p₁.2).choose_spec
    obtain ⟨_, hs₂, hy₂, h2⟩ := (hpairs_to_edge p₂.1 p₂.2).choose_spec
    have hpair : s((⟨p₁.1.1, hs₁⟩ : Wf), ⟨p₁.1.2, hy₁⟩) = s(⟨p₂.1.1, hs₂⟩, ⟨p₂.1.2, hy₂⟩) :=
      h1.symm.trans (heq.trans h2)
    have hp1_S : p₁.1.1 ∈ S ∧ p₁.1.2 ∉ S := by
      rcases Finset.mem_biUnion.mp p₁.2 with ⟨s, _, hp'⟩
      rcases Finset.mem_map.mp hp' with ⟨y, hy, hpy⟩
      have := Prod.mk.inj hpy
      rw [← this.1, ← this.2]
      exact ⟨s.2, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2⟩
    have hp2_S : p₂.1.1 ∈ S ∧ p₂.1.2 ∉ S := by
      rcases Finset.mem_biUnion.mp p₂.2 with ⟨s, _, hp'⟩
      rcases Finset.mem_map.mp hp' with ⟨y, hy, hpy⟩
      have := Prod.mk.inj hpy
      rw [← this.1, ← this.2]
      exact ⟨s.2, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2⟩
    rw [Sym2.eq_iff] at hpair
    rcases hpair with ⟨ha, hb⟩ | ⟨ha, _⟩
    · apply Subtype.ext
      exact Prod.ext (congrArg Subtype.val ha) (congrArg Subtype.val hb)
    · exfalso
      have hval : p₁.1.1 = p₂.1.2 := congrArg Subtype.val ha
      exact hp2_S.2 (hval ▸ hp1_S.1)
  have hpairs_le_edges : pairs.card ≤ H.edgeSet.ncard := by
    have hsub : pairs.attach.image toEdge ⊆ H.edgeFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩
      exact htoEdge_mem p
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ htoEdge_inj, Finset.card_attach,
      ← Set.ncard_coe_finset H.edgeFinset, coe_edgeFinset] at h1
    exact h1
  -- Lower bound each term in `hpairs_card` by `α * |W| - c`.
  have hterm_ge : ∀ s : {s // s ∈ S},
      α * (W.ncard : ℝ) - (c : ℝ) ≤
        (((Wf \ S).filter fun y ↦ y ∈ closedNeighborSet G (uWit s.1 s.2)).card : ℝ) := by
    intro s
    have hstr := isAlphaStrong_iff.mp (huStrong s.1 s.2)
    have hfilt_eq : (Wf.filter fun y ↦ y ∈ closedNeighborSet G (uWit s.1 s.2) : Set V) =
        closedNeighborSet G (uWit s.1 s.2) ∩ W := by
      ext y
      simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_toFinset, Set.mem_inter_iff, Wf]
      exact and_comm
    have hfilt_card : (Wf.filter fun y ↦ y ∈ closedNeighborSet G (uWit s.1 s.2)).card =
        (closedNeighborSet G (uWit s.1 s.2) ∩ W).ncard := by
      rw [← Set.ncard_coe_finset, hfilt_eq]
    have hsub_sdiff : (Wf.filter fun y ↦ y ∈ closedNeighborSet G (uWit s.1 s.2)) \ S ⊆
        (Wf \ S).filter fun y ↦ y ∈ closedNeighborSet G (uWit s.1 s.2) := by
      intro y hy
      have hy1 := Finset.mem_sdiff.mp hy
      have hy2 := Finset.mem_filter.mp hy1.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy2.1, hy1.2⟩, hy2.2⟩
    have hnat : (closedNeighborSet G (uWit s.1 s.2) ∩ W).ncard ≤
        ((Wf \ S).filter fun y ↦ y ∈ closedNeighborSet G (uWit s.1 s.2)).card + c := by
      have h1 := (Finset.le_card_sdiff S
        (Wf.filter fun y ↦ y ∈ closedNeighborSet G (uWit s.1 s.2))).trans
        (Finset.card_le_card hsub_sdiff)
      rw [hfilt_card, hS_card] at h1
      omega
    have hcast : ((closedNeighborSet G (uWit s.1 s.2) ∩ W).ncard : ℝ) ≤
        (((Wf \ S).filter fun y ↦ y ∈ closedNeighborSet G (uWit s.1 s.2)).card : ℝ) + (c : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hsum_ge : (c : ℝ) * (α * (W.ncard : ℝ) - (c : ℝ)) ≤ (pairs.card : ℝ) := by
    rw [hpairs_card, Nat.cast_sum]
    have h1 : ∑ _s ∈ S.attach, (α * (W.ncard : ℝ) - (c : ℝ)) ≤
        ∑ s ∈ S.attach,
          (((Wf \ S).filter fun y ↦ y ∈ closedNeighborSet G (uWit s.1 s.2)).card : ℝ) :=
      Finset.sum_le_sum fun s _ ↦ hterm_ge s
    rw [Finset.sum_const, Finset.card_attach, hS_card, nsmul_eq_mul] at h1
    exact h1
  -- Final chain: `grad G 1 * |W| < c * (α|W| - c) ≤ |E(H)| ≤ grad G 1 * |W|`.
  have hcard_Wf : (Nat.card Wf : ℝ) = (W.ncard : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hWf_card]
  rw [hcard_Wf] at hH_le
  have hpairs_le_real : (pairs.card : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
    exact_mod_cast hpairs_le_edges
  have hquarter_pos : (0 : ℝ) < (1 / 4 : ℝ) * (α * (W.ncard : ℝ)) := by positivity
  have h1 : (c : ℝ) * ((1 / 4 : ℝ) * (α * (W.ncard : ℝ))) ≤
      (c : ℝ) * (α * (W.ncard : ℝ) - (c : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg c)
  have h2 : x * ((1 / 4 : ℝ) * (α * (W.ncard : ℝ))) <
      (c : ℝ) * ((1 / 4 : ℝ) * (α * (W.ncard : ℝ))) :=
    mul_lt_mul_of_pos_right hx_lt_c hquarter_pos
  have h3 : x * ((1 / 4 : ℝ) * (α * (W.ncard : ℝ))) = grad G 1 * (W.ncard : ℝ) := by
    dsimp only [x]
    field_simp [hα.ne']
  linarith

end NumHighDegree

section NumPseudoCovers

variable {V : Type*}

/-- Lists of length at most `k` over a finite type form a finite set. -/
private lemma finite_lists_length_le [Finite V] (k : ℕ) :
    ({L : List V | L.length ≤ k} : Set (List V)).Finite := by
  induction k with
  | zero =>
    have heq : ({L : List V | L.length ≤ 0} : Set (List V)) = {[]} := by
      ext L
      simp
    rw [heq]
    exact Set.finite_singleton []
  | succ k ih =>
    have hsub : ({L : List V | L.length ≤ k + 1} : Set (List V)) ⊆
        {[]} ∪ (fun p : V × List V ↦ p.1 :: p.2) ''
          ((Set.univ : Set V) ×ˢ {L : List V | L.length ≤ k}) := by
      intro L hL
      cases L with
      | nil => exact Or.inl rfl
      | cons a t =>
        refine Or.inr ⟨(a, t), ⟨Set.mem_univ a, ?_⟩, rfl⟩
        simp only [Set.mem_ofPred_eq, List.length_cons] at hL ⊢
        omega
    exact ((Set.finite_singleton []).union
      ((Set.finite_univ.prod ih).image _)).subset hsub

/-- Every `pseudoCoverSet` over a finite type is finite. -/
theorem finite_pseudoCoverSet [Finite V] (G : SimpleGraph V) (α : ℝ) (ℓ q k : ℕ) (W : Set V) :
    (pseudoCoverSet G α ℓ q k W).Finite :=
  (finite_lists_length_le k).subset fun _ hL ↦
    (isPseudoCover_iff.mp (mem_pseudoCoverSet_iff.mp hL)).2.1

/-- Valid pseudo-cover prefixes of exact length `m`. -/
private def validPseudoPrefixes (G : SimpleGraph V) (α : ℝ) (ℓ : ℕ) (W : Set V) (m : ℕ) :
    Set (List V) :=
  {L : List V | L.length = m ∧
    ∀ (i : ℕ) (hi : i < L.length),
      let Wprev := uncoveredAfter G W (L.take i)
      IsAlphaStrong G α Wprev (L[i]'hi) ∧
        ℓ ≤ (closedNeighborSet G (L[i]'hi) ∩ Wprev).ncard}

private lemma finite_validPseudoPrefixes [Finite V] (G : SimpleGraph V) (α : ℝ) (ℓ : ℕ)
    (W : Set V) (m : ℕ) : (validPseudoPrefixes G α ℓ W m).Finite :=
  (finite_lists_length_le m).subset fun _ hL ↦ hL.1.le

/-- Inductive step bounding the number of valid length-`m` prefixes by `M^m`. -/
private lemma card_validPseudoPrefixes_le [Finite V] {G : SimpleGraph V} {α : ℝ} {ℓ : ℕ}
    {W : Set V} (hG : G ≠ ⊥) (hα : 0 < α) (hℓ : 8 * grad G 1 / α ^ 2 ≤ (ℓ : ℝ)) (m : ℕ) :
    (validPseudoPrefixes G α ℓ W m).ncard ≤ (Nat.floor (4 * grad G 1 / α)) ^ m := by
  classical
  let M : ℕ := Nat.floor (4 * grad G 1 / α)
  induction m with
  | zero =>
    have hsub : validPseudoPrefixes G α ℓ W 0 ⊆ {[]} := by
      intro L hL
      exact Set.mem_singleton_iff.mpr (List.eq_nil_of_length_eq_zero hL.1)
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton [])).trans (by simp)
  | succ m ih =>
    let Sprev : Finset (List V) := (finite_validPseudoPrefixes G α ℓ W m).toFinset
    have hSprev_card : Sprev.card = (validPseudoPrefixes G α ℓ W m).ncard := by
      rw [Set.ncard_eq_toFinset_card _ (finite_validPseudoPrefixes G α ℓ W m)]
    -- For each `L' ∈ Sprev`, the valid next vertices `u` form a subset of size `≤ M`.
    let nextVerts (L' : List V) : Set V :=
      {u : V |
        let W' := uncoveredAfter G W L'
        IsAlphaStrong G α W' u ∧ ℓ ≤ (closedNeighborSet G u ∩ W').ncard}
    have hnext_le : ∀ L' : List V, (nextVerts L').ncard ≤ M := by
      intro L'
      by_cases hne : (nextVerts L').Nonempty
      · obtain ⟨u₀, _, hu₀ℓ⟩ := hne
        have hW'_ge : (ℓ : ℝ) ≤ ((uncoveredAfter G W L').ncard : ℝ) := by
          have h1 : ℓ ≤ (uncoveredAfter G W L').ncard :=
            hu₀ℓ.trans (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _))
          exact_mod_cast h1
        have hstrong_le :=
          card_alphaStrong_le hG hα (hℓ.trans hW'_ge)
        have hsub : nextVerts L' ⊆ {u : V | IsAlphaStrong G α (uncoveredAfter G W L') u} :=
          fun _ hu ↦ hu.1
        have h1 : ((nextVerts L').ncard : ℝ) ≤ 4 * grad G 1 / α :=
          (by exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _) :
            ((nextVerts L').ncard : ℝ) ≤ _).trans hstrong_le
        exact Nat.le_floor h1
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
        exact Nat.zero_le M
    -- Every `L ∈ validPseudoPrefixes ... (m + 1)` splits uniquely as `L.dropLast ++ [L.getLast _]`.
    have hsub : validPseudoPrefixes G α ℓ W (m + 1) ⊆
        ⋃ L' ∈ (Sprev : Set (List V)), (fun u ↦ L' ++ [u]) '' nextVerts L' := by
      intro L hL
      have hLlen : L.length = m + 1 := hL.1
      have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega : 0 < L.length)
      let L' := L.dropLast
      let u := L.getLast hne
      have hL_eq : L' ++ [u] = L := List.dropLast_append_getLast hne
      have hL'_len : L'.length = m := by
        simp [L', hLlen]
      have hL'_mem : L' ∈ Sprev := by
        rw [Set.Finite.mem_toFinset]
        refine ⟨hL'_len, fun i hi ↦ ?_⟩
        have hiL : i < L.length := by omega
        have htake : L'.take i = L.take i := by
          rw [← hL_eq, List.take_append_of_le_length (by omega)]
        have hget : L'[i]'hi = L[i]'hiL := by
          have h1 : (L' ++ [u])[i]'(by rw [hL_eq]; exact hiL) = L'[i]'hi :=
            List.getElem_append_left hi
          simpa [hL_eq] using h1.symm
        simpa only [htake, hget] using hL.2 i hiL
      have hu_mem : u ∈ nextVerts L' := by
        have hmL : m < L.length := by omega
        have htake : L.take m = L' := by
          rw [← hL_eq, List.take_append_of_le_length (by omega), ← hL'_len, List.take_length]
        have hget : L[m]'hmL = u := by
          have h1 : (L' ++ [u])[m]'(by rw [hL_eq]; exact hmL) = u := by
            rw [List.getElem_append_right (by omega)]
            simp [hL'_len]
          simpa [hL_eq] using h1
        simpa only [nextVerts, Set.mem_ofPred_eq, htake, hget] using hL.2 m hmL
      exact Set.mem_biUnion hL'_mem ⟨u, hu_mem, hL_eq⟩
    have hcard_le : (validPseudoPrefixes G α ℓ W (m + 1)).ncard ≤
        ∑ L' ∈ Sprev, ((fun u ↦ L' ++ [u]) '' nextVerts L').ncard := by
      have h1 : (validPseudoPrefixes G α ℓ W (m + 1)).ncard ≤
          (⋃ L' ∈ (Sprev : Set (List V)), (fun u ↦ L' ++ [u]) '' nextVerts L').ncard :=
        Set.ncard_le_ncard hsub
          (Sprev.finite_toSet.biUnion fun _ _ ↦ (Set.toFinite _).image _)
      have h2 : ∀ T : Finset (List V),
          (⋃ L' ∈ (T : Set (List V)), (fun u ↦ L' ++ [u]) '' nextVerts L').ncard ≤
            ∑ L' ∈ T, ((fun u ↦ L' ++ [u]) '' nextVerts L').ncard := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a s ha ihs =>
          rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
          exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ihs _)
      exact h1.trans (h2 Sprev)
    calc (validPseudoPrefixes G α ℓ W (m + 1)).ncard
        ≤ ∑ L' ∈ Sprev, ((fun u ↦ L' ++ [u]) '' nextVerts L').ncard := hcard_le
      _ ≤ ∑ L' ∈ Sprev, (nextVerts L').ncard :=
          Finset.sum_le_sum fun L' _ ↦ Set.ncard_image_le (Set.toFinite _)
      _ ≤ ∑ _L' ∈ Sprev, M := Finset.sum_le_sum fun L' _ ↦ hnext_le L'
      _ = Sprev.card * M := by rw [Finset.sum_const, smul_eq_mul]
      _ = (validPseudoPrefixes G α ℓ W m).ncard * M := by rw [hSprev_card]
      _ ≤ M ^ m * M := Nat.mul_le_mul_right M ih
      _ = M ^ (m + 1) := by rw [pow_succ]

/-- Geometric sum bound: for $M \ge 2$, $\sum_{m=0}^k M^m \le 2 M^k$. -/
private lemma sum_pow_le_two_mul_pow {M : ℕ} (hM : 2 ≤ M) (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), M ^ m ≤ 2 * M ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : 2 * M ^ k ≤ M ^ k * M := by
      rw [mul_comm (M ^ k) M]
      exact Nat.mul_le_mul_right (M ^ k) hM
    omega

/-- `lem:num-pseudo-covers` (`main.tex:579-581`): for any finite graph `G ≠ ⊥`, $0 < \alpha \le 1$,
and $\ell \ge 8\nabla_1(G) / \alpha^2$, the number of pseudo-covers of any set `W` is at most
$2(4\nabla_1(G)/\alpha)^k$. -/
theorem card_pseudoCovers_le [Finite V] {G : SimpleGraph V} {α : ℝ} {ℓ q k : ℕ} {W : Set V}
    (hG : G ≠ ⊥) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hℓ : 8 * grad G 1 / α ^ 2 ≤ (ℓ : ℝ)) :
    ((pseudoCoverSet G α ℓ q k W).ncard : ℝ) ≤ 2 * (4 * grad G 1 / α) ^ k := by
  classical
  let M : ℕ := Nat.floor (4 * grad G 1 / α)
  have hgrad_half : (1 : ℝ) / 2 ≤ grad G 1 := half_le_grad_of_ne_bot hG 1
  have hM_ge2 : 2 ≤ M := by
    apply Nat.le_floor
    push_cast
    rw [le_div_iff₀ hα0]
    linarith
  have hsub : pseudoCoverSet G α ℓ q k W ⊆
      ⋃ m ∈ (Finset.range (k + 1) : Set ℕ), validPseudoPrefixes G α ℓ W m := by
    intro L hL
    have hpc := isPseudoCover_iff.mp (mem_pseudoCoverSet_iff.mp hL)
    refine Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) ⟨rfl, hpc.2.2⟩
  have hcard_le : (pseudoCoverSet G α ℓ q k W).ncard ≤
      ∑ m ∈ Finset.range (k + 1), (validPseudoPrefixes G α ℓ W m).ncard := by
    have h1 : (pseudoCoverSet G α ℓ q k W).ncard ≤
        (⋃ m ∈ (Finset.range (k + 1) : Set ℕ), validPseudoPrefixes G α ℓ W m).ncard :=
      Set.ncard_le_ncard hsub
        ((Finset.range (k + 1)).finite_toSet.biUnion fun m _ ↦
          finite_validPseudoPrefixes G α ℓ W m)
    have h2 : ∀ T : Finset ℕ,
        (⋃ m ∈ (T : Set ℕ), validPseudoPrefixes G α ℓ W m).ncard ≤
          ∑ m ∈ T, (validPseudoPrefixes G α ℓ W m).ncard := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ihs =>
        rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ihs _)
    exact h1.trans (h2 (Finset.range (k + 1)))
  have hnat : (pseudoCoverSet G α ℓ q k W).ncard ≤ 2 * M ^ k := by
    calc (pseudoCoverSet G α ℓ q k W).ncard
        ≤ ∑ m ∈ Finset.range (k + 1), (validPseudoPrefixes G α ℓ W m).ncard := hcard_le
      _ ≤ ∑ m ∈ Finset.range (k + 1), M ^ m :=
          Finset.sum_le_sum fun m _ ↦ card_validPseudoPrefixes_le hG hα0 hℓ m
      _ ≤ 2 * M ^ k := sum_pow_le_two_mul_pow hM_ge2 k
  have hM_le : (M : ℝ) ≤ 4 * grad G 1 / α := Nat.floor_le (by positivity)
  have hcast : ((pseudoCoverSet G α ℓ q k W).ncard : ℝ) ≤ 2 * (M : ℝ) ^ k := by
    exact_mod_cast hnat
  have hpow : (M : ℝ) ^ k ≤ (4 * grad G 1 / α) ^ k :=
    pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le k
  linarith

/-- Arithmetic comparison used in `cor:nb-dominators` (`main.tex:593`) and `lem:small-D-hat`
(`main.tex:799-801`): for $k \ge 1$, $2 \cdot (2k (2k^2)^k) \le (2k)^{2k+1}$. -/
theorem two_mul_sharp_pseudoCover_bound_le {k : ℕ} (hk : 1 ≤ k) :
    2 * (2 * k * (2 * k ^ 2) ^ k) ≤ (2 * k) ^ (2 * k + 1) := by
  have h1 : 2 * (2 * k * (2 * k ^ 2) ^ k) = 2 ^ (k + 2) * k ^ (2 * k + 1) := by
    rw [mul_pow, ← pow_mul]
    ring
  have h2 : (2 * k) ^ (2 * k + 1) = 2 ^ (2 * k + 1) * k ^ (2 * k + 1) := mul_pow 2 k (2 * k + 1)
  rw [h1, h2]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

/-- `cor:nb-dominators`, part 1 (`main.tex:591-594`): for $k \ge 1$ with $2\nabla_1(G) \le k$
and $|N(v)| > \ell(k)$, $|\mathcal{T}(v)| \le 2(2k^2)^k$. -/
theorem card_pseudoCoversAt_le [Finite V] {G : SimpleGraph V} {k : ℕ} {v : V}
    (hk : 1 ≤ k) (hgrad : 2 * grad G 1 ≤ (k : ℝ))
    (hdeg : paramEll k < (G.neighborSet v).ncard) :
    (pseudoCoversAt G k v).ncard ≤ 2 * (2 * k ^ 2) ^ k := by
  have hG : G ≠ ⊥ := by
    intro hbot
    subst hbot
    have hemp : ((⊥ : SimpleGraph V).neighborSet v) = ∅ := by
      ext w
      simp
    rw [hemp, Set.ncard_empty] at hdeg
    have := one_le_paramEll k
    omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hα0 : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr hk_pos
  have hα1 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk)
  have hℓ : 8 * grad G 1 / ((k : ℝ)⁻¹) ^ 2 ≤ (paramEll k : ℝ) := by
    rw [paramEll_eq, inv_pow, div_inv_eq_mul]
    push_cast
    have hk2_nonneg : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
    nlinarith
  have hbound := card_pseudoCovers_le (q := paramQ k) (k := k) (W := G.neighborSet v)
    hG hα0 hα1 hℓ
  have h4grad : 4 * grad G 1 / (k : ℝ)⁻¹ ≤ (2 * k ^ 2 : ℝ) := by
    rw [div_inv_eq_mul]
    nlinarith
  have h4nonneg : (0 : ℝ) ≤ 4 * grad G 1 / (k : ℝ)⁻¹ := by
    have := grad_nonneg G 1
    positivity
  have hpow : (4 * grad G 1 / (k : ℝ)⁻¹) ^ k ≤ (2 * (k : ℝ) ^ 2) ^ k :=
    pow_le_pow_left₀ h4nonneg h4grad k
  have hEq : pseudoCoversAt G k v =
      pseudoCoverSet G ((k : ℝ)⁻¹) (paramEll k) (paramQ k) k (G.neighborSet v) := by
    ext L
    rw [mem_pseudoCoversAt_iff, mem_pseudoCoverSet_iff]
  have hreal : ((pseudoCoversAt G k v).ncard : ℝ) ≤ ((2 * (2 * k ^ 2) ^ k : ℕ) : ℝ) := by
    rw [hEq]
    push_cast
    linarith
  exact_mod_cast hreal

/-- `cor:nb-dominators`, sharp part 2 (`main.tex:591-594`): for $k \ge 1$ with
$2\nabla_1(G) \le k$, every vertex `v` (whether $|N(v)| > \ell(k)$ or not) satisfies
$|\mathcal{P}(v)| \le 2k(2k^2)^k$. -/
theorem card_pseudoCoverElemsAt_le_sharp [Finite V] {G : SimpleGraph V} {k : ℕ} {v : V}
    (hk : 1 ≤ k) (hgrad : 2 * grad G 1 ≤ (k : ℝ)) :
    (pseudoCoverElemsAt G k v).ncard ≤ 2 * k * (2 * k ^ 2) ^ k := by
  classical
  by_cases hdeg : paramEll k < (G.neighborSet v).ncard
  · have hEq : pseudoCoversAt G k v =
        pseudoCoverSet G ((k : ℝ)⁻¹) (paramEll k) (paramQ k) k (G.neighborSet v) := by
      ext L
      rw [mem_pseudoCoversAt_iff, mem_pseudoCoverSet_iff]
    let Tf : Finset (List V) := (finite_pseudoCoverSet G ((k : ℝ)⁻¹) (paramEll k) (paramQ k) k
      (G.neighborSet v)).toFinset
    have hTf_card : Tf.card = (pseudoCoversAt G k v).ncard := by
      rw [hEq, Set.ncard_eq_toFinset_card _
        (finite_pseudoCoverSet G ((k : ℝ)⁻¹) (paramEll k) (paramQ k) k (G.neighborSet v))]
    have hsub : pseudoCoverElemsAt G k v ⊆ ⋃ L ∈ (Tf : Set (List V)), {u : V | u ∈ L} := by
      intro u hu
      obtain ⟨_, L, hL, huL⟩ := mem_pseudoCoverElemsAt_iff.mp hu
      have hLTf : L ∈ Tf := (Set.Finite.mem_toFinset _).mpr (hEq ▸ hL)
      exact Set.mem_biUnion hLTf huL
    have hcard_le : (pseudoCoverElemsAt G k v).ncard ≤
        ∑ L ∈ Tf, ({u : V | u ∈ L} : Set V).ncard := by
      have h1 : (pseudoCoverElemsAt G k v).ncard ≤
          (⋃ L ∈ (Tf : Set (List V)), {u : V | u ∈ L}).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      have h2 : ∀ S : Finset (List V),
          (⋃ L ∈ (S : Set (List V)), {u : V | u ∈ L}).ncard ≤
            ∑ L ∈ S, ({u : V | u ∈ L} : Set V).ncard := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a s ha ihs =>
          rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
          exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ihs _)
      exact h1.trans (h2 Tf)
    have hL_le : ∀ L ∈ Tf, ({u : V | u ∈ L} : Set V).ncard ≤ k := by
      intro L hL
      have hpc : IsPseudoCover G ((k : ℝ)⁻¹) (paramEll k) (paramQ k) k (G.neighborSet v) L :=
        mem_pseudoCoverSet_iff.mp ((Set.Finite.mem_toFinset _).mp hL)
      have hset : ({u : V | u ∈ L} : Set V) = (L.toFinset : Set V) := by
        ext u
        simp
      rw [hset, Set.ncard_coe_finset]
      exact (List.toFinset_card_le L).trans (isPseudoCover_iff.mp hpc).2.1
    have hTbound := card_pseudoCoversAt_le hk hgrad hdeg
    calc (pseudoCoverElemsAt G k v).ncard
        ≤ ∑ L ∈ Tf, ({u : V | u ∈ L} : Set V).ncard := hcard_le
      _ ≤ ∑ _L ∈ Tf, k := Finset.sum_le_sum hL_le
      _ = Tf.card * k := by rw [Finset.sum_const, smul_eq_mul]
      _ = (pseudoCoversAt G k v).ncard * k := by rw [hTf_card]
      _ ≤ (2 * (2 * k ^ 2) ^ k) * k := Nat.mul_le_mul_right k hTbound
      _ = 2 * k * (2 * k ^ 2) ^ k := by ring
  · rw [pseudoCoverElemsAt_eq_empty_of_le (not_lt.mp hdeg), Set.ncard_empty]
    exact Nat.zero_le _

/-- `cor:nb-dominators`, part 2 (`main.tex:591-594`): for $k \ge 1$ with $2\nabla_1(G) \le k$,
every vertex `v` satisfies $|\mathcal{P}(v)| \le (2k)^{2k+1}$. -/
theorem card_pseudoCoverElemsAt_le [Finite V] {G : SimpleGraph V} {k : ℕ} {v : V}
    (hk : 1 ≤ k) (hgrad : 2 * grad G 1 ≤ (k : ℝ)) :
    (pseudoCoverElemsAt G k v).ncard ≤ (2 * k) ^ (2 * k + 1) := by
  have h1 := card_pseudoCoverElemsAt_le_sharp (v := v) hk hgrad
  have h2 := two_mul_sharp_pseudoCover_bound_le hk
  omega

end NumPseudoCovers

end Papers.arxiv_2012_02701
