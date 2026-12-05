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

public import Papers.arxiv_2012_02701.Algorithm
public import Papers.arxiv_2012_02701.CleaningRefutation

import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum

/-!
# Section 6 Approximation Ratio Refutation

Case-2 refutation of the Section 6 constant-factor approximation bound (`main.tex:894-900`)
for the 10-round deterministic `LOCAL` broadcast protocol `localDomProtocol`.

On the uniformly bounded-expansion connected graph family `cleaningCounterexample M`
($\nabla_r(G(M)) = 4$ for every $r \in \mathbb{N}$, exact integer $k = 2\nabla_1(G(M)) = 8$,
minimal biclique exclusion $t = 5 < k$, $D_1 = \emptyset$, and Lemma 2 holding for every
minimum dominating set), the 10-round output of `localDomProtocol 8 5` coincides with
$D_2 \cup D_3$ under every injective node labeling `uid : V → ℕ`, so its cardinality exceeds
$C \cdot \gamma(G)$ for every constant $C \in \mathbb{N}$ (and in particular exceeds the
claimed Section 6 approximation ratio).

## Main results

- `refute_algorithm_approx_ratio_unbounded`: for every constant $C \in \mathbb{N}$, there exists a
  connected graph from the $\nabla_r = 4$ bounded-expansion family satisfying all standing
  hypotheses on which `localDomProtocol k t` outputs a set strictly larger than $C \cdot \gamma(G)$
  for every injective node labeling `uid`.
- `refute_algorithm_approx_ratio`: instantiation at the paper's exact claimed Section 6
  approximation factor (`main.tex:894-900`).

## References

- S. Kublenz, S. Siebertz, A. Vigny, *Constant round distributed domination on graph classes with
  bounded expansion*, arXiv:2012.02701, Section 6 (`main.tex:894-900`).
-/

public section

namespace Papers.arxiv_2012_02701

open SimpleGraph

/-- Helper: when `badDomAllSet G (k : ℝ) = ∅`, the induced residual graph `G.induce {x | x ∉ D1}`
is isomorphic to `G`, so
`Subtype.val '' phase2Set (G.induce {x | x ∉ D1}) k t = phase2Set G k t`. -/
private lemma lift_phase2Set_eq_of_empty {V : Type*} [Finite V] (G : SimpleGraph V) (k t : ℕ)
    (hD1 : badDomAllSet G (k : ℝ) = ∅) :
    Subtype.val '' phase2Set (G.induce {x : V | x ∉ badDomAllSet G (k : ℝ)}) k t =
      phase2Set G k t := by
  let S : Set V := {x : V | x ∉ badDomAllSet G (k : ℝ)}
  have hS : ∀ x : V, x ∈ S := fun x ↦ by simp [S, hD1]
  let Grem := G.induce S
  let e : Grem ≃g G :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, hS x⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hnb_eq : ∀ u : {x : V // x ∈ S}, e '' Grem.neighborSet u = G.neighborSet (e u) := by
    intro u
    ext w
    simp only [Set.mem_image, mem_neighborSet, Subtype.exists]
    exact ⟨fun ⟨_, _, h, rfl⟩ ↦ h, fun h ↦ ⟨w, hS w, h, rfl⟩⟩
  have hunc_eq : ∀ (W : Set {x : V // x ∈ S}) (L : List {x : V // x ∈ S}),
      e '' uncoveredAfter Grem W L = uncoveredAfter G (e '' W) (L.map e) := by
    intro W L
    ext w
    simp only [Set.mem_image, mem_uncoveredAfter_iff, mem_setClosedNeighborSet_iff,
      Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨x, ⟨hxW, hnot⟩, rfl⟩
      refine ⟨⟨x, hxW, rfl⟩, ?_⟩
      rintro (⟨z, hzL, hzx⟩ | ⟨_, ⟨z, hzL, rfl⟩, hzx⟩)
      · exact hnot (Or.inl (e.injective hzx ▸ hzL))
      · exact hnot (Or.inr ⟨z, hzL, hzx⟩)
    · rintro ⟨⟨x, hxW, rfl⟩, hnot⟩
      refine ⟨x, ⟨hxW, ?_⟩, rfl⟩
      rintro (hxL | ⟨z, hzL, hzx⟩)
      · exact hnot (Or.inl ⟨x, hxL, rfl⟩)
      · exact hnot (Or.inr ⟨e z, ⟨z, hzL, rfl⟩, hzx⟩)
  have hcov_eq : ∀ (z : {x : V // x ∈ S}) (W : Set {x : V // x ∈ S}),
      e '' (closedNeighborSet Grem z ∩ W) = closedNeighborSet G (e z) ∩ (e '' W) := by
    intro z W
    ext w
    simp only [Set.mem_image, Set.mem_inter_iff, mem_closedNeighborSet]
    constructor
    · rintro ⟨x, ⟨rfl | hzx, hxW⟩, rfl⟩
      · exact ⟨Or.inl rfl, x, hxW, rfl⟩
      · exact ⟨Or.inr hzx, x, hxW, rfl⟩
    · rintro ⟨hzw, x, hxW, rfl⟩
      refine ⟨x, ⟨?_, hxW⟩, rfl⟩
      rcases hzw with h | h
      · exact Or.inl (e.injective h)
      · exact Or.inr h
  have hpc_iff : ∀ (u : {x : V // x ∈ S}) (L : List {x : V // x ∈ S}),
      IsPseudoCover Grem ((k : ℝ)⁻¹) (paramEll k) (paramQ k) k (Grem.neighborSet u) L ↔
      IsPseudoCover G ((k : ℝ)⁻¹) (paramEll k) (paramQ k) k (G.neighborSet (e u)) (L.map e) := by
    intro u L
    rw [isPseudoCover_iff, isPseudoCover_iff]
    constructor
    · rintro ⟨hrem, hlen, hstep⟩
      refine ⟨?_, by simpa using hlen, fun i hi' ↦ ?_⟩
      · rw [← hnb_eq u, ← hunc_eq, Set.ncard_image_of_injective _ e.injective]
        exact hrem
      · dsimp only
        have hi : i < L.length := by simpa using hi'
        have htake : (L.map e).take i = (L.take i).map e := List.map_take.symm
        have hget : (L.map e)[i]'hi' = e (L[i]'hi) := List.getElem_map e
        rw [htake, hget, ← hnb_eq u, ← hunc_eq, ← hcov_eq,
          Set.ncard_image_of_injective _ e.injective]
        have hs := hstep i hi
        dsimp only at hs
        refine ⟨?_, hs.2⟩
        rw [isAlphaStrong_iff, ← hcov_eq, Set.ncard_image_of_injective _ e.injective,
          Set.ncard_image_of_injective _ e.injective]
        exact isAlphaStrong_iff.mp hs.1
    · rintro ⟨hrem, hlen, hstep⟩
      refine ⟨?_, by simpa using hlen, fun i hi ↦ ?_⟩
      · rw [← hnb_eq u, ← hunc_eq, Set.ncard_image_of_injective _ e.injective] at hrem
        exact hrem
      · dsimp only
        have hi' : i < (L.map e).length := by simpa using hi
        have hs := hstep i hi'
        dsimp only at hs
        have htake : (L.map e).take i = (L.take i).map e := List.map_take.symm
        have hget : (L.map e)[i]'hi' = e (L[i]'hi) := List.getElem_map e
        rw [htake, hget, ← hnb_eq u, ← hunc_eq, ← hcov_eq,
          Set.ncard_image_of_injective _ e.injective] at hs
        refine ⟨?_, hs.2⟩
        rw [isAlphaStrong_iff]
        have hstr := isAlphaStrong_iff.mp hs.1
        rw [← hcov_eq, Set.ncard_image_of_injective _ e.injective,
          Set.ncard_image_of_injective _ e.injective] at hstr
        exact hstr
  have hP_iff : ∀ (u w : {x : V // x ∈ S}),
      w ∈ pseudoCoverElemsAt Grem k u ↔ e w ∈ pseudoCoverElemsAt G k (e u) := by
    intro u w
    rw [mem_pseudoCoverElemsAt_iff, mem_pseudoCoverElemsAt_iff, ← hnb_eq u,
      Set.ncard_image_of_injective _ e.injective]
    constructor
    · rintro ⟨hdeg, L, hL, hwL⟩
      exact ⟨hdeg, L.map e, mem_pseudoCoversAt_iff.mpr
        ((hpc_iff u L).mp (mem_pseudoCoversAt_iff.mp hL)),
        List.mem_map.mpr ⟨w, hwL, rfl⟩⟩
    · rintro ⟨hdeg, L', hL', hwL'⟩
      let L : List {x : V // x ∈ S} := L'.map e.symm
      have hLeq : L.map e = L' := by simp [L]
      refine ⟨hdeg, L, mem_pseudoCoversAt_iff.mpr
        ((hpc_iff u L).mpr (hLeq ▸ mem_pseudoCoversAt_iff.mp hL')), ?_⟩
      exact List.mem_map.mpr ⟨e w, hwL', e.symm_apply_apply w⟩
  have hinter_img : ∀ (L : List {x : V // x ∈ S}) (i : ℕ) (hi : i < L.length),
      (⋂ j : Fin (i + 1), G.neighborSet ((L.map e)[j.1]'(by simp; omega))) =
        e '' (⋂ j : Fin (i + 1), Grem.neighborSet (L[j.1]'(by omega))) := by
    intro L i hi
    ext w
    simp only [Set.mem_iInter, Set.mem_image, mem_neighborSet, List.getElem_map]
    constructor
    · intro hall
      exact ⟨e.symm w, fun j ↦ e.map_rel_iff.mp (by simpa using hall j), e.apply_symm_apply w⟩
    · rintro ⟨x, hall, rfl⟩ j
      exact hall j
  have hdom_iff : ∀ (v : {x : V // x ∈ S}) (L : List {x : V // x ∈ S}),
      IsDomSequence Grem k t v L ↔ IsDomSequence G k t (e v) (L.map e) := by
    intro v L
    rw [isDomSequence_iff_isDomSequenceEq, isDomSequence_iff_isDomSequenceEq,
      isDomSequenceEq_iff, isDomSequenceEq_iff]
    constructor
    · rintro ⟨hnd, h0, hv0, hP, hcard⟩
      refine ⟨(List.nodup_map_iff e.injective).mpr hnd, by simpa using h0,
        by rw [List.getElem_map e, hv0], fun i hi' ↦ ?_, fun i ↦ ?_⟩
      · have hi : i + 1 < L.length := by simpa using hi'
        rw [List.getElem_map e, List.getElem_map e]
        exact (hP_iff _ _).mp (hP i hi)
      · have hi : i.1 < L.length := by simpa using i.2
        rw [hinter_img L i.1 hi, Set.ncard_image_of_injective _ e.injective]
        exact hcard ⟨i.1, hi⟩
    · rintro ⟨hnd, h0, hv0, hP, hcard⟩
      have h0' : 0 < L.length := by simpa using h0
      refine ⟨(List.nodup_map_iff e.injective).mp hnd, h0', e.injective (by simpa using hv0),
        fun i hi ↦ ?_, fun i ↦ ?_⟩
      · have hi' : i + 1 < (L.map e).length := by simpa using hi
        have hp := hP i hi'
        rw [List.getElem_map e, List.getElem_map e] at hp
        exact (hP_iff _ _).mpr hp
      · have hc := hcard ⟨i.1, by simp [i.2]⟩
        rw [hinter_img L i.1 i.2, Set.ncard_image_of_injective _ e.injective] at hc
        exact hc
  have hmax_iff : ∀ (v : {x : V // x ∈ S}) (L : List {x : V // x ∈ S}),
      IsMaxDomSequence Grem k t v L ↔ IsMaxDomSequence G k t (e v) (L.map e) := by
    intro v L
    rw [isMaxDomSequence_iff, isMaxDomSequence_iff, hdom_iff v L]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun u h3 ↦ h2 (e.symm u) ((hdom_iff v (L ++ [e.symm u])).mpr ?_)⟩
      simpa [List.map_append] using h3
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun u h3 ↦
        h2 (e u) (by simpa [List.map_append] using (hdom_iff v (L ++ [u])).mp h3)⟩
  ext w
  simp only [Set.mem_image, mem_phase2Set_iff]
  constructor
  · rintro ⟨u, ⟨v, L, hmax, rfl⟩, rfl⟩
    refine ⟨e v, L.map e, (hmax_iff v L).mp hmax, ?_⟩
    exact List.getLast_map (by simp [List.ne_nil_of_length_pos hmax.length_pos])
  · rintro ⟨v, L', hmax', rfl⟩
    let L := L'.map e.symm
    have hLeq : L.map e = L' := by simp [L]
    have hmax : IsMaxDomSequence Grem k t (e.symm v) L :=
      (hmax_iff (e.symm v) L).mpr (by simpa [hLeq] using hmax')
    refine ⟨L.getLast (List.ne_nil_of_length_pos hmax.length_pos), ⟨e.symm v, L, hmax, rfl⟩, ?_⟩
    have h1 := List.getLast_map (f := (e : {x : V // x ∈ S} → V))
      (l := L) (by simp [List.ne_nil_of_length_pos hmax.length_pos])
    change e (L.getLast (List.ne_nil_of_length_pos hmax.length_pos)) = _
    simpa [hLeq] using h1.symm

private lemma refute_algorithm_approx_ratio_witness (C : ℕ) :
    let M : ℕ := max (domSeqBound 8 5 1) (C * 12 + 1)
    let G := cleaningCounterexample M
    G.Connected ∧
    (∀ r : ℕ, grad G r = 4) ∧
    ((8 : ℕ) : ℝ) = 2 * grad G 1 ∧
    5 < 8 ∧
    completeBipartiteGraph (Fin (5 - 1)) (Fin (5 - 1)) ⊑ G ∧
    ¬ completeBipartiteGraph (Fin 5) (Fin 5) ⊑ G ∧
    badDomAllSet G (2 * grad G 1) = ∅ ∧
    (∀ D : Set (CleaningVert M), G.IsDominatingSet D → D.ncard = dominationNumber G →
      (badDomFromSet G D (2 * grad G 1)).ncard ≤ 2 * dominationNumber G) ∧
    (∀ [G.LocallyFinite] (uid : CleaningVert M → ℕ), Function.Injective uid →
      C * dominationNumber G < {u | (localDomProtocol 8 5).run G uid 10 u = true}.ncard) := by
  classical
  intro M G
  have hM_bound : domSeqBound 8 5 1 ≤ M := le_max_left _ _
  have hM_C : C * 12 + 1 ≤ M := le_max_right _ _
  have hM13 : 13 ≤ M := by
    have : 13 ≤ domSeqBound 8 5 1 := by rw [domSeqBound_eq, paramQ_eq]; norm_num
    omega
  have : Fintype (CleaningVert M) := Fintype.ofFinite _
  have hD1_empty : badDomAllSet G ((8 : ℕ) : ℝ) = ∅ := by
    have h := cleaningCounterexample_badDomAllSet_empty M
    rw [cleaningCounterexample_grad_eq_four M 1] at h
    convert h using 2
    norm_num
  have hdom := (cleaningCounterexample_dominationNumber_bounds (M := M) (by omega)).2
  have hd3 := (cleaningCounterexample_uncovered_ge hM_bound).2
  refine ⟨cleaningCounterexample_connected (by omega),
    fun r ↦ cleaningCounterexample_grad_eq_four M r,
    by rw [cleaningCounterexample_grad_eq_four M 1]; norm_num,
    by omega,
    cleaningCounterexample_k44 (by omega),
    cleaningCounterexample_not_k55 M,
    cleaningCounterexample_badDomAllSet_empty M,
    fun D hDdom hDmin ↦ cleaningCounterexample_lemma2_holds hM13 hDdom hDmin,
    fun uid huid ↦ ?_⟩
  have hrun := localDomProtocol_run_eq G (k := 8) (t := 5) (by omega) (by omega)
    (cleaningCounterexample_not_k55 M) huid
  dsimp only at hrun
  rw [lift_phase2Set_eq_of_empty G 8 5 hD1_empty, hD1_empty, Set.empty_union] at hrun
  rw [hrun]
  have hsub : phase3Set G (phase2Set G 8 5) ⊆
      phase2Set G 8 5 ∪ phase3Set G (phase2Set G 8 5) := Set.subset_union_right
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hmul : C * dominationNumber G ≤ C * 12 := Nat.mul_le_mul_left C hdom
  change M ≤ (phase3Set G (phase2Set G 8 5)).ncard at hd3
  omega

/-- **Case-2 Refutation of Any Constant Approximation Ratio for the Section 6 Algorithm
(`main.tex:894-900`)**:
for **every** constant $C \in \mathbb{N}$, there exists a finite connected graph $G$ from the
uniformly bounded-expansion family $\nabla_r(G) = 4$ (with exact integer $k = 2\nabla_1(G) = 8$,
minimal biclique exclusion $t = 5 < k$, $D_1 = \emptyset$, and Lemma 2 holding on every minimum
dominating set) such that for **every** injective node labeling `uid : V → ℕ`, the 10-round
output of `localDomProtocol k t` exceeds $C \cdot \gamma(G)$. -/
theorem refute_algorithm_approx_ratio_unbounded (C : ℕ) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (_ : G.LocallyFinite) (k t : ℕ),
      G.Connected ∧
      (∀ r : ℕ, grad G r = 4) ∧
      (k : ℝ) = 2 * grad G 1 ∧
      t < k ∧
      completeBipartiteGraph (Fin (t - 1)) (Fin (t - 1)) ⊑ G ∧
      ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ G ∧
      badDomAllSet G (2 * grad G 1) = ∅ ∧
      (∀ D : Set V, G.IsDominatingSet D → D.ncard = dominationNumber G →
        (badDomFromSet G D (2 * grad G 1)).ncard ≤ 2 * dominationNumber G) ∧
      (∀ uid : V → ℕ, Function.Injective uid →
        C * dominationNumber G < {u : V | (localDomProtocol k t).run G uid 10 u = true}.ncard) := by
  classical
  let M : ℕ := max (domSeqBound 8 5 1) (C * 12 + 1)
  have : Fintype (CleaningVert M) := Fintype.ofFinite _
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := refute_algorithm_approx_ratio_witness C
  exact ⟨CleaningVert M, inferInstance, cleaningCounterexample M, inferInstance, 8, 5,
    h1, h2, h3, h4, h5, h6, h7, h8, fun uid huid ↦ h9 uid huid⟩

/-- **Case-2 Refutation of the Exact Claimed Section 6 Approximation Ratio (`main.tex:894-900`)**:
on a connected graph from the bounded-expansion family $\nabla_r(G) = 4$ satisfying all standing
hypotheses ($k = 2\nabla_1(G) = 8$, exact minimal $t = 5 < k$, $D_1 = \emptyset$, and Lemma 2),
for every injective node labeling `uid : V → ℕ`, the 10-round output of `localDomProtocol k t`
strictly exceeds the paper's claimed approximation bound
$(2 + 3(2k)^{t(2k+1)} + k^{t-1}(2t - 1 + (t - 1)q)) \cdot \gamma(G)$. -/
theorem refute_algorithm_approx_ratio :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (_ : G.LocallyFinite) (k t : ℕ),
      G.Connected ∧
      (∀ r : ℕ, grad G r = 4) ∧
      (k : ℝ) = 2 * grad G 1 ∧
      t < k ∧
      completeBipartiteGraph (Fin (t - 1)) (Fin (t - 1)) ⊑ G ∧
      ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ G ∧
      badDomAllSet G (2 * grad G 1) = ∅ ∧
      (∀ D : Set V, G.IsDominatingSet D → D.ncard = dominationNumber G →
        (badDomFromSet G D (2 * grad G 1)).ncard ≤ 2 * dominationNumber G) ∧
      (∀ uid : V → ℕ, Function.Injective uid →
        (2 + 3 * (2 * k) ^ (t * (2 * k + 1)) + domSeqBound k t 1) * dominationNumber G <
          {u : V | (localDomProtocol k t).run G uid 10 u = true}.ncard) := by
  classical
  let C : ℕ := 2 + 3 * (2 * 8) ^ (5 * (2 * 8 + 1)) + domSeqBound 8 5 1
  let M : ℕ := max (domSeqBound 8 5 1) (C * 12 + 1)
  have : Fintype (CleaningVert M) := Fintype.ofFinite _
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := refute_algorithm_approx_ratio_witness C
  exact ⟨CleaningVert M, inferInstance, cleaningCounterexample M, inferInstance, 8, 5,
    h1, h2, h3, h4, h5, h6, h7, h8, fun uid huid ↦ h9 uid huid⟩

end Papers.arxiv_2012_02701
