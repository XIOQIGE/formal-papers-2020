module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Jowhari, "An Estimator for Matching
   Size in Low Arboricity Graphs with Two Applications", arXiv:2011.11706,
   https://arxiv.org/abs/2011.11706. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_2011_11706.Algorithm1

import Mathlib.Data.Finset.Powerset

/-!
# Edge Sampling Definitions and Deterministic Matching Extension (`Sample_{b, 2, r}`)

This module defines the color-based edge-sampling primitive `Sample_{b, 2, r}` from Section 3.2
of Hossein Jowhari, *An Estimator for Matching Size in Low Arboricity Graphs with Two
Applications* (`arXiv:2011.11706`, `main.tex:1006-1025`) together with the deterministic
fault-tolerant heavy/light matching extension lemma used to prove Lemma `lem:Sample` and its
constant-trial variant in `EdgeSampling.lean`.

## Main definitions

* `Papers.arxiv_2011_11706.edgeColors`,
  `Papers.arxiv_2011_11706.colorClassEdges`: endpoint color pairs and 2-color edge classes `E_K`.
* `Papers.arxiv_2011_11706.sampleOneWithSelector`,
  `Papers.arxiv_2011_11706.sampleWithSelector`: deterministic-selector instantiation of
  `Sample_{b, 2, r}` used in the simultaneous protocol.
* `Papers.arxiv_2011_11706.sampleOnePMF`,
  `Papers.arxiv_2011_11706.samplePMF`: randomized `Sample_{b, 2, 1}` and `Sample_{b, 2, r}`.

## Main results

* `Papers.arxiv_2011_11706.sampleOneWithSelector_subset`,
  `Papers.arxiv_2011_11706.sampleWithSelector_subset`: sampled edge sets stay within `G`.
* `Papers.arxiv_2011_11706.exists_matching_of_light_and_heavy`: fault-tolerant heavy/light
  matching extension lemma yielding a matching of size at least `m - bad_light - bad_heavy`.
-/

public section

namespace Papers.arxiv_2011_11706

open SimpleGraph Cslib.Probability.PMF

section EdgeColorDefs

/-- The set of colors `{c u, c v}` of the endpoints of an undirected edge `e = s(u, v)`. -/
def edgeColors {V : Type*} {b : ℕ} (c : V → Fin b) : Sym2 V → Finset (Fin b) :=
  Sym2.lift ⟨fun u v ↦ {c u, c v}, fun _ _ ↦ Finset.pair_comm _ _⟩

/-- Evaluation of `edgeColors` on `s(u, v)`. -/
@[simp]
theorem edgeColors_mk {V : Type*} {b : ℕ} (c : V → Fin b) (u v : V) :
    edgeColors c s(u, v) = {c u, c v} := by
  simp [edgeColors]

end EdgeColorDefs

section EdgeSamplingDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The color class `E_K` of edges in `G` whose endpoint colors match the color set `K`
(`main.tex:1015-1018`). -/
def colorClassEdges (G : SimpleGraph V) [DecidableRel G.Adj] {b : ℕ}
    (c : V → Fin b) (K : Finset (Fin b)) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ edgeColors c e = K

omit [DecidableEq V] in
/-- Membership in `colorClassEdges G c K`. -/
theorem mem_colorClassEdges_iff (G : SimpleGraph V) [DecidableRel G.Adj] {b : ℕ}
    (c : V → Fin b) (K : Finset (Fin b)) (e : Sym2 V) :
    e ∈ colorClassEdges G c K ↔ e ∈ G.edgeFinset ∧ edgeColors c e = K := by
  simp [colorClassEdges]

/-- Any deterministic selector choosing one edge from each nonempty `2`-color class `E_K`
produces a sampled edge subset `Sample_{b, 2, 1}` of `G.edgeFinset`. -/
def sampleOneWithSelector (G : SimpleGraph V) [DecidableRel G.Adj] {b : ℕ}
    (c : V → Fin b)
    (sel : ∀ K : Finset (Fin b), (colorClassEdges G c K).Nonempty → Sym2 V) :
    Finset (Sym2 V) :=
  ((Finset.univ : Finset (Fin b)).powersetCard 2).attach.biUnion fun ⟨K, _⟩ ↦
    if h : (colorClassEdges G c K).Nonempty then {sel K h} else ∅

/-- Membership in `sampleOneWithSelector G c sel`. -/
theorem mem_sampleOneWithSelector_iff (G : SimpleGraph V) [DecidableRel G.Adj] {b : ℕ}
    (c : V → Fin b)
    (sel : ∀ K : Finset (Fin b), (colorClassEdges G c K).Nonempty → Sym2 V) (e : Sym2 V) :
    e ∈ sampleOneWithSelector G c sel ↔
      ∃ K ∈ (Finset.univ : Finset (Fin b)).powersetCard 2,
        ∃ h : (colorClassEdges G c K).Nonempty, e = sel K h := by
  simp only [sampleOneWithSelector, Finset.mem_biUnion, Finset.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨K, hK, he⟩
    split_ifs at he with hne
    · exact ⟨K, hK, hne, Finset.mem_singleton.mp he⟩
    · exact False.elim (Finset.notMem_empty _ he)
  · rintro ⟨K, hK, hne, rfl⟩
    exact ⟨K, hK, by simp [hne]⟩

/-- Union of `r` instances of `sampleOneWithSelector` for colorings `cs : Fin r → (V → Fin b)`. -/
def sampleWithSelector (G : SimpleGraph V) [DecidableRel G.Adj] {b r : ℕ}
    (cs : Fin r → (V → Fin b))
    (sel : ∀ (t : Fin r) (K : Finset (Fin b)),
      (colorClassEdges G (cs t) K).Nonempty → Sym2 V) : Finset (Sym2 V) :=
  Finset.univ.biUnion fun t : Fin r ↦ sampleOneWithSelector G (cs t) (sel t)

/-- Membership in `sampleWithSelector G cs sel`. -/
theorem mem_sampleWithSelector_iff (G : SimpleGraph V) [DecidableRel G.Adj] {b r : ℕ}
    (cs : Fin r → (V → Fin b))
    (sel : ∀ (t : Fin r) (K : Finset (Fin b)),
      (colorClassEdges G (cs t) K).Nonempty → Sym2 V) (e : Sym2 V) :
    e ∈ sampleWithSelector G cs sel ↔
      ∃ t : Fin r, e ∈ sampleOneWithSelector G (cs t) (sel t) := by
  simp [sampleWithSelector]

/-- Each single trial `sampleOneWithSelector` is a subset of `sampleWithSelector`. -/
theorem sampleOneWithSelector_subset_sampleWithSelector (G : SimpleGraph V) [DecidableRel G.Adj]
    {b r : ℕ} (cs : Fin r → (V → Fin b))
    (sel : ∀ (t : Fin r) (K : Finset (Fin b)),
      (colorClassEdges G (cs t) K).Nonempty → Sym2 V) (t : Fin r) :
    sampleOneWithSelector G (cs t) (sel t) ⊆ sampleWithSelector G cs sel := by
  intro e he
  exact (mem_sampleWithSelector_iff G cs sel e).mpr ⟨t, he⟩

/-- Every edge returned by `sampleOneWithSelector` belongs to `G.edgeFinset` when `sel` is a
valid selector. -/
theorem sampleOneWithSelector_subset (G : SimpleGraph V) [DecidableRel G.Adj] {b : ℕ}
    (c : V → Fin b)
    (sel : ∀ K : Finset (Fin b), (colorClassEdges G c K).Nonempty → Sym2 V)
    (hsel : ∀ K h, sel K h ∈ colorClassEdges G c K) :
    sampleOneWithSelector G c sel ⊆ G.edgeFinset := by
  intro e he
  simp only [sampleOneWithSelector, Finset.mem_biUnion, Finset.mem_attach, true_and,
    Subtype.exists] at he
  obtain ⟨K, _, hK⟩ := he
  split_ifs at hK with hne
  · rw [Finset.mem_singleton.mp hK]
    exact (Finset.mem_filter.mp (hsel K hne)).1
  · exact False.elim (Finset.notMem_empty _ hK)

/-- Every edge returned by `sampleWithSelector` belongs to `G.edgeFinset` when `sel` is valid. -/
theorem sampleWithSelector_subset (G : SimpleGraph V) [DecidableRel G.Adj] {b r : ℕ}
    (cs : Fin r → (V → Fin b))
    (sel : ∀ (t : Fin r) (K : Finset (Fin b)),
      (colorClassEdges G (cs t) K).Nonempty → Sym2 V)
    (hsel : ∀ t K h, sel t K h ∈ colorClassEdges G (cs t) K) :
    sampleWithSelector G cs sel ⊆ G.edgeFinset := by
  intro e he
  obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp he
  exact sampleOneWithSelector_subset G (cs t) (sel t) (hsel t) ht

/-- The randomized distribution `Sample_{b, 2, 1}` (`main.tex:1010-1020`): pick a uniform
coloring `c : V → Fin b`, then for each `2`-element subset `K ⊆ [b]` independently sample a
uniformly random edge from `E_K` (if nonempty). -/
noncomputable def sampleOnePMF (G : SimpleGraph V) [DecidableRel G.Adj] (b : ℕ) [NeZero b] :
    PMF (Finset (Sym2 V)) :=
  (uniformOfFintype (V → Fin b)).bind fun c ↦
    let Kset := (Finset.univ : Finset (Fin b)).powersetCard 2
    (pi fun K : Kset ↦
      if h : (colorClassEdges G c K.1).Nonempty then
        (uniformOfFinset (colorClassEdges G c K.1) h).map some
      else PMF.pure none).map fun pick ↦
      Finset.univ.biUnion fun K : Kset ↦
        match pick K with
        | some e => {e}
        | none => ∅

/-- The randomized distribution `Sample_{b, 2, r}` (`main.tex:1021-1022`): the union of `r`
independent draws of `Sample_{b, 2, 1}`. -/
noncomputable def samplePMF (G : SimpleGraph V) [DecidableRel G.Adj] (b : ℕ) [NeZero b]
    (r : ℕ) : PMF (Finset (Sym2 V)) :=
  (iid (sampleOnePMF G b) r).map fun S ↦ Finset.univ.biUnion S

/-- Conditioning decomposition of `samplePMF`: draw `r` independent uniform colorings
`cs : Fin r → (V → Fin b)` first, then sample one uniform edge per nonempty `2`-color class
independently in each trial. -/
theorem samplePMF_eq_bind_piFin (G : SimpleGraph V) [DecidableRel G.Adj] (b : ℕ) [NeZero b]
    (r : ℕ) :
    let Kset := (Finset.univ : Finset (Fin b)).powersetCard 2
    let edgeKernel (c_col : V → Fin b) : PMF (Finset (Sym2 V)) :=
      (pi fun K : Kset ↦
        if h : (colorClassEdges G c_col K.1).Nonempty then
          (uniformOfFinset (colorClassEdges G c_col K.1) h).map some
        else PMF.pure none).map fun pick ↦
        Finset.univ.biUnion fun K : Kset ↦
          match pick K with
          | some e => {e}
          | none => ∅
    samplePMF G b r =
      (uniformOfFintype (Fin r → (V → Fin b))).bind fun cs ↦
        (piFin fun t : Fin r ↦ edgeKernel (cs t)).map fun S ↦ Finset.univ.biUnion S := by
  intro Kset edgeKernel
  unfold samplePMF sampleOnePMF
  change (iid ((uniformOfFintype (V → Fin b)).bind edgeKernel) r).map
      (fun S ↦ Finset.univ.biUnion S) = _
  rw [← piFin_const, ← piFin_bind, piFin_const, iid_uniformOfFintype, PMF.map_bind]

omit [Fintype V] in
/-- Deterministic greedy matching extension: starting from a matching `M₀ ⊆ E_S` and a set `R` of
vertices disjoint from `V(M₀)` each having degree at least `2 * (|M₀| + |R|)` in `E_S`, there
exists a matching in `E_S` of size `|M₀| + |R|`. -/
private lemma greedy_extend_matching [Finite V] (E_S : Finset (Sym2 V)) :
    ∀ (R : Finset V) (M₀ : Finset (Sym2 V)),
      M₀ ⊆ E_S →
      (∀ e₁ ∈ M₀, ∀ e₂ ∈ M₀, ∀ v, v ∈ e₁ → v ∈ e₂ → e₁ = e₂) →
      (∀ u ∈ R, ∀ e ∈ M₀, u ∉ e) →
      (∀ u ∈ R, 2 * (M₀.card + R.card) ≤ (E_S.filter fun e ↦ u ∈ e).card) →
      ∃ M' : Finset (Sym2 V), M' ⊆ E_S ∧
        (∀ e₁ ∈ M', ∀ e₂ ∈ M', ∀ v, v ∈ e₁ → v ∈ e₂ → e₁ = e₂) ∧
        M'.card = M₀.card + R.card := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro M₀ hsub hdisj _ _
    exact ⟨M₀, hsub, hdisj, by simp⟩
  | @insert u R' huR' ih =>
    intro M₀ hsub hdisj hR_disj hdeg
    let F_verts : Finset V := R' ∪ M₀.biUnion fun e ↦ Finset.univ.filter fun v ↦ v ∈ e
    have hF_card : F_verts.card ≤ R'.card + 2 * M₀.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      calc
        (M₀.biUnion fun e ↦ Finset.univ.filter fun v ↦ v ∈ e).card
            ≤ ∑ e ∈ M₀, (Finset.univ.filter fun v ↦ v ∈ e).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ M₀, 2 := Finset.sum_le_sum fun e _ ↦ by
            induction e using Sym2.ind with
            | _ a b =>
              have hfilt : (Finset.univ.filter fun v ↦ v ∈ s(a, b)) = {a, b} := by
                ext v; simp [Sym2.mem_iff]
              rw [hfilt]
              exact Finset.card_le_two
        _ = 2 * M₀.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    let nbrs : Finset V := Finset.univ.filter fun w ↦ s(u, w) ∈ E_S
    have hnbrs_card : (E_S.filter fun e ↦ u ∈ e).card ≤ nbrs.card := by
      have hex : ∀ e : ↥(E_S.filter fun e ↦ u ∈ e), ∃ w : V, s(u, w) = e.1 := by
        rintro ⟨e, he⟩
        obtain ⟨_, hue⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hue with rfl | rfl
          · exact ⟨b, rfl⟩
          · exact ⟨a, Sym2.eq_swap⟩
      let f : ↥(E_S.filter fun e ↦ u ∈ e) → nbrs := fun e ↦
        ⟨Classical.choose (hex e), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Classical.choose_spec (hex e)).symm ▸ (Finset.mem_filter.mp e.2).1⟩⟩
      have hf : Function.Injective f := by
        intro e₁ e₂ h
        have h1 : s(u, (f e₁).1) = e₁.1 := Classical.choose_spec (hex e₁)
        have h2 : s(u, (f e₂).1) = e₂.1 := Classical.choose_spec (hex e₂)
        apply Subtype.ext
        rw [← h1, ← h2, congrArg Subtype.val h]
      have hle := Fintype.card_le_of_injective f hf
      rw [Fintype.card_coe, Fintype.card_coe] at hle
      exact hle
    have hu_deg : 2 * (M₀.card + (R'.card + 1)) ≤ nbrs.card := by
      have h1 := hdeg u (Finset.mem_insert_self u R')
      rw [Finset.card_insert_of_notMem huR'] at h1
      exact h1.trans hnbrs_card
    have hdiff_ne : (nbrs \ F_verts).Nonempty := by
      rw [← Finset.card_pos]
      have hle : nbrs.card ≤ (nbrs \ F_verts).card + F_verts.card := by
        rw [Finset.card_sdiff_add_card]
        exact Finset.card_le_card Finset.subset_union_left
      omega
    obtain ⟨w, hw⟩ := hdiff_ne
    obtain ⟨hwnbr, hwF⟩ := Finset.mem_sdiff.mp hw
    have huw_ES : s(u, w) ∈ E_S := (Finset.mem_filter.mp hwnbr).2
    have hw_not_R' : w ∉ R' := fun h ↦ hwF (Finset.mem_union_left _ h)
    have hw_not_M₀ : ∀ e ∈ M₀, w ∉ e := fun e he hwe ↦
      hwF (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨e, he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwe⟩⟩))
    have hu_not_M₀ : ∀ e ∈ M₀, u ∉ e := hR_disj u (Finset.mem_insert_self u R')
    have huw_not_M₀ : s(u, w) ∉ M₀ := fun h ↦ hu_not_M₀ s(u, w) h (Sym2.mem_mk_left u w)
    let M₁ := insert s(u, w) M₀
    have hM₁_sub : M₁ ⊆ E_S := Finset.insert_subset huw_ES hsub
    have hM₁_disj : ∀ e₁ ∈ M₁, ∀ e₂ ∈ M₁, ∀ v, v ∈ e₁ → v ∈ e₂ → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ v hv₁ hv₂
      rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂'
      · rfl
      · rcases Sym2.mem_iff.mp hv₁ with rfl | rfl
        · exact False.elim (hu_not_M₀ e₂ he₂' hv₂)
        · exact False.elim (hw_not_M₀ e₂ he₂' hv₂)
      · rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
        · exact False.elim (hu_not_M₀ e₁ he₁' hv₁)
        · exact False.elim (hw_not_M₀ e₁ he₁' hv₁)
      · exact hdisj e₁ he₁' e₂ he₂' v hv₁ hv₂
    have hR'_disj : ∀ z ∈ R', ∀ e ∈ M₁, z ∉ e := by
      intro z hz e he hze
      rcases Finset.mem_insert.mp he with rfl | he'
      · rcases Sym2.mem_iff.mp hze with rfl | rfl
        · exact huR' hz
        · exact hw_not_R' hz
      · exact hR_disj z (Finset.mem_insert_of_mem hz) e he' hze
    have hR'_deg : ∀ z ∈ R', 2 * (M₁.card + R'.card) ≤ (E_S.filter fun e ↦ z ∈ e).card := by
      intro z hz
      have h1 := hdeg z (Finset.mem_insert_of_mem hz)
      rw [Finset.card_insert_of_notMem huR'] at h1
      rw [Finset.card_insert_of_notMem huw_not_M₀]
      omega
    obtain ⟨M', hM'sub, hM'disj, hM'card⟩ := ih M₁ hM₁_sub hM₁_disj hR'_disj hR'_deg
    refine ⟨M', hM'sub, hM'disj, ?_⟩
    rw [hM'card, Finset.card_insert_of_notMem huw_not_M₀, Finset.card_insert_of_notMem huR']
    omega

/-- Fault-tolerant heavy/light matching lemma: given a maximum matching `M` of size `m`,
if `E_S ⊆ G.edgeFinset` misses `bad_light` light edges of `M` (both endpoints of degree `< T`)
and fails to reach degree `2 * m` on `bad_heavy` heavy vertices in `V(M)` (degree `≥ T`), then
`E_S` contains a matching of size at least `m - bad_light - bad_heavy`. -/
theorem exists_matching_of_light_and_heavy (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : G.Subgraph} (hM : M.IsMatching) (hmax : M.edgeSet.ncard = matchingSize G)
    (T : ℕ) (E_S : Finset (Sym2 V)) (hE_S : E_S ⊆ G.edgeFinset) :
    let m := matchingSize G
    let bad_light := ({e ∈ M.edgeSet | (∀ u ∈ e, G.degree u < T) ∧ e ∉ E_S}).ncard
    let bad_heavy :=
      ({u ∈ M.verts | T ≤ G.degree u ∧ (E_S.filter fun e ↦ u ∈ e).card < 2 * m}).ncard
    m - bad_light - bad_heavy ≤ matchingSize (SimpleGraph.fromEdgeSet (E_S : Set (Sym2 V))) := by
  classical
  intro m bad_light_nc bad_heavy_nc
  let M_edges := M.edgeSet.toFinset
  let M_light := M_edges.filter fun e ↦ ∀ u ∈ e, G.degree u < T
  let H := M.verts.toFinset.filter fun u ↦ T ≤ G.degree u
  let bad_light := (M_light.filter fun e ↦ e ∉ E_S).card
  let bad_heavy := (H.filter fun u ↦ (E_S.filter fun e ↦ u ∈ e).card < 2 * m).card
  have hbadL_eq : bad_light_nc = bad_light := by
    dsimp only [bad_light_nc, bad_light]
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp [M_light, M_edges, and_assoc]
  have hbadH_eq : bad_heavy_nc = bad_heavy := by
    dsimp only [bad_heavy_nc, bad_heavy]
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    simp [H, and_assoc]
  rw [hbadL_eq, hbadH_eq]
  let M_good := M_light.filter fun e ↦ e ∈ E_S
  let M_heavy := M_edges \ M_light
  let H_good := H.filter fun u ↦ 2 * m ≤ (E_S.filter fun e ↦ u ∈ e).card
  let M_heavy_good := M_heavy.filter fun e ↦ ∃ u ∈ e, u ∈ H_good
  let rep : Sym2 V → V := fun e ↦
    if h : ∃ u : V, u ∈ e ∧ u ∈ H_good then Classical.choose h else e.out.1
  have hrep_spec : ∀ e ∈ M_heavy_good, rep e ∈ e ∧ rep e ∈ H_good := by
    intro e he
    have hex : ∃ u : V, u ∈ e ∧ u ∈ H_good := (Finset.mem_filter.mp he).2
    have hspec := Classical.choose_spec hex
    simpa only [rep, dite_eq_left hex] using hspec
  have hM_disj : ∀ e₁ ∈ M_edges, ∀ e₂ ∈ M_edges, ∀ v, v ∈ e₁ → v ∈ e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ v hv₁ hv₂
    have hm1 : e₁ ∈ M.edgeSet := Set.mem_toFinset.mp he₁
    have hm2 : e₂ ∈ M.edgeSet := Set.mem_toFinset.mp he₂
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        have hab : M.Adj a b := hm1
        have hcd : M.Adj c d := hm2
        rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
        · rw [(hM (M.edge_vert hab)).unique hab hcd]
        · rw [(hM (M.edge_vert hab)).unique hab hcd.symm, Sym2.eq_swap]
        · rw [(hM (M.edge_vert hab.symm)).unique hab.symm hcd, Sym2.eq_swap]
        · rw [(hM (M.edge_vert hab.symm)).unique hab.symm hcd.symm]
  let R : Finset V := M_heavy_good.image rep
  have hR_card : R.card = M_heavy_good.card := by
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq ↦ ?_
    exact hM_disj e₁ (Finset.mem_sdiff.mp (Finset.mem_filter.mp he₁).1).1
      e₂ (Finset.mem_sdiff.mp (Finset.mem_filter.mp he₂).1).1
      (rep e₁) (hrep_spec e₁ he₁).1 (heq ▸ (hrep_spec e₂ he₂).1)
  have hM_good_sub : M_good ⊆ E_S := fun e he ↦ (Finset.mem_filter.mp he).2
  have hM_good_disj : ∀ e₁ ∈ M_good, ∀ e₂ ∈ M_good, ∀ v, v ∈ e₁ → v ∈ e₂ → e₁ = e₂ :=
    fun e₁ he₁ e₂ he₂ ↦ hM_disj e₁ (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).1
      e₂ (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).1
  have hR_disj : ∀ u ∈ R, ∀ e ∈ M_good, u ∉ e := by
    intro u hu e he hue
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hu
    have heq : e' = e :=
      hM_disj e' (Finset.mem_sdiff.mp (Finset.mem_filter.mp he').1).1
        e (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
        (rep e') (hrep_spec e' he').1 hue
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he').1).2
      (heq ▸ (Finset.mem_filter.mp he).1)
  have hM_edges_card : M_edges.card = m := by
    dsimp only [M_edges, m]
    rw [← hmax, ← Set.ncard_coe_finset, Set.coe_toFinset]
  have hsum_le_m : M_good.card + R.card ≤ m := by
    rw [hR_card, ← hM_edges_card]
    have hdisj_gm : Disjoint M_good M_heavy_good := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    rw [← Finset.card_union_of_disjoint hdisj_gm]
    refine Finset.card_le_card (Finset.union_subset ?_ ?_)
    · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    · exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hR_deg : ∀ u ∈ R, 2 * (M_good.card + R.card) ≤ (E_S.filter fun e ↦ u ∈ e).card := by
    intro u hu
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hu
    have hge : 2 * m ≤ (E_S.filter fun e ↦ rep e' ∈ e).card :=
      (Finset.mem_filter.mp (hrep_spec e' he').2).2
    omega
  obtain ⟨M', hM'sub, hM'disj, hM'card⟩ :=
    greedy_extend_matching E_S R M_good hM_good_sub hM_good_disj hR_disj hR_deg
  have hheavy_miss : (M_heavy \ M_heavy_good).card ≤ bad_heavy := by
    have hex_bad : ∀ e : ↥(M_heavy \ M_heavy_good),
        ∃ u : V, u ∈ e.1 ∧ u ∈ H ∧ (E_S.filter fun e' ↦ u ∈ e').card < 2 * m := by
      rintro ⟨e, he⟩
      obtain ⟨heH, heNotG⟩ := Finset.mem_sdiff.mp he
      obtain ⟨heM, heNotL⟩ := Finset.mem_sdiff.mp heH
      have hnotall : ¬∀ u ∈ e, G.degree u < T := fun h ↦
        heNotL (Finset.mem_filter.mpr ⟨heM, h⟩)
      push Not at hnotall
      obtain ⟨u, hue, huT⟩ := hnotall
      have huM : u ∈ M.verts := by
        have hm : e ∈ M.edgeSet := Set.mem_toFinset.mp heM
        induction e using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hue with rfl | rfl
          · exact M.edge_vert hm
          · exact M.edge_vert hm.symm
      have huH : u ∈ H := Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr huM, huT⟩
      have hlt : (E_S.filter fun e' ↦ u ∈ e').card < 2 * m := by
        by_contra hge
        push Not at hge
        exact heNotG (Finset.mem_filter.mpr ⟨heH, u, hue, Finset.mem_filter.mpr ⟨huH, hge⟩⟩)
      exact ⟨u, hue, huH, hlt⟩
    let pickBad : ↥(M_heavy \ M_heavy_good) →
        ↥(H.filter fun u ↦ (E_S.filter fun e ↦ u ∈ e).card < 2 * m) := fun e ↦
      ⟨Classical.choose (hex_bad e), Finset.mem_filter.mpr
        ⟨(Classical.choose_spec (hex_bad e)).2.1, (Classical.choose_spec (hex_bad e)).2.2⟩⟩
    have hpickBad_inj : Function.Injective pickBad := by
      intro e₁ e₂ h
      have h1 : (pickBad e₁).1 ∈ e₁.1 := (Classical.choose_spec (hex_bad e₁)).1
      have h2 : (pickBad e₂).1 ∈ e₂.1 := (Classical.choose_spec (hex_bad e₂)).1
      apply Subtype.ext
      exact hM_disj e₁.1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp e₁.2).1).1
        e₂.1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp e₂.2).1).1
        (pickBad e₁).1 h1 (congrArg Subtype.val h ▸ h2)
    have hle := Fintype.card_le_of_injective pickBad hpickBad_inj
    rw [Fintype.card_coe, Fintype.card_coe] at hle
    exact hle
  let G_S : SimpleGraph V := SimpleGraph.fromEdgeSet (E_S : Set (Sym2 V))
  have hES_no_diag : ∀ e ∈ E_S, ¬e.IsDiag := fun e he ↦
    G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hE_S he))
  have hM'_GS : ∀ e ∈ M', e ∈ G_S.edgeSet := by
    intro e he
    rw [edgeSet_fromEdgeSet]
    exact ⟨hM'sub he, hES_no_diag e (hM'sub he)⟩
  let subM' := matchingOfEdgeFinset G_S M' hM'_GS
  have hsubM' : subM'.IsMatching := isMatching_matchingOfEdgeFinset G_S M' hM'_GS hM'disj
  have hle_ms := ncard_edgeSet_le_matchingSize hsubM'
  rw [edgeSet_matchingOfEdgeFinset, Set.ncard_coe_finset, hM'card, hR_card] at hle_ms
  dsimp only [G_S] at hle_ms
  have hlight_split : M_good.card + bad_light = M_light.card :=
    Finset.card_filter_add_card_filter_not _
  have hM_split : M_heavy.card + M_light.card = m := by
    rw [← hM_edges_card]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hH_split : (M_heavy \ M_heavy_good).card + M_heavy_good.card = M_heavy.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  omega

end EdgeSamplingDefs

end Papers.arxiv_2011_11706
